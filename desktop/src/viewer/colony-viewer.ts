import {
  ACESFilmicToneMapping,
  AmbientLight,
  Box3,
  BoxGeometry,
  type BufferGeometry,
  Color,
  CylinderGeometry,
  DataTexture,
  DirectionalLight,
  DoubleSide,
  EdgesGeometry,
  GridHelper,
  Group,
  InstancedMesh,
  LinearFilter,
  LineBasicMaterial,
  LineSegments,
  Matrix4,
  Mesh,
  MeshBasicMaterial,
  MeshStandardMaterial,
  PerspectiveCamera,
  PlaneGeometry,
  Quaternion,
  Raycaster,
  RGBAFormat,
  Scene,
  SphereGeometry,
  SRGBColorSpace,
  UnsignedByteType,
  Vector2,
  Vector3,
  WebGLRenderer,
  type Material,
} from "three";
import { OrbitControls } from "three/addons/controls/OrbitControls.js";

import { mapScalarColors, rgbBytes, type Ground, type RGB } from "./color.ts";
import {
  AUTOMATIC_SCALAR_RANGE,
  type ScalarRangeConfig,
} from "./scalar-range.ts";
import { capsuleGeometries, CapsuleTransform } from "./capsule.ts";
import { FlowLayer } from "./flow-layer.ts";
import type { FlowSlice, VectorDisplay } from "./flow-field.ts";
import { openBoxBounds } from "./open-box.ts";
import type { SignalSlice } from "./grid.ts";
import {
  DatasetReferenceGrid,
  REFERENCE_GRID_DIVISIONS,
} from "./reference-grid.ts";
import type { SceneCell, SceneConstraints, SceneFrame } from "./scene.ts";
import {
  canonicalViewQuaternion,
  DEFAULT_VIEW_TARGET,
  dragOrbitOffset,
  interpolateViewOrientation,
  shortestViewQuaternion,
  targetDirection,
  DEFAULT_VIEW_CUBE_PALETTE,
  ViewCube,
  type ViewCubePalette,
  type ViewCubeTarget,
} from "./view-cube.ts";

type SelectionCallback = (cell: SceneCell | null) => void;

/** The colors of what surrounds the cells, each as a hexadecimal RGB number. */
export interface StagePalette {
  /** Whether the background is dark or light, which the flow's inks follow. */
  readonly ground: Ground;
  readonly background: number;
  /** The center lines of the reference grid, and the lines beside them. */
  readonly gridCenter: number;
  readonly gridLines: number;
  /** The light that falls on the side of a cell away from the key light. */
  readonly fillLight: number;
  /** The device: what holds cells out, what holds them in, and its edges. */
  readonly wall: number;
  readonly chamber: number;
  readonly wallEdge: number;
  /**
   * How much of the device's own opacity it is drawn at, and how opaque a
   * slice of a signal is. A pale ground shows through less of either before
   * they weigh on the picture.
   */
  readonly deviceOpacity: number;
  readonly signalOpacity: number;
  /** The frame drawn around the selected cell. */
  readonly highlight: number;
  readonly viewCube: ViewCubePalette;
}

export const DEFAULT_STAGE_PALETTE: StagePalette = {
  ground: "dark",
  background: 0x0b0f0e,
  gridCenter: 0x34413c,
  gridLines: 0x222b27,
  fillLight: 0x8be0bd,
  wall: 0xd7e8e3,
  chamber: 0xcfdcea,
  wallEdge: 0x9adbc8,
  deviceOpacity: 1,
  signalOpacity: 0.74,
  highlight: 0xffffff,
  viewCube: DEFAULT_VIEW_CUBE_PALETTE,
};

interface CameraTransition {
  readonly startedAt: number;
  readonly duration: number;
  readonly startTarget: Vector3;
  readonly endTarget: Vector3;
  readonly startOrientation: Quaternion;
  readonly endOrientation: Quaternion;
  readonly startDistance: number;
  readonly endDistance: number;
}

function disposeGroup(group: Group): void {
  const geometries = new Set<BufferGeometry>();
  const materials = new Set<Material>();
  for (const child of [...group.children]) {
    group.remove(child);
    if (
      child instanceof Mesh ||
      child instanceof InstancedMesh ||
      child instanceof LineSegments
    ) {
      // InstancedMesh owns GPU instanceMatrix/instanceColor buffers in addition
      // to its geometry. Removing it and disposing geometry alone leaks these.
      if (child instanceof InstancedMesh) child.dispose();
      geometries.add(child.geometry);
      const childMaterials = Array.isArray(child.material)
        ? child.material
        : [child.material];
      for (const material of childMaterials) materials.add(material);
    }
  }
  for (const geometry of geometries) geometry.dispose();
  for (const material of materials) material.dispose();
}

export class ColonyViewer {
  private readonly renderer: WebGLRenderer;
  private readonly scene = new Scene();
  private readonly camera = new PerspectiveCamera(42, 1, 0.01, 10_000);
  private readonly controls: OrbitControls;
  private readonly viewCube: ViewCube;
  private readonly colony = new Group();
  private readonly device = new Group();
  private readonly signal = new Group();
  private readonly flow = new FlowLayer();
  private readonly highlight = new Group();
  private readonly fill: DirectionalLight;
  private grid: GridHelper;
  private palette: StagePalette;
  private constraints: SceneConstraints | null = null;
  private readonly referenceGrid = new DatasetReferenceGrid();
  private readonly raycaster = new Raycaster();
  private readonly pointer = new Vector2();
  private readonly resizeObserver: ResizeObserver;
  private readonly onSelection: SelectionCallback;
  private cellMeshes: InstancedMesh[] = [];
  private cells: readonly SceneCell[] = [];
  private pointerOrigin: Vector2 | null = null;
  private signalTexture: DataTexture | null = null;
  private selectedCellId: string | null = null;
  private readonly cellBounds = new Box3();
  private sceneBounds = new Box3(new Vector3(-1, -1, -1), new Vector3(1, 1, 1));
  private cameraTransition: CameraTransition | null = null;

  public constructor(
    host: HTMLElement,
    viewCubeElement: HTMLElement,
    onSelection: SelectionCallback,
    palette: StagePalette = DEFAULT_STAGE_PALETTE,
  ) {
    this.onSelection = onSelection;
    this.palette = palette;
    this.grid = new GridHelper(
      20,
      REFERENCE_GRID_DIVISIONS,
      palette.gridCenter,
      palette.gridLines,
    );
    this.scene.background = new Color(palette.background);
    this.renderer = new WebGLRenderer({
      antialias: true,
      alpha: false,
      powerPreference: "high-performance",
    });
    this.renderer.setPixelRatio(Math.min(window.devicePixelRatio, 2));
    this.renderer.outputColorSpace = SRGBColorSpace;
    this.renderer.toneMapping = ACESFilmicToneMapping;
    this.renderer.toneMappingExposure = 1.05;
    host.append(this.renderer.domElement);

    this.camera.up.set(0, 0, 1);
    this.camera.position.set(11, -14, 11);
    this.controls = new OrbitControls(this.camera, this.renderer.domElement);
    this.controls.enableDamping = true;
    this.controls.dampingFactor = 0.08;
    this.controls.screenSpacePanning = true;
    this.controls.target.set(0, 0, 0);
    this.viewCube = new ViewCube(
      viewCubeElement,
      this.snapToView,
      this.dragViewCube,
      palette.viewCube,
    );
    this.viewCube.setVisible(false);

    const ambient = new AmbientLight(0xffffff, 1.4);
    const key = new DirectionalLight(0xffffff, 3.4);
    this.fill = new DirectionalLight(palette.fillLight, 1.1);
    key.position.set(7, -9, 12);
    this.fill.position.set(-10, 5, 4);
    this.flow.setGround(palette.ground);
    this.scene.add(
      ambient,
      key,
      this.fill,
      this.grid,
      this.signal,
      this.flow,
      this.colony,
      this.device,
      this.highlight,
    );
    this.grid.name = "reference-grid";
    this.grid.rotateX(Math.PI / 2);
    this.grid.position.z = -0.002;
    this.highlight.visible = false;

    this.renderer.domElement.addEventListener(
      "pointerdown",
      this.handlePointerDown,
    );
    this.renderer.domElement.addEventListener(
      "pointerdown",
      this.cancelCameraTransition,
      true,
    );
    this.renderer.domElement.addEventListener(
      "wheel",
      this.cancelCameraTransition,
      true,
    );
    this.renderer.domElement.addEventListener(
      "pointerup",
      this.handlePointerUp,
    );
    this.resizeObserver = new ResizeObserver(() => this.resize(host));
    this.resizeObserver.observe(host);
    this.resize(host);
    this.renderer.setAnimationLoop((time) => {
      if (!this.updateCameraTransition(time)) {
        this.controls.update();
      }
      this.renderer.render(this.scene, this.camera);
      this.viewCube.sync(this.camera);
      this.viewCube.render(this.renderer);
    });
  }

  /** Call once when opening a scene, a session, or a recording. */
  public beginDataset(): void {
    this.referenceGrid.beginDataset();
    this.setDeviceVisible(true);
    this.cancelCameraTransition();
    this.selectCell(null);
  }

  /**
   * Recolors what surrounds the cells. The camera, the frame on show and the
   * selection stay as they are; a flow or a composite on show takes the new
   * ground when it is next set.
   */
  public setPalette(palette: StagePalette): void {
    this.palette = palette;
    this.scene.background = new Color(palette.background);
    this.fill.color.setHex(palette.fillLight);
    this.viewCube.setPalette(palette.viewCube);
    this.flow.setGround(palette.ground);

    const grid = new GridHelper(
      20,
      REFERENCE_GRID_DIVISIONS,
      palette.gridCenter,
      palette.gridLines,
    );
    grid.name = this.grid.name;
    grid.quaternion.copy(this.grid.quaternion);
    grid.position.copy(this.grid.position);
    grid.scale.copy(this.grid.scale);
    this.scene.remove(this.grid);
    this.disposeGrid();
    this.grid = grid;
    this.scene.add(grid);

    if (this.constraints !== null) {
      this.buildDevice(this.constraints, this.cellBounds.clone());
    }
    const selected = this.cells.find((cell) => cell.id === this.selectedCellId);
    if (selected !== undefined) {
      this.buildHighlight(selected);
    }
  }

  /** Presentation only: the group retains visibility when its children rebuild. */
  public setDeviceVisible(visible: boolean): void {
    this.device.visible = visible;
  }

  /** Frame updates, including reset/seek, retain camera and dataset state. */
  public setFrame(frame: SceneFrame, fit = false): void {
    this.configureReferenceGrid(frame);
    this.viewCube.setVisible(true);
    disposeGroup(this.colony);
    this.cellMeshes = [];
    this.cells = frame.cells;
    this.constraints = frame.constraints;
    disposeGroup(this.highlight);
    this.highlight.visible = false;

    this.cellBounds.makeEmpty();
    if (frame.cells.length === 0) {
      this.selectedCellId = null;
      this.onSelection(null);
      const deviceBounds = new Box3();
      this.buildDevice(frame.constraints, deviceBounds);
      this.sceneBounds = deviceBounds.isEmpty()
        ? new Box3(new Vector3(-1, -1, -1), new Vector3(1, 1, 1))
        : deviceBounds;
      if (fit) {
        this.fitColony(false);
      }
      return;
    }

    const [cylinderGeometry, firstCapGeometry, secondCapGeometry] =
      capsuleGeometries();
    const material = new MeshStandardMaterial({
      roughness: 0.62,
      metalness: 0.04,
    });
    const cylinders = new InstancedMesh(
      cylinderGeometry,
      material,
      frame.cells.length,
    );
    const firstCaps = new InstancedMesh(
      firstCapGeometry,
      material,
      frame.cells.length,
    );
    const secondCaps = new InstancedMesh(
      secondCapGeometry,
      material,
      frame.cells.length,
    );
    cylinders.name = "cell-cylinders";
    firstCaps.name = "cell-first-caps";
    secondCaps.name = "cell-second-caps";

    const transform = new CapsuleTransform();
    const bounds = new Box3();

    for (const [index, cell] of frame.cells.entries()) {
      transform.update(cell);
      cylinders.setMatrixAt(index, transform.matrices[0]);
      firstCaps.setMatrixAt(index, transform.matrices[1]);
      secondCaps.setMatrixAt(index, transform.matrices[2]);
      bounds.union(transform.bounds);
    }

    cylinders.instanceMatrix.needsUpdate = true;
    firstCaps.instanceMatrix.needsUpdate = true;
    secondCaps.instanceMatrix.needsUpdate = true;
    cylinders.computeBoundingSphere();
    firstCaps.computeBoundingSphere();
    secondCaps.computeBoundingSphere();
    this.cellMeshes = [cylinders, firstCaps, secondCaps];
    this.colony.add(...this.cellMeshes);
    this.cellBounds.copy(bounds);
    this.buildDevice(frame.constraints, bounds);
    this.sceneBounds = bounds;
    const selectedIndex = frame.cells.findIndex(
      (cell) => cell.id === this.selectedCellId,
    );
    if (selectedIndex >= 0) {
      const selected = frame.cells[selectedIndex];
      if (selected !== undefined) {
        this.buildHighlight(selected);
        this.onSelection(selected);
      }
    } else {
      this.selectedCellId = null;
      this.onSelection(null);
    }
    if (fit) {
      this.fitColony(false);
    }
  }

  public setCellColors(colors: readonly RGB[]): void {
    if (colors.length !== this.cells.length) {
      throw new RangeError(
        `expected ${this.cells.length} cell colors, received ${colors.length}`,
      );
    }
    const color = new Color();
    for (const mesh of this.cellMeshes) {
      for (const [index, value] of colors.entries()) {
        color.setRGB(value[0], value[1], value[2], SRGBColorSpace);
        mesh.setColorAt(index, color);
      }
      if (mesh.instanceColor !== null) {
        mesh.instanceColor.needsUpdate = true;
      }
    }
  }

  public setFlowSlice(
    field: FlowSlice | null,
    time: number,
    vectors: VectorDisplay | null = null,
  ): void {
    this.flow.update(field, time, vectors);
  }

  public setSignalSlice(
    slice: SignalSlice | null,
    range: ScalarRangeConfig = AUTOMATIC_SCALAR_RANGE,
  ): void {
    this.signalTexture?.dispose();
    this.signalTexture = null;
    disposeGroup(this.signal);
    if (slice === null) {
      return;
    }
    this.drawSignalSlice(slice, mapScalarColors(slice.values, range).colors);
  }

  /**
   * Show a signal slice in the given sRGB display colors, one per pixel of the
   * slice, as when several channels are blended into one picture.
   */
  public setSignalComposite(
    slice: SignalSlice | null,
    colors: readonly RGB[],
  ): void {
    this.signalTexture?.dispose();
    this.signalTexture = null;
    disposeGroup(this.signal);
    if (slice === null) {
      return;
    }
    if (colors.length !== slice.width * slice.height) {
      throw new RangeError("signal composite needs one color per slice pixel");
    }
    this.drawSignalSlice(slice, colors);
  }

  private drawSignalSlice(slice: SignalSlice, colors: readonly RGB[]): void {
    const pixels = new Uint8Array(slice.width * slice.height * 4);
    for (const [index, value] of colors.entries()) {
      const color = rgbBytes(value);
      const offset = index * 4;
      pixels[offset] = color[0];
      pixels[offset + 1] = color[1];
      pixels[offset + 2] = color[2];
      pixels[offset + 3] = 205;
    }
    const texture = new DataTexture(
      pixels,
      slice.width,
      slice.height,
      RGBAFormat,
      UnsignedByteType,
    );
    texture.colorSpace = SRGBColorSpace;
    texture.magFilter = LinearFilter;
    texture.minFilter = LinearFilter;
    texture.needsUpdate = true;
    this.signalTexture = texture;

    const geometry = new PlaneGeometry(
      slice.horizontalSpan,
      slice.verticalSpan,
    );
    const material = new MeshBasicMaterial({
      map: texture,
      transparent: true,
      opacity: this.palette.signalOpacity,
      side: DoubleSide,
      depthWrite: false,
    });
    const mesh = new Mesh(geometry, material);
    const horizontal = new Vector3().fromArray(slice.horizontal);
    const vertical = new Vector3().fromArray(slice.vertical);
    const normal = new Vector3().crossVectors(horizontal, vertical).normalize();
    const basis = new Matrix4().makeBasis(horizontal, vertical, normal);
    mesh.quaternion.setFromRotationMatrix(basis);
    mesh.position.fromArray(slice.center);
    mesh.renderOrder = 1;
    this.signal.add(mesh);
  }

  public selectCell(index: number | null): void {
    if (index === null) {
      this.selectedCellId = null;
      disposeGroup(this.highlight);
      this.highlight.visible = false;
      this.onSelection(null);
      return;
    }
    const cell = this.cells[index];
    if (cell === undefined) {
      throw new RangeError(`cell slot ${index} is out of range`);
    }
    this.selectedCellId = cell.id;
    this.buildHighlight(cell);
    this.onSelection(cell);
  }

  public fitColony(animate = true): void {
    const center = this.sceneBounds.getCenter(new Vector3());
    const size = this.sceneBounds.getSize(new Vector3());
    const radius = Math.max(size.length() / 2, 1);
    this.camera.near = Math.max(radius / 1000, 0.001);
    this.camera.far = Math.max(radius * 100, 100);
    this.camera.updateProjectionMatrix();
    this.moveCamera(
      center,
      targetDirection(DEFAULT_VIEW_TARGET),
      radius * 2.8,
      animate,
      canonicalViewQuaternion(DEFAULT_VIEW_TARGET),
    );
  }

  public dispose(): void {
    this.renderer.setAnimationLoop(null);
    this.flow.dispose();
    disposeGroup(this.device);
    this.resizeObserver.disconnect();
    this.renderer.domElement.removeEventListener(
      "pointerdown",
      this.handlePointerDown,
    );
    this.renderer.domElement.removeEventListener(
      "pointerup",
      this.handlePointerUp,
    );
    this.renderer.domElement.removeEventListener(
      "pointerdown",
      this.cancelCameraTransition,
      true,
    );
    this.renderer.domElement.removeEventListener(
      "wheel",
      this.cancelCameraTransition,
      true,
    );
    disposeGroup(this.colony);
    this.signalTexture?.dispose();
    this.signalTexture = null;
    disposeGroup(this.signal);
    disposeGroup(this.highlight);
    this.disposeGrid();
    this.controls.dispose();
    this.viewCube.dispose();
    this.renderer.dispose();
    this.renderer.domElement.remove();
  }

  private readonly handlePointerDown = (event: PointerEvent): void => {
    if (event.button === 0) {
      this.pointerOrigin = new Vector2(event.clientX, event.clientY);
    }
  };

  private readonly cancelCameraTransition = (): void => {
    this.cameraTransition = null;
    this.restoreWorldUp();
  };

  private readonly snapToView = (
    target: ViewCubeTarget,
    alignLabel: boolean,
  ): void => {
    const distance = Math.max(
      this.camera.position.distanceTo(this.controls.target),
      0.001,
    );
    this.moveCamera(
      this.controls.target.clone(),
      targetDirection(target),
      distance,
      true,
      alignLabel ? canonicalViewQuaternion(target) : undefined,
    );
  };

  private readonly dragViewCube = (deltaX: number, deltaY: number): void => {
    this.cameraTransition = null;
    this.camera.up.set(0, 0, 1);
    const offset = this.camera.position.clone().sub(this.controls.target);
    dragOrbitOffset(offset, this.camera.up, deltaX, deltaY, offset);
    this.camera.position.copy(this.controls.target).add(offset);
    this.camera.lookAt(this.controls.target);
    this.controls.update();
  };

  private moveCamera(
    target: Vector3,
    direction: Vector3,
    distance: number,
    animate: boolean,
    requestedOrientation?: Quaternion,
  ): void {
    this.cameraTransition = null;
    const reducedMotion = window.matchMedia(
      "(prefers-reduced-motion: reduce)",
    ).matches;
    const startTarget = this.controls.target.clone();
    const startOffset = this.camera.position.clone().sub(startTarget);
    const startDistance = Math.max(startOffset.length(), 0.001);
    const endDirection = direction.clone().normalize();
    const startOrientation = this.camera.quaternion.clone();
    const endOrientation =
      requestedOrientation?.clone() ??
      shortestViewQuaternion(startOrientation, endDirection);
    if (!animate || reducedMotion) {
      this.applyCameraPose(target, endOrientation, distance);
      this.controls.update();
      return;
    }
    this.cameraTransition = {
      startedAt: performance.now(),
      duration: 360,
      startTarget,
      endTarget: target.clone(),
      startOrientation,
      endOrientation,
      startDistance,
      endDistance: distance,
    };
  }

  private updateCameraTransition(time: number): boolean {
    const transition = this.cameraTransition;
    if (transition === null) {
      return false;
    }
    const linear = Math.min(
      Math.max((time - transition.startedAt) / transition.duration, 0),
      1,
    );
    const fraction = 1 - Math.pow(1 - linear, 3);
    const target = new Vector3().lerpVectors(
      transition.startTarget,
      transition.endTarget,
      fraction,
    );
    const orientation = interpolateViewOrientation(
      transition.startOrientation,
      transition.endOrientation,
      fraction,
    );
    const distance =
      transition.startDistance +
      (transition.endDistance - transition.startDistance) * fraction;
    this.applyCameraPose(target, orientation, distance);
    if (linear >= 1) {
      this.cameraTransition = null;
      this.controls.update();
    }
    return true;
  }

  private applyCameraPose(
    target: Vector3,
    orientation: Quaternion,
    distance: number,
  ): void {
    const direction = new Vector3(0, 0, 1).applyQuaternion(orientation);
    this.controls.target.copy(target);
    this.camera.position.copy(target).addScaledVector(direction, distance);
    this.camera.quaternion.copy(orientation);
    this.camera.up.set(0, 1, 0).applyQuaternion(orientation).normalize();
  }

  private restoreWorldUp(): void {
    if (this.camera.up.z === 1) {
      return;
    }
    this.camera.up.set(0, 0, 1);
    this.camera.lookAt(this.controls.target);
    this.controls.update();
  }

  private readonly handlePointerUp = (event: PointerEvent): void => {
    if (event.button !== 0 || this.pointerOrigin === null) {
      return;
    }
    const distance = this.pointerOrigin.distanceTo(
      new Vector2(event.clientX, event.clientY),
    );
    this.pointerOrigin = null;
    if (distance > 4) {
      return;
    }
    const bounds = this.renderer.domElement.getBoundingClientRect();
    this.pointer.set(
      ((event.clientX - bounds.left) / bounds.width) * 2 - 1,
      -((event.clientY - bounds.top) / bounds.height) * 2 + 1,
    );
    this.raycaster.setFromCamera(this.pointer, this.camera);
    const intersection = this.raycaster.intersectObjects(
      this.cellMeshes,
      false,
    )[0];
    this.selectCell(intersection?.instanceId ?? null);
  };

  private disposeGrid(): void {
    this.grid.geometry.dispose();
    const materials = Array.isArray(this.grid.material)
      ? this.grid.material
      : [this.grid.material];
    for (const material of materials) {
      material.dispose();
    }
  }

  private buildDevice(constraints: SceneConstraints, bounds: Box3): void {
    disposeGroup(this.device);
    const wallColor = this.palette.wall;
    const chamberColor = this.palette.chamber;
    const edgeMaterial = new LineBasicMaterial({
      color: this.palette.wallEdge,
      transparent: true,
      opacity: 0.5 * this.palette.deviceOpacity,
    });
    const { deviceOpacity } = this.palette;

    const translucent = (color: number, opacity: number) =>
      new MeshStandardMaterial({
        color,
        transparent: true,
        opacity: opacity * deviceOpacity,
        roughness: 0.3,
        metalness: 0,
        depthWrite: false,
        side: DoubleSide,
      });

    for (const box of constraints.boxes) {
      const outside = box.allowedRegion === "outside";
      const geometry = new BoxGeometry(
        box.halfExtents[0] * 2,
        box.halfExtents[1] * 2,
        box.halfExtents[2] * 2,
      );
      const mesh = new Mesh(
        geometry,
        translucent(outside ? wallColor : chamberColor, outside ? 0.22 : 0.1),
      );
      mesh.position.fromArray(box.center);
      mesh.renderOrder = 2;
      const edges = new LineSegments(new EdgesGeometry(geometry), edgeMaterial);
      edges.position.fromArray(box.center);
      edges.renderOrder = 3;
      this.device.add(mesh, edges);
      const center = new Vector3().fromArray(box.center);
      const extent = new Vector3().fromArray(box.halfExtents);
      bounds.union(
        new Box3(
          new Vector3().copy(center).sub(extent),
          new Vector3().copy(center).add(extent),
        ),
      );
    }

    for (const sphere of constraints.spheres) {
      const outside = sphere.allowedRegion === "outside";
      const geometry = new SphereGeometry(sphere.radius, 24, 16);
      const mesh = new Mesh(
        geometry,
        translucent(outside ? wallColor : chamberColor, outside ? 0.22 : 0.1),
      );
      mesh.position.fromArray(sphere.center);
      mesh.renderOrder = 2;
      this.device.add(mesh);
      const center = new Vector3().fromArray(sphere.center);
      bounds.union(
        new Box3(
          new Vector3().copy(center).subScalar(sphere.radius),
          new Vector3().copy(center).addScalar(sphere.radius),
        ),
      );
    }

    const zToAxis = new Quaternion().setFromUnitVectors(
      new Vector3(0, 1, 0),
      new Vector3(0, 0, 1),
    );
    for (const cylinder of constraints.cylinders) {
      const outside = cylinder.allowedRegion === "outside";
      const geometry = new CylinderGeometry(
        cylinder.radius,
        cylinder.radius,
        cylinder.halfHeight * 2,
        48,
        1,
        !outside,
      );
      const mesh = new Mesh(
        geometry,
        translucent(outside ? wallColor : chamberColor, outside ? 0.22 : 0.12),
      );
      mesh.position.fromArray(cylinder.center);
      mesh.quaternion.copy(zToAxis);
      mesh.renderOrder = 2;
      const edges = new LineSegments(
        new EdgesGeometry(geometry, 30),
        edgeMaterial,
      );
      edges.position.fromArray(cylinder.center);
      edges.quaternion.copy(zToAxis);
      edges.renderOrder = 3;
      this.device.add(mesh, edges);
      const center = new Vector3().fromArray(cylinder.center);
      const extent = new Vector3(
        cylinder.radius,
        cylinder.radius,
        cylinder.halfHeight,
      );
      bounds.union(
        new Box3(
          new Vector3().copy(center).sub(extent),
          new Vector3().copy(center).add(extent),
        ),
      );
    }

    if (constraints.planes.length > 0) {
      const box = openBoxBounds(constraints.planes, bounds.max.z);
      if (box) bounds.union(box);
      const focus = (box ?? bounds).getCenter(new Vector3());
      const extent = bounds.isEmpty()
        ? 20
        : Math.max(bounds.getSize(new Vector3()).length() * 1.2, 10);
      const size =
        box?.getSize(new Vector3()) ?? new Vector3(extent, extent, extent);
      for (const plane of constraints.planes) {
        const point = new Vector3().fromArray(plane.point);
        const normal = new Vector3().fromArray(plane.inwardNormal).normalize();
        const mesh = new Mesh(
          // Rotating the local XY plane onto an X or Y wall maps
          // its corresponding local dimension to the vertical axis.
          new PlaneGeometry(
            normal.x ? size.z : size.x,
            normal.y ? size.z : size.y,
          ),
          translucent(wallColor, 0.07),
        );
        mesh.quaternion.setFromUnitVectors(new Vector3(0, 0, 1), normal);
        const offset = new Vector3().copy(focus).sub(point).dot(normal);
        mesh.position.copy(focus).addScaledVector(normal, -offset);
        mesh.renderOrder = 2;
        this.device.add(mesh);
      }
    }
  }

  private buildHighlight(cell: SceneCell): void {
    disposeGroup(this.highlight);
    const material = new MeshBasicMaterial({
      color: this.palette.highlight,
      wireframe: true,
      transparent: true,
      opacity: 0.92,
      depthTest: false,
    });
    const transform = new CapsuleTransform();
    transform.update(cell, 1.08);
    for (const [index, geometry] of capsuleGeometries().entries()) {
      const mesh = new Mesh(geometry, material);
      const matrix = transform.matrices[index];
      if (matrix === undefined) throw new Error("missing capsule transform");
      // The same topology and orientation keep highlighting on the outer
      // capsule instead of drawing the hidden halves of full spheres.
      // Copy directly: a zero-length cylinder has a singular axial scale and
      // cannot be decomposed into a finite quaternion.
      mesh.matrix.copy(matrix);
      mesh.matrixAutoUpdate = false;
      this.highlight.add(mesh);
    }
    this.highlight.visible = true;
  }

  private configureReferenceGrid(frame: SceneFrame): void {
    const layout = this.referenceGrid.forFrame(frame);
    this.grid.scale.setScalar(layout.extent / 20);
    this.grid.position.fromArray(layout.position);
  }

  private resize(host: HTMLElement): void {
    const width = Math.max(host.clientWidth, 1);
    const height = Math.max(host.clientHeight, 1);
    this.renderer.setSize(width, height, false);
    this.flow.setViewport(width, height);
    this.camera.aspect = width / height;
    this.camera.updateProjectionMatrix();
  }
}
