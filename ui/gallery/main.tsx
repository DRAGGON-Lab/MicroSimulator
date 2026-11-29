// The gallery: every part of the kit, in every state, in the theme chosen at
// its top. It is what is looked at when the kit is reviewed.

import {
  FolderOpen,
  History,
  Maximize2,
  Moon,
  Pause,
  PencilRuler,
  Play,
  Plus,
  RotateCcw,
  Save,
  StepForward,
  Sun,
  Trash2,
} from "lucide-react";
import { StrictMode, useState, type ReactNode } from "react";
import { createRoot } from "react-dom/client";

import {
  Banner,
  Button,
  Checkbox,
  Chip,
  ColorRamp,
  Dialog,
  EmptyState,
  Field,
  IconButton,
  Kbd,
  KitProvider,
  ListRow,
  Logo,
  Wordmark,
  LogoMark,
  Menu,
  NumberField,
  PanelSection,
  Popover,
  PropertyList,
  PlaceTabs,
  Segmented,
  Select,
  Separator,
  Slider,
  Spinner,
  Stat,
  Switch,
  Tabs,
  TextArea,
  TextField,
  toast,
  Tooltip,
  useTheme,
} from "../src/index.ts";

import "../src/theme.css";

function Group({ title, children }: { title: string; children: ReactNode }) {
  return (
    <section className="border-t border-line py-7">
      <h2 className="font-display text-[15px] font-semibold">{title}</h2>
      <div className="mt-4 flex flex-wrap items-start gap-x-10 gap-y-6">
        {children}
      </div>
    </section>
  );
}

function Sample({
  label,
  width,
  children,
}: {
  label: string;
  width?: string;
  children: ReactNode;
}) {
  return (
    <div className={width ?? "w-auto"}>
      <div className="mb-2 text-[12px] text-quiet">{label}</div>
      {children}
    </div>
  );
}

const devices = [
  { value: "TrapChannel", label: "Trap and channel" },
  { value: "BiopixelTrap", label: "Biopixel trap" },
  {
    value: "Layout",
    label: "Layout",
    description: "Fluid drawn as boxes on a common floor",
  },
  { value: "Dish", label: "Dish" },
  { value: "Chamber", label: "Chamber", disabled: true },
] as const;

function Gallery() {
  const theme = useTheme();
  const [on, setOn] = useState(true);
  const [device, setDevice] =
    useState<(typeof devices)[number]["value"]>("TrapChannel");
  const [place, setPlace] = useState<"Model" | "Run">("Run");
  const [axis, setAxis] = useState<"x" | "y" | "z">("z");
  const [tab, setTab] = useState<"run" | "display" | "cell">("display");
  const [slice, setSlice] = useState(4);
  const [step, setStep] = useState<number | undefined>(0.02);
  const [name, setName] = useState("microfluidic-trap");
  const [asking, setAsking] = useState(false);

  return (
    <div className="mx-auto max-w-[1180px] px-10 pb-24 text-[13px]">
      <header className="flex items-center justify-between py-8">
        <div>
          <Logo size={30} />
          <p className="mt-2 text-muted">
            The design kit: every control, in every state.
          </p>
        </div>
        <Segmented
          aria-label="Theme"
          value={theme.theme}
          onChange={theme.choose}
          options={[
            { value: "dark", label: "Dark", icon: <Moon /> },
            { value: "light", label: "Light", icon: <Sun /> },
          ]}
        />
      </header>

      <Group title="Brand">
        <Sample label="Wordmark">
          <Logo size={44} />
        </Sample>
        <Sample label="Name written out, to be read">
          <div className="flex flex-col items-start gap-3">
            <Wordmark size={44} />
            <Wordmark size={22} />
          </div>
        </Sample>
        <Sample label="Mark">
          <div className="flex items-end gap-4">
            <LogoMark size={56} />
            <LogoMark size={32} />
            <LogoMark size={20} />
          </div>
        </Sample>
        <Sample label="Gradient, action, ramp" width="w-64">
          <div className="flex flex-col gap-2">
            <div className="h-6 rounded-control bg-[image:var(--ms-gradient)]" />
            <div className="h-6 rounded-control bg-[image:var(--ms-gradient-action)]" />
            <div className="h-6 rounded-control bg-[image:var(--ms-ramp)]" />
          </div>
        </Sample>
        <Sample label="Surfaces and ink" width="w-72">
          <div className="grid grid-cols-4 overflow-hidden rounded-panel border border-line text-[11px]">
            {(
              [
                ["canvas", "bg-canvas"],
                ["surface", "bg-surface"],
                ["raised", "bg-raised"],
                ["hover", "bg-hover"],
              ] as const
            ).map(([name, tone]) => (
              <div key={name} className={`${tone} px-2 py-4 text-muted`}>
                {name}
              </div>
            ))}
          </div>
          <p className="mt-3 text-ink">Ink for what is read first.</p>
          <p className="text-muted">Muted for labels and what supports it.</p>
          <p className="text-quiet">Quiet for hints and units.</p>
        </Sample>
      </Group>

      <Group title="Type">
        <Sample label="Display: Outfit" width="w-80">
          <p className="font-display text-[28px] leading-tight font-semibold tracking-[-0.02em]">
            Quorum clock
          </p>
          <p className="font-display text-[19px] font-semibold tracking-[-0.01em]">
            Open a model to run it
          </p>
          <p className="font-display text-[22px] font-semibold tabular-nums">
            12,480
          </p>
        </Sample>
        <Sample label="Interface: Inter" width="w-80">
          <p className="text-[13px] font-semibold">Run settings</p>
          <p>
            A model says what cells do and where they live. A run is one
            execution of it.
          </p>
          <p className="text-[12px] text-muted">
            Step 1,204 of 5,000, at time 24.08
          </p>
        </Sample>
        <Sample label="Formulas and paths: JetBrains Mono" width="w-80">
          <p className="font-mono text-[12.5px]">
            1 * max(nutrient, 0) / (5 + max(nutrient, 0))
          </p>
          <p className="font-mono text-[12.5px] text-muted">
            $.spec.strains[1].name
          </p>
        </Sample>
      </Group>

      <Group title="Buttons">
        <Sample label="Primary: one to a screen">
          <div className="flex items-center gap-2">
            <Button variant="primary">
              <Play /> Run
            </Button>
            <Button variant="primary" size="sm">
              <Play /> Play
            </Button>
            <Button variant="primary" disabled>
              Run
            </Button>
            <Button variant="primary" loading>
              Starting
            </Button>
          </div>
        </Sample>
        <Sample label="Large, for a page's call to action">
          <div className="flex items-center gap-2">
            <Button variant="primary" size="lg">
              <FolderOpen /> Download
            </Button>
            <Button size="lg">Read the docs</Button>
            <Button variant="primary" size="lg" disabled>
              Download
            </Button>
          </div>
        </Sample>
        <Sample label="Solid, subtle, ghost, danger">
          <div className="flex items-center gap-2">
            <Button variant="solid">
              <FolderOpen /> Open
            </Button>
            <Button>
              <History /> Continue a checkpoint
            </Button>
            <Button variant="ghost">Cancel</Button>
            <Button variant="danger">
              <Trash2 /> Remove strain
            </Button>
            <Button disabled>
              <Save /> Save
            </Button>
          </div>
        </Sample>
        <Sample label="Icon buttons, with tooltips">
          <div className="flex items-center gap-1">
            <IconButton label="Take one step">
              <StepForward />
            </IconButton>
            <IconButton label="Return to step zero">
              <RotateCcw />
            </IconButton>
            <IconButton label="Frame the colony" variant="subtle">
              <Maximize2 />
            </IconButton>
            <IconButton label="Add a strain" variant="subtle" size="sm">
              <Plus />
            </IconButton>
            <IconButton label="Pause" disabled>
              <Pause />
            </IconButton>
          </div>
        </Sample>
      </Group>

      <Group title="Fields">
        <Sample label="Text and number, beside their labels" width="w-80">
          <div className="flex flex-col gap-2.5">
            <Field label="Resource name">
              <TextField value={name} onCommit={setName} mono />
            </Field>
            <Field
              label="Time step"
              hint="In the model's unit of time, minutes."
            >
              <NumberField
                value={step}
                onCommit={setStep}
                minimum={0}
                step={0.01}
                suffix="min"
              />
            </Field>
            <Field label="Stop after steps">
              <NumberField
                value={undefined}
                onCommit={() => undefined}
                integer
                placeholder="Never"
              />
            </Field>
            <Field
              label="Seed"
              error="A seed is a whole number that is not negative"
            >
              <TextField value="-4" onCommit={() => undefined} />
            </Field>
            <Field label="Backend">
              <TextField value="Metal" onCommit={() => undefined} disabled />
            </Field>
          </div>
        </Sample>
        <Sample label="Above their labels, for a wide value" width="w-80">
          <div className="flex flex-col gap-3">
            <Field label="Growth" layout="above" hint="Reads signal nutrient.">
              <TextArea
                mono
                rows={2}
                value="1 * max(nutrient, 0) / (5 + max(nutrient, 0))"
                onCommit={() => undefined}
              />
            </Field>
            <Field
              label="Dies when"
              layout="above"
              error="toxin is no signal, species, or property of this model"
            >
              <TextField mono value="toxin > 9" onCommit={() => undefined} />
            </Field>
          </div>
        </Sample>
      </Group>

      <Group title="Choices">
        <Sample label="Select" width="w-56">
          <div className="flex flex-col gap-2.5">
            <Select
              aria-label="Device"
              value={device}
              options={devices}
              onChange={setDevice}
            />
            <Select
              aria-label="Device, disabled"
              value={device}
              options={devices}
              onChange={setDevice}
              disabled
            />
          </div>
        </Sample>
        <Sample label="Switch and checkbox" width="w-56">
          <div className="flex flex-col gap-2.5">
            <Switch
              label="Show a slice of a signal"
              checked={on}
              onChange={setOn}
            />
            <Switch
              label="Show the device's walls"
              checked={false}
              onChange={() => undefined}
              disabled
            />
            <Checkbox label="Fixed in place" checked={on} onChange={setOn} />
            <Checkbox
              label="Adds length"
              checked={false}
              onChange={() => undefined}
            />
          </div>
        </Sample>
        <Sample label="Slider" width="w-56">
          <div className="flex items-center gap-3">
            <Slider
              aria-label="Slice"
              value={slice}
              onChange={setSlice}
              minimum={0}
              maximum={11}
            />
            <span className="w-5 text-right text-muted">{slice}</span>
          </div>
          <Slider
            aria-label="Slice, disabled"
            value={3}
            onChange={() => undefined}
            minimum={0}
            maximum={11}
            disabled
          />
        </Sample>
        <Sample label="Place tabs">
          <PlaceTabs
            aria-label="A document's two parts"
            value={place}
            onChange={setPlace}
            options={[
              { value: "Model", label: "Model", icon: <PencilRuler /> },
              { value: "Run", label: "Run", icon: <Play /> },
            ]}
          />
        </Sample>
        <Sample label="Segmented">
          <div className="flex flex-col items-start gap-2.5">
            <Segmented
              aria-label="The document's two parts"
              value={place}
              onChange={setPlace}
              options={[
                { value: "Model", label: "Model" },
                { value: "Run", label: "Run" },
              ]}
            />
            <Segmented
              aria-label="Slice across"
              size="sm"
              value={axis}
              onChange={setAxis}
              options={[
                { value: "x", label: "x" },
                { value: "y", label: "y" },
                { value: "z", label: "z" },
              ]}
            />
          </div>
        </Sample>
      </Group>

      <Group title="Panels">
        <Sample label="A docked panel: tabs, sections, properties" width="w-80">
          <div className="overflow-hidden rounded-panel border border-line bg-surface">
            <Tabs
              aria-label="Run panel"
              value={tab}
              onChange={setTab}
              tabs={[
                { value: "run", label: "Run" },
                { value: "display", label: "Display" },
                { value: "cell", label: "Cell" },
              ]}
            />
            <PanelSection title="Cells">
              <Field label="Color by">
                <Select
                  value="species"
                  onChange={() => undefined}
                  options={[
                    { value: "strain", label: "Strain" },
                    { value: "species", label: "Species level" },
                  ]}
                />
              </Field>
              <ColorRamp label="GFP" minimum="0" maximum="7.42" />
              <ColorRamp
                ramp="change"
                label="Flow disturbance"
                minimum="0"
                maximum="1.1 length/time"
              />
            </PanelSection>
            <PanelSection
              title="Strains"
              count={2}
              action={
                <IconButton label="Add a strain" size="sm">
                  <Plus />
                </IconButton>
              }
            >
              <PropertyList
                rows={[
                  ["Parent", "A founder"],
                  ["Length", "3.412"],
                  ["Growth rate", "0.8731"],
                  ["Position", "12.4, -3.02, 0"],
                ]}
              />
            </PanelSection>
            <PanelSection title="Numerics" defaultOpen={false}>
              <p>Folded.</p>
            </PanelSection>
          </div>
        </Sample>
        <Sample label="Stats, chips, keys" width="w-72">
          <div className="flex gap-6">
            <Stat label="Step" value="1,204" />
            <Stat label="Time" value="24.08" />
            <Stat label="Cells" value="3,912" />
          </div>
          <div className="mt-5 flex flex-wrap gap-1.5">
            <Chip>Model</Chip>
            <Chip tone="accent">Trap and channel</Chip>
            <Chip tone="live" dot>
              Running
            </Chip>
            <Chip tone="warning">Not saved</Chip>
            <Chip tone="danger">2 issues</Chip>
          </div>
          <div className="mt-5 flex items-center gap-1.5 text-muted">
            <Kbd>Space</Kbd> plays and pauses <Separator vertical />
            <Kbd>⌘</Kbd>
            <Kbd>O</Kbd> opens <Spinner />
          </div>
        </Sample>
        <Sample label="Rows of a list" width="w-80">
          <div className="-mx-3">
            <ListRow
              title="Microfluidic trap"
              description="Trap and channel, 1 strain, nutrient"
              onClick={() => undefined}
              trailing={<Chip>Example</Chip>}
            />
            <ListRow
              title="Danino clock"
              description="Trap and channel, 1 strain, AHL and nutrient"
              onClick={() => undefined}
              selected
            />
            <ListRow title="Conjugation" onClick={() => undefined} />
          </div>
        </Sample>
      </Group>

      <Group title="Messages">
        <Sample label="Banners" width="w-[30rem]">
          <div className="flex flex-col gap-2">
            <Banner
              tone="danger"
              title="This model cannot run yet"
              onDismiss={() => undefined}
            >
              <span className="font-mono text-[12px]">
                $.spec.strains[1].name
              </span>{" "}
              strain 'cell' is named twice
            </Banner>
            <Banner
              tone="warning"
              action={<Button size="sm">Set a time step</Button>}
            >
              This model states no time step. Give the run one.
            </Banner>
            <Banner>The run's stop rule holds at step 5,000.</Banner>
          </div>
        </Sample>
        <Sample label="Overlays: open them">
          <div className="flex flex-wrap items-center gap-2">
            <Tooltip label="Frames the colony">
              <Button>Tooltip</Button>
            </Tooltip>
            <Popover trigger={<Button>Popover</Button>}>
              <div className="w-56">
                <Field label="Position">
                  <Slider
                    value={slice}
                    onChange={setSlice}
                    minimum={0}
                    maximum={11}
                  />
                </Field>
              </div>
            </Popover>
            <Menu
              trigger={<Button>Menu</Button>}
              items={[
                {
                  label: "Open a document",
                  icon: <FolderOpen />,
                  shortcut: "⌘O",
                  onSelect: () => undefined,
                },
                {
                  label: "Continue a checkpoint",
                  icon: <History />,
                  onSelect: () => undefined,
                },
                {
                  label: "Save",
                  icon: <Save />,
                  shortcut: "⌘S",
                  onSelect: () => undefined,
                  disabled: true,
                },
                {
                  label: "Close the document",
                  onSelect: () => undefined,
                  separated: true,
                  danger: true,
                },
              ]}
            />
            <Button onClick={() => setAsking(true)}>Dialog</Button>
            <Button
              onClick={() =>
                toast({
                  title: "Checkpoint saved",
                  description: "trap.json, at step 1,204",
                })
              }
            >
              Toast
            </Button>
          </div>
          <Dialog
            open={asking}
            onOpenChange={setAsking}
            title="Replace the open document?"
            description="microfluidic trap has changes that are not saved to a file."
            actions={
              <>
                <Button variant="ghost" onClick={() => setAsking(false)}>
                  Cancel
                </Button>
                <Button variant="solid" onClick={() => setAsking(false)}>
                  Replace it
                </Button>
              </>
            }
          />
        </Sample>
        <Sample label="An empty place" width="w-80">
          <div className="h-56 overflow-hidden rounded-panel bg-stage">
            <EmptyState
              onStage
              art={<LogoMark size={40} />}
              title="The stage is empty"
              actions={
                <Button variant="primary">
                  <Play /> Run
                </Button>
              }
            >
              Start the run to see the model's founders at step zero.
            </EmptyState>
          </div>
        </Sample>
      </Group>
    </div>
  );
}

const asked = new URLSearchParams(window.location.search).get("theme");
createRoot(document.querySelector("#root") as HTMLElement).render(
  <StrictMode>
    <KitProvider
      {...(asked === "light" || asked === "dark" ? { theme: asked } : {})}
    >
      <Gallery />
    </KitProvider>
  </StrictMode>,
);
