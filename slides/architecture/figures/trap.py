"""Draws the colony of a saved run of examples/microfluidic_trap.py.

Writes trap.pdf: the cells colored by their growth rate, over the nutrient and
the streamlines of the flow. It needs numpy and matplotlib:

    microsimulator run --model examples/microfluidic_trap.py --seed 42 \
        --dt 0.02 --steps 640 --output trap.json
    python slides/architecture/figures/trap.py trap.json
"""

import json
import sys
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.collections import LineCollection
from matplotlib.colors import LinearSegmentedColormap

NAVY, WALL = "#060B18", "#1B2846"
RAMP = LinearSegmentedColormap.from_list(
    "ramp", ["#440154", "#3B528B", "#21918C", "#5EC962", "#FDE725"]
)
NUTRIENT = LinearSegmentedColormap.from_list("nutrient", ["#0B1326", "#123A7A"])

with open(sys.argv[1], encoding="utf-8") as file:
    simulation = json.load(file)["simulation"]
spec = simulation["signal_grid"]["spec"]
nx, ny, nz = spec["shape"]
layer = nz // 2
x, y = (
    spec["origin"][axis] + spec["spacing"][axis] * np.arange(n) for axis, n in ((0, nx), (1, ny))
)
solid = np.array(spec["obstacles"], bool).reshape(nx, ny, nz)[:, :, layer]
nutrient = np.array(simulation["signal_grid"]["levels"]).reshape(nx, ny, nz)[:, :, layer]
faces = spec["velocity_field"]
across = np.array(faces["x_faces"]).reshape(nx + 1, ny, nz)[:, :, layer]
along = np.array(faces["y_faces"]).reshape(nx, ny + 1, nz)[:, :, layer]
u, v = (across[1:] + across[:-1]) / 2, (along[:, 1:] + along[:, :-1]) / 2
u[solid] = v[solid] = np.nan

figure = plt.figure(figsize=(6.0, 3.0), facecolor=NAVY)
axes = figure.add_axes((0, 0, 1, 1), facecolor=WALL)
extent = (y[0] - 1, y[-1] + 1, x[0] - 1, x[-1] + 1)
axes.imshow(
    np.ma.masked_where(solid, nutrient),
    origin="lower",
    extent=extent,
    cmap=NUTRIENT,
    vmin=5,
    vmax=10,
)
axes.streamplot(y, x, v, u, color="#3EA2FF", linewidth=0.45, density=1.1, arrowsize=0.5)

cells = [cell for cell in simulation["world"]["cells"] if cell.get("active", True)]
center = np.array([cell["position"] for cell in cells])[:, :2]
rate = np.array([cell["growth_rate"] for cell in cells])
half = np.array([np.array(cell["direction"])[:2] * cell["length"] / 2 for cell in cells])
segments = np.stack([center - half, center + half], axis=1)[:, :, ::-1]
points_per_micrometer = 6.0 * 72 / 120
for width, color in ((1.0, NAVY), (0.82, None)):
    lines = LineCollection(
        segments, linewidths=width * points_per_micrometer, capstyle="round", zorder=5
    )
    if color:
        lines.set_color(color)
    else:
        lines.set_cmap(RAMP)
        lines.set_array(rate)
        lines.set_clim(*np.percentile(rate, (2, 98)))
    axes.add_collection(lines)
axes.set(xlim=(-60, 60), ylim=(-20, 40), xticks=[], yticks=[])
for spine in axes.spines.values():
    spine.set_visible(False)
figure.savefig(Path(__file__).with_name("trap.pdf"), facecolor=NAVY)
