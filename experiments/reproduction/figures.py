"""Draw comparisons from the archived results without re-running a simulation."""

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OBS = "#293747"
MODEL = "#b5552e"
BASE = "#258885"


def data(root, filename):
    return json.loads((root / filename).read_text())


def figures(root):
    j = data(root, "mother-machine.json")
    fig, ax = plt.subplots(figsize=(8, 4))
    y = np.arange(len(j))
    for offset, policy, label, color in (
        (-0.24, None, "Measured", OBS),
        (-0.08, "absolute", "Absolute threshold", "#9b939a"),
        (0.08, "adder", "Adder", BASE),
        (0.24, "birth_dependent", "Birth-dependent adder", MODEL),
    ):
        for i, r in enumerate(j.values()):
            rec = r[policy]["lineage"] if policy else r["measured"]
            lo, hi = rec["cluster_slope_interval"]
            ax.plot([lo, hi], [i + offset] * 2, color=color, lw=1.3)
            ax.plot(
                rec["added_vs_birth_slope"],
                i + offset,
                "o",
                ms=4,
                color=color,
                label=label if i == 0 else None,
            )
    ax.axvline(0, lw=0.8, color="0.7")
    ax.set_yticks(y, list(j))
    ax.invert_yaxis()
    ax.set_xlabel("Slope of added length versus birth length")
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, 1.18), ncol=4, frameon=False, fontsize=8)
    fig.tight_layout()
    fig.savefig(root / "division.png", dpi=160)
    plt.close(fig)

    dc = data(root, "dal-co.json")
    fig, axes = plt.subplots(2, 2, figsize=(8, 5.7), sharex=True, sharey=True)
    x = np.arange(4, 60)
    for (feed, meas), ax in zip(dc["observed"].items(), axes.flat, strict=True):
        ax.fill_between(
            x,
            np.array(meas["chamber_p10_per_h"], float),
            np.array(meas["chamber_p90_per_h"], float),
            color=OBS,
            alpha=0.12,
        )
        ax.plot(x, meas["profile_per_h_at_4_to_59_um"], color=OBS, label="Measured")
        for name, label, color in (
            ("nutrient", "Nutrient only", BASE),
            ("nutrient_and_load", "Nutrient and load", MODEL),
        ):
            runs = [
                v["profile_per_h_at_4_to_59_um"]
                for v in dc["models"][name]["runs"]
                if v["feed"] == int(feed)
                and (v["bins"], v["dt_minutes"], v["warm_minutes"]) == (30, 2, 120)
            ]
            ax.plot(x, np.mean(np.array(runs, float), axis=0), color=color, label=label)
        ax.set_title(f"{feed} µM  ·  " + ("calibration" if feed in ("500", "800") else "reserved"))
        ax.axhline(0.05, color=".6", ls=":", lw=0.7)
        ax.set_xlim(15, 55)
        ax.set_xticks([15, 25, 35, 45, 55])
        ax.set_ylim(-0.04, 0.80)
    fig.supxlabel("Depth from chamber opening (µm)")
    fig.supylabel("Single-cell elongation rate (h⁻¹)")
    axes[0, 0].legend(frameon=False, fontsize=8)
    fig.tight_layout()
    fig.subplots_adjust(wspace=0.16)
    fig.savefig(root / "glucose-profiles.png", dpi=160)
    plt.close(fig)

    ch = data(root, "hornung-channel.json")
    cm = data(root, "hornung-chamber.json")
    fig, axes = plt.subplots(2, 3, figsize=(9, 5.4))
    for ax, feed in zip(axes[:, :2].flat, (48.75, 97.5, 390.0, 585.0), strict=True):
        records = [r for r in ch["series"].values() if r["feed_uM"] == feed]
        for i, r in enumerate(records):
            ax.plot(
                ch["distance_um"],
                r["velocity_um_h"],
                color=OBS,
                alpha=0.55,
                lw=1,
                label="PIV series" if i == 0 else None,
            )
        ax.plot(ch["distance_um"], records[0]["predicted_um_h"], color=MODEL, label="Native field")
        ax.set_title(f"{feed:g} µM channel")
        ax.set_xlabel("Distance from center (µm)")
        ax.set_ylabel("Cell velocity (µm/h)")
    axes[0, 0].legend(frameon=False, fontsize=8)
    for ax, feed in zip(axes[:, 2], (19.5, 195.0), strict=True):
        first = True
        for obs in cm.values():
            if obs["feed_uM"] != feed:
                continue
            t = obs["interval_h"] * np.arange(len(obs["predicted_um2"]))
            ax.plot(
                t,
                obs["observed_um2"],
                color=OBS,
                alpha=0.55,
                lw=1,
                label="Microscopy" if first else None,
            )
            ax.plot(
                t,
                obs["predicted_um2"],
                color=MODEL,
                alpha=0.65,
                lw=1,
                label="Native rods" if first else None,
            )
            first = False
        if feed == 19.5:
            ax.legend(frameon=False, fontsize=8)
        ax.set_title(f"{feed:g} µM chamber")
        ax.set_xlabel("Time from first frame (h)")
        ax.set_ylabel("Colony area (µm²)")
    fig.tight_layout()
    fig.savefig(root / "hornung-transfer.png", dpi=160)
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence", type=Path)
    figures(p.parse_args().evidence)
