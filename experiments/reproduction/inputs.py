"""Verify the exact original inputs before fitting a model or scoring its predictions."""

import argparse
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

INPUTS = {
    "Ecoli_data.zip": (
        "sha256",
        "b24ba9a5246ec8f19e0865d72e2e51f1fb152d33189a0d1ddc82f79b6ff99a49",
    ),
    "gradient.csv": ("sha256", "afe82b1c2aa3f79e6fb705a24c5259ff4a08fba85e64cf4cb1b9f01f9a9328c6"),
    "independent800.csv": (
        "sha256",
        "77ee86f173cce95bc6b87b3f6aa23c9e080bc81a25db89f5b2eb67d56a7308f8",
    ),
    "gradient-count.csv": (
        "sha256",
        "ffa93c326b1a364171ecc3d83a12880fb9bc1e2e474c38128f2338d38d735993",
    ),
    "gradient-sem.csv": (
        "sha256",
        "3c8232b79f2c4132674a977097dae0658d3c1f781fcd38f9f1e30eb0c37df1ba",
    ),
    "independent800-count.csv": (
        "sha256",
        "2cf1e9955a2e076c9ee9c60f41b41f14a18f223e1a96cfd6295d195f726ada5e",
    ),
    "independent800-sem.csv": (
        "sha256",
        "8068caa4a460557fef9b0e77f0b319e2d1aa3f72e206802f246b158ea64e1609",
    ),
    "dataFig2C.mat": ("sha256", "07a84285c8ccfb903aa6891c930a7100f4936659ffdabda4df21e79fddddbdaf"),
    "GrowthChannelExperiments.zip": ("md5", "a174564e1b56c530becf376c04064e9b"),
    "GrowthChamberExperiments.zip": ("md5", "26c17b62a6ce222a4c5a2bb73dcc52e7"),
}


def check(path, name):
    algorithm, expected = INPUTS[name]
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, algorithm).hexdigest()
    if digest != expected:
        raise ValueError(f"{name} checksum mismatch: {digest}")


def verified(directory, name):
    path = directory / name
    check(path, name)
    return path


def save(path, value):
    path.write_text(json.dumps(value, indent=2, allow_nan=False) + "\n", encoding="utf-8")


SOURCES = {
    "jun": {"Ecoli_data.zip": "https://jun.ucsd.edu/files/repository/Ecoli_data.zip"},
    "dal-co": {
        "gradient-count.csv": "https://borealisdata.ca/api/access/datafile/75570",
        "gradient-sem.csv": "https://borealisdata.ca/api/access/datafile/75553",
        "independent800-count.csv": "https://borealisdata.ca/api/access/datafile/75578",
        "independent800-sem.csv": "https://borealisdata.ca/api/access/datafile/75588",
        "dataFig2C.mat": "https://borealisdata.ca/api/access/datafile/75501",
        "gradient.csv": "https://borealisdata.ca/api/access/datafile/75496",
        "independent800.csv": "https://borealisdata.ca/api/access/datafile/75514",
    },
    "hornung": {
        name: f"https://zenodo.org/api/records/998797/files/{name}/content"
        for name in ("GrowthChannelExperiments.zip", "GrowthChamberExperiments.zip")
    },
}


def fetch(directory, study):
    directory.mkdir(parents=True, exist_ok=True)
    for name, url in SOURCES[study].items():
        path = directory / name
        if path.exists():
            check(path, name)
            continue
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            pending = Path(tmp) / name
            subprocess.run(
                ["curl", "--fail", "--location", "--retry", "3", "--output", str(pending), url],
                check=True,
            )
            check(pending, name)
            pending.replace(path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("studies", nargs="+", choices=tuple(SOURCES))
    opts = parser.parse_args()
    for study in opts.studies:
        fetch(opts.directory, study)
