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
