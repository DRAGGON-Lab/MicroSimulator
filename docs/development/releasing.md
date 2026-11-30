# Releasing the Python package

The Python package is published on PyPI as [`microsimulator`](https://pypi.org/project/microsimulator/). A release is a version tag: pushing `v<version>` runs the [`Python package`](../../.github/workflows/python-package.yml) workflow, which builds the distributions, runs each one, and uploads them.

## What a release contains

| Distribution | Backends | Installs on |
| --- | --- | --- |
| macOS arm64 wheel | CPU and Metal | macOS 26 or newer on Apple silicon |
| Linux x86-64 wheel | CPU and CUDA | glibc 2.28 or newer |
| Linux arm64 wheel | CPU | glibc 2.28 or newer |
| Source distribution | CPU, and Metal on macOS | Linux, or macOS 26 or newer, with CMake 3.25 and a C++23 compiler |

Each wheel is built against Python's stable ABI, so one wheel per platform serves every Python from 3.12 on. The workflow builds the extension with Python 3.12 and then installs and runs that same wheel under each later Python.

The Linux x86-64 wheel links the CUDA runtime statically and compiles its kernels for compute capability 7.5. It needs no CUDA Toolkit on the machine it runs on, only an NVIDIA driver recent enough for CUDA 12.8. Where there is no driver the wheel still loads, and `microsimulator devices` reports CUDA as unavailable.

The source distribution holds the C++ sources, the CMake files, and the Python package, and nothing else in the repository. `[tool.scikit-build]` in [`pyproject.toml`](../../pyproject.toml) lists what it includes, and `[tool.cibuildwheel]` holds the wheel configuration.

## The version

[`pyproject.toml`](../../pyproject.toml) states the version once. CMake reads it from there, the library compiles it in as the producer that documents record, and `microsimulator.__version__` returns the compiled value.

## Making a release

1. Set `version` in `pyproject.toml`, run `uv lock`, and merge the change to `master`.
2. Start the `Python package` workflow by hand on `master` with **Publish the result to TestPyPI** checked, then install the result into a fresh environment and run it:

   ```console
   pip install --index-url https://test.pypi.org/simple/ --extra-index-url https://pypi.org/simple/ microsimulator
   microsimulator devices
   ```

   TestPyPI accepts each version once, so a second rehearsal of the same version needs a pre-release suffix such as `0.2.0rc1`.
3. Tag the merge commit and push the tag:

   ```console
   git tag v0.2.0
   git push origin v0.2.0
   ```

   The workflow refuses a tag that does not match the version in `pyproject.toml`.

PyPI never accepts the same version twice, even after a release is deleted. A release with a defect is yanked on PyPI and followed by a new version.

## Building the distributions locally

The same builds run on a development machine. The macOS wheel takes its deployment target from the environment, and the Linux wheels are built in containers, so Docker has to be running:

```console
uv build --sdist
MACOSX_DEPLOYMENT_TARGET=26.0 uv build --wheel
uvx cibuildwheel --platform linux
```

`uv build` writes to `dist/` and `cibuildwheel` to `wheelhouse/`. On an Apple silicon machine the x86-64 Linux wheel is built under emulation, which is slow; `--archs aarch64` builds the arm64 wheel alone.

## Publishing access

PyPI and TestPyPI accept uploads from the workflow through [trusted publishing](https://docs.pypi.org/trusted-publishers/), so the repository stores no token. Each index names the publisher it trusts:

| Field | PyPI | TestPyPI |
| --- | --- | --- |
| Project name | `microsimulator` | `microsimulator` |
| Owner | `DRAGGON-Lab` | `DRAGGON-Lab` |
| Repository | `MicroSimulator` | `MicroSimulator` |
| Workflow | `python-package.yml` | `python-package.yml` |
| Environment | `pypi` | `testpypi` |

The `pypi` and `testpypi` environments are defined in the repository's settings on GitHub. Required reviewers on `pypi` make every upload wait for an approval.
