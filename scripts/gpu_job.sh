#!/usr/bin/env bash
# Runs in the C3 job that scripts/gpu.py submits, from the folder it uploads: checks the source out,
# runs the command in it, and hands over what is to be kept.

set -euo pipefail

upload="${PWD}"
source_dir="${HOME}/source"

# The image has the compilers and the CUDA Toolkit, and its root cannot be written. Only the
# programs named here are put on the path, so that a build finds no library of theirs.
tools="${HOME}/tools"
mkdir -p "${tools}/bin"
tar --no-same-owner -xjf "${upload}/micromamba.tar.bz2" -C "${tools}" bin/micromamba
"${tools}/bin/micromamba" create --quiet --yes --root-prefix "${tools}/conda" \
  --prefix "${tools}/packages" --channel conda-forge --override-channels \
  "cmake=3.31" git ninja uv
for program in cmake ctest git ninja uv uvx; do
  ln -s "${tools}/packages/bin/${program}" "${tools}/bin/${program}"
done
export PATH="${PATH}:${tools}/bin"
# C3 points uv at an environment on network storage; the checkout's own is on the local disk.
unset UV_PROJECT_ENVIRONMENT

commit="$(cat "${upload}/commit")"
git init --quiet "${source_dir}"
cd "${source_dir}"
git fetch --quiet "${upload}/source.bundle" 'refs/gpu/*:refs/gpu/*'
git -c advice.detachedHead=false checkout --quiet --detach "${commit}"

keep() {
  status=$?
  trap - EXIT
  while IFS= read -r path; do
    if [[ -e "${path}" ]]; then
      # Results hold regular files alone.
      mkdir -p "${C3_ARTIFACTS_DIR}/$(dirname "${path}")"
      cp -RL "${path}" "${C3_ARTIFACTS_DIR}/$(dirname "${path}")/"
    else
      printf 'nothing to keep at %s\n' "${path}" >&2
    fi
  done <"${upload}/keep"
  exit "${status}"
}
trap keep EXIT

bash "${upload}/command.sh"
