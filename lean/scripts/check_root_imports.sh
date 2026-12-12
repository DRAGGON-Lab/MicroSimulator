#!/bin/sh
# Checks that every module of the library is imported by its root, so that none is left out of
# the build, the linters, and `import MicroSimulator`: a module of a subsystem by the subsystem's
# root `MicroSimulator/<Subsystem>.lean`, and a module beside the subsystems by
# `MicroSimulator.lean`.
set -eu
cd "$(dirname "$0")/.."

missing=0
check() {
  if ! grep -q "^public import $2\$" "$1"; then
    echo "$1 does not import $2"
    missing=1
  fi
}
for file in $(find MicroSimulator -mindepth 1 -maxdepth 1 -name '*.lean' | sort); do
  check MicroSimulator.lean "$(echo "${file%.lean}" | tr / .)"
done
for directory in $(find MicroSimulator -mindepth 1 -maxdepth 1 -type d | sort); do
  subsystem=$(basename "${directory}")
  for file in $(find "${directory}" -name '*.lean' | sort); do
    check "MicroSimulator/${subsystem}.lean" "$(echo "${file%.lean}" | tr / .)"
  done
done
exit "${missing}"
