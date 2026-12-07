#!/bin/sh
# Checks that the root module imports every module of the library, so that
# none is left out of the build, the linters, and `import MicroSimulator`.
set -eu
cd "$(dirname "$0")/.."

missing=0
for file in $(find MicroSimulator -name '*.lean' | sort); do
  module=$(echo "${file%.lean}" | tr / .)
  if ! grep -q "^public import ${module}\$" MicroSimulator.lean; then
    echo "MicroSimulator.lean does not import ${module}"
    missing=1
  fi
done
exit "${missing}"
