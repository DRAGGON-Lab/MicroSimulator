#!/usr/bin/env bash
# Writes what the library says of the example models of the format, and of the
# models in tests/well_posedness, to MicroSimulatorTest/verdicts.txt. The
# engine's tests hold its own check to these verdicts.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."

lake build check_model >&2
status=0
lake exe check_model ../spec/v1alpha1/examples/*.model.json \
  ../tests/well_posedness/*.model.json \
  >MicroSimulatorTest/verdicts.txt || status=$?
# 1 says that a model is not proved, and 2 that a file cannot be read.
[[ "${status}" -le 1 ]]
