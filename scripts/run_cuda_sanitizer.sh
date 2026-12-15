#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
case "${SOLVE_LOOP:-}" in
  ON|OFF) ;;
  *) echo "Set SOLVE_LOOP to ON or OFF" >&2; exit 2 ;;
esac

report=build/cuda-sanitizer-report
mkdir -p build
mkdir "$report"
{
  git rev-parse HEAD
  echo "SOLVE_LOOP=$SOLVE_LOOP"
  nvcc --version
  nvidia-smi --query-gpu=name,driver_version,compute_cap --format=csv
  compute-sanitizer --version
} 2>&1 | tee "$report/environment.log"

export CMAKE_ARGS="-DMICROSIMULATOR_ENABLE_CUDA=ON -DMICROSIMULATOR_ENABLE_METAL=OFF -DMICROSIMULATOR_BUILD_TESTS=OFF -DCMAKE_CUDA_ARCHITECTURES=native -DMICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP=$SOLVE_LOOP"
uv sync --locked --all-extras --reinstall-package microsimulator 2>&1 | tee "$report/build.log"
python=.venv/bin/python
"$python" -c 'import microsimulator as ms; assert ms.backend_device_count(ms.BackendKind.CUDA) > 0'
tests=(-m pytest -q python/tests/test_cuda_workspaces.py -k multiblock_contact)

check_replay() {
  local name=$1
  shift
  "$@" "$python" "${tests[@]}" --junitxml="$report/$name.xml" 2>&1 | tee "$report/$name.log" || return 1
  # A skipped test or a missing replay case must not produce a clean result.
  "$python" - "$report/$name.xml" <<'PY'
import sys
import xml.etree.ElementTree as ET

cases = ET.parse(sys.argv[1]).findall(".//testcase")
if len(cases) < 2 or any(case.find("skipped") is not None for case in cases):
    sys.exit("Incomplete CUDA replay coverage")
PY
}

check_replay baseline
failed=0
for tool in memcheck synccheck racecheck initcheck; do
  if check_replay "$tool" compute-sanitizer --tool "$tool" --error-exitcode 86 &&
     grep -Eq '(ERROR SUMMARY: 0 errors|RACECHECK SUMMARY: 0 hazards)' "$report/$tool.log"; then
    result=pass
  else
    result=fail
    failed=1
  fi
  printf '%s\t%s\n' "$tool" "$result" | tee -a "$report/results.tsv"
done
exit "$failed"
