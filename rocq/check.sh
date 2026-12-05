#!/usr/bin/env bash
# Phase V, unit V5: the gate for every commit that touches rocq/ (docs/design-rocq.md,
# section 1). Runs in GitHub Actions (.github/workflows/rocq.yml), not on the server.
#   1. no forbidden constructs outside comments (rocq/scan.py);
#   2. the build, and the assumptions of every theorem in rocq/audit.txt (rocq/build.sh),
#      inside the pinned MathComp image, or with --local where Rocq is installed;
#   3. every Rocq error as an annotation (rocq/annotate.py).
# Prints ROCQ CHECK OK, or ROCQ CHECK FAILED and exits 1.
# Usage: bash rocq/check.sh [--local] [--summary FILE]
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
IMAGE="${ROCQ_IMAGE:-mathcomp/mathcomp:2.6.0-rocq-prover-9.3@sha256:6bf12b95e479f557c1a83cbe602975e84155ec8e9676a84403cf23b65f8f9842}"
LOCAL=0
SUMMARY=/dev/null
while [ $# -gt 0 ]; do
  case "$1" in
    --local) LOCAL=1 ;;
    --summary) SUMMARY="$2"; shift ;;
  esac
  shift
done
LOG="$(mktemp)"
fail() { echo "FAIL: $1"; echo "ROCQ CHECK FAILED"; echo "**ROCQ CHECK FAILED**: $1" >> "$SUMMARY"; exit 1; }

echo "== 1. forbidden constructs (outside comments)"
python3 -I "$ROOT/rocq/scan.py" "$ROOT/rocq" || fail "forbidden constructs"

echo "== 2. build and assumptions"
if [ "$LOCAL" -eq 1 ]; then
  WORK="$(mktemp -d)"
  cp -r "$ROOT/rocq/." "$WORK/"
  bash "$WORK/build.sh" > "$LOG" 2>&1
  code=$?
else
  echo "  image: $IMAGE"
  docker run --rm -v "$ROOT/rocq:/src:ro" "$IMAGE" \
    bash -c 'mkdir -p /tmp/r && cp -r /src/. /tmp/r/ && bash /tmp/r/build.sh' > "$LOG" 2>&1
  code=$?
fi
cat "$LOG"

echo "== 3. annotations"
python3 -I "$ROOT/rocq/annotate.py" "$LOG" "$SUMMARY"

[ "$code" -eq 0 ] || fail "build or audit (exit $code)"
grep -q "^ROCQ BUILD OK$" "$LOG" || fail "build did not finish"
echo "ROCQ CHECK OK"
echo "**ROCQ CHECK OK**" >> "$SUMMARY"
