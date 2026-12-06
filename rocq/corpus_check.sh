#!/usr/bin/env bash
# Phase V, unit V5, R7-R8: the Rocq check of the corpus exported from Lean
# (docs/design-rocq.md, section 4; the format is rocq/CORPUS.md). Runs in GitHub Actions
# (.github/workflows/rocq-corpus.yml), not on the server.
#   1. builds rocq/ in the pinned MathComp image (the image of rocq/check.sh);
#   2. compiles the corpus DATA as PearlCorpus.CorpusData, then rocq/corpus/Run.v, which
#      prints the counts, the controls and the failures, and proves corpus_agrees by
#      vm_compute;
#   3. turns the output into the job summary and annotations (rocq/corpus/report.py).
# Prints ROCQ-LEAN AGREEMENT OK, or ROCQ-LEAN AGREEMENT FAILED and exits 1.
# Usage: bash rocq/corpus_check.sh DATA.v [--summary FILE]
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
IMAGE="$(sed -n 's/^IMAGE="\${ROCQ_IMAGE:-\(.*\)}"$/\1/p' "$ROOT/rocq/check.sh")"
[ -n "$IMAGE" ] || { echo "cannot read the image from rocq/check.sh"; exit 1; }
DATA="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
shift
SUMMARY=/dev/null
while [ $# -gt 0 ]; do
  case "$1" in
    --summary) SUMMARY="$2"; shift ;;
  esac
  shift
done
[ -f "$DATA" ] || { echo "no corpus file $DATA"; exit 1; }
LOG="$(mktemp)"

echo "== 1. forbidden constructs (outside comments)"
python3 -I "$ROOT/rocq/scan.py" "$ROOT/rocq" || { echo "ROCQ-LEAN AGREEMENT FAILED: forbidden constructs"; exit 1; }
SCAN="$(mktemp -d)" && cp "$DATA" "$SCAN/CorpusData.v"
python3 -I "$ROOT/rocq/scan.py" "$SCAN" || { echo "ROCQ-LEAN AGREEMENT FAILED: forbidden constructs in the corpus"; exit 1; }

echo "== 2. build, corpus, check (image $IMAGE)"
echo "corpus: $(wc -c < "$DATA") bytes, sha256 $(sha256sum "$DATA" | cut -d' ' -f1)"
docker run --rm -v "$ROOT/rocq:/src:ro" -v "$DATA:/data/CorpusData.v:ro" "$IMAGE" bash -c '
  set -uo pipefail
  if command -v opam >/dev/null 2>&1; then eval "$(opam env 2>/dev/null)" || true; fi
  mkdir -p /tmp/r && cp -r /src/. /tmp/r/ && cd /tmp/r || exit 1
  if command -v rocq >/dev/null 2>&1; then
    MK="rocq makefile"; RC="rocq compile"
  else
    MK="coq_makefile"; RC="coqc"
  fi
  echo "== build"
  $MK -f _CoqProject -o Makefile.rocq || exit 1
  make -f Makefile.rocq -j2 || { echo "FAIL: build"; exit 1; }
  mkdir -p corpus_build && cp /data/CorpusData.v corpus/Run.v corpus_build/ || exit 1
  echo "== corpus data"
  s=$(date +%s)
  $RC -Q theories PearlRocq -Q corpus_build PearlCorpus corpus_build/CorpusData.v || { echo "FAIL: corpus data"; exit 1; }
  echo "TIME data $(( $(date +%s) - s ))"
  echo "== check"
  s=$(date +%s)
  $RC -Q theories PearlRocq -Q corpus_build PearlCorpus corpus_build/Run.v
  code=$?
  echo "TIME check $(( $(date +%s) - s ))"
  echo "RUN EXIT $code"
' > "$LOG" 2>&1
code=$?
cat "$LOG"

echo "== 3. report"
python3 -I "$ROOT/rocq/annotate.py" "$LOG" /dev/null || true
python3 -I "$ROOT/rocq/corpus/report.py" "$LOG" "$DATA" "$SUMMARY"
rep=$?
if [ "$code" -ne 0 ] || [ "$rep" -ne 0 ]; then
  echo "ROCQ-LEAN AGREEMENT FAILED"
  exit 1
fi
echo "ROCQ-LEAN AGREEMENT OK"
