#!/usr/bin/env bash
# Independent kernel check of the built library with `leanchecker`, the checker that ships
# with the Lean toolchain (the former lean4checker, built into Lean since v4.28.0).
#
#   verification/kernel_check.sh           per-module mode, every library module
#   verification/kernel_check.sh --fresh   fresh mode, the root module PearlDoCalculus
#
# Per-module mode: for each module, `leanchecker M` loads the module's imports from their
# .olean files, then sends every constant the module itself declares (all its module data
# parts, private ones included) to the kernel again, in a new environment built from those
# imports. Inductive types are re-added and their constructors and recursors must come out
# identical to the stored ones. The imports themselves are trusted as stored.
#
# Fresh mode: `leanchecker --fresh PearlDoCalculus` loads the root module and replays every
# constant in its import closure (Lean core, Mathlib, and this library) into an empty
# environment, so nothing is trusted from the .olean files except the declarations
# themselves.
#
# leanchecker checks every .olean under the prefix, so a stale .olean of a deleted source
# file makes the check fail; the script also compares the replayed modules with the
# source files.
#
# Needs a finished `lake build`. Run it under the machine's memory cap, for example
#   systemd-run --user --scope -p MemoryMax=2500M nice -n 19 env LEAN_NUM_THREADS=1 \
#     verification/kernel_check.sh
set -u
cd "$(git rev-parse --show-toplevel)" || exit 1
echo "leanchecker of $(lake env lean --version)"
echo "commit $(git rev-parse --short HEAD) ($(git describe --tags --always))"

if [ "${1:-}" = "--fresh" ]; then
  start=$(date +%s)
  if lake env leanchecker --fresh PearlDoCalculus; then
    echo "FRESH OK PearlDoCalculus ($(( $(date +%s) - start )) s)"
  else
    echo "FRESH FAILED PearlDoCalculus ($(( $(date +%s) - start )) s)"; exit 1
  fi
  exit 0
fi

# `leanchecker T` checks every module whose name starts with `T`, so the root name covers
# the root module and all of PearlDoCalculus.*, each replayed once. `-v` prints one
# "replaying M" line per module; the exit code is nonzero if any module fails.
start=$(date +%s)
if lake env leanchecker -v PearlDoCalculus > /tmp/pdc_kernel_check.log 2>&1; then
  status=OK
else
  status=FAILED
fi
cat /tmp/pdc_kernel_check.log
srcs=$( { echo PearlDoCalculus.lean; find PearlDoCalculus -name '*.lean'; } \
        | sed -e 's/\.lean$//' -e 's#/#.#g' | sort)
done=$(sed -n 's/^replaying //p' /tmp/pdc_kernel_check.log | sort)
extra=$(comm -13 <(echo "$srcs") <(echo "$done"))
[ -n "$extra" ] && echo "replayed without a source file (a stale .olean?): $extra"
echo "modules replayed: $(echo "$done" | grep -c .) of $(echo "$srcs" | wc -l) library files ($(( $(date +%s) - start )) s)"
[ "$status" = OK ] && [ "$srcs" = "$done" ] && echo "KERNEL CHECK OK" \
  || { echo "KERNEL CHECK FAILED"; exit 1; }
