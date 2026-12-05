#!/usr/bin/env bash
# Phase V, unit V5: build the Rocq formalization and audit the assumptions of its main
# theorems. Runs where Rocq and MathComp are installed: inside the CI container (called by
# rocq/check.sh), or locally. Run it from a writable copy of rocq/.
# Prints ROCQ BUILD OK at the end, or fails.
set -uo pipefail
cd "$(dirname "$0")"

if command -v opam >/dev/null 2>&1; then eval "$(opam env 2>/dev/null)" || true; fi

echo "== versions"
if command -v rocq >/dev/null 2>&1; then rocq --version; else coqc --version; fi
pk=$(opam list --installed --short --columns=name,version 2>/dev/null | grep -E "mathcomp|stdlib|rocq-core" | tr -s ' ' | tr '\n' ';')
lib="$( (rocq c -where 2>/dev/null || coqc -where 2>/dev/null) | head -1)"
mc=$(ls "$lib/user-contrib/mathcomp" 2>/dev/null | tr '\n' ' ')
echo "$pk"
echo "mathcomp directories: $mc"
# A notice annotation, readable through the public API without a login.
echo "::notice title=Rocq toolchain::packages: $pk mathcomp: $mc"

echo "== build"
if command -v rocq >/dev/null 2>&1; then
  rocq makefile -f _CoqProject -o Makefile.rocq || exit 1
else
  coq_makefile -f _CoqProject -o Makefile.rocq || exit 1
fi
make -f Makefile.rocq -j2 || { echo "FAIL: build"; exit 1; }

echo "== assumptions"
expected=0
{
  while read -r mod thm; do
    case "$mod" in ''|'#'*) continue ;; esac
    echo "From PearlRocq Require $mod."
    echo "Print Assumptions $mod.$thm."
    expected=$((expected + 1))
  done < audit.txt
  echo "(* expected $expected *)"
} > Audit.v
expected=$(grep -c "^Print Assumptions" Audit.v)
if command -v rocq >/dev/null 2>&1; then
  rocq compile -Q theories PearlRocq Audit.v > audit.log 2>&1
else
  coqc -Q theories PearlRocq Audit.v > audit.log 2>&1
fi
code=$?
cat audit.log
[ "$code" -eq 0 ] || { echo "FAIL: audit file does not compile"; exit 1; }
closed=$(grep -c "Closed under the global context" audit.log)
if [ "$closed" -ne "$expected" ]; then
  echo "FAIL: $closed of $expected main theorems closed under the global context"
  exit 1
fi
echo "  $closed of $expected main theorems closed under the global context"

echo "== probe: Stdlib QArith (needed from R8 on; not a failure here)"
printf 'From Stdlib Require Import QArith.\nCheck (1 # 2)%%Q.\n' > Probe.v
if command -v rocq >/dev/null 2>&1; then rocq compile Probe.v; else coqc Probe.v; fi \
  && echo "  Stdlib QArith: available" || echo "  Stdlib QArith: NOT available"

echo "ROCQ BUILD OK"
