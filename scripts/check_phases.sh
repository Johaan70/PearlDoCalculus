#!/usr/bin/env bash
# Gate for the statements of finished phases. Run after scripts/check.sh, which builds.
# Ends with "PHASES OK" or "PHASES FAILED".
#   scripts/check_phases.sh                    full check
#   scripts/check_phases.sh --baseline PHASE   (owner only) write the reference of PHASE
#
# verification/phases.txt lists one frozen phase per line: its name, the tag that froze it,
# the Lean file that prints its definitions, statements and axioms, and the reference
# output. For every phase the script runs the Lean file and compares the output with the
# reference, line for line. Once the tag exists, it also checks that the two files are
# unchanged since the tag, and that the manifest as it was at the tag is still the start
# of the current manifest (phases are only appended). This script, and every file the
# manifest names, are frozen: only the owner changes them.
set -u
cd "$(git rev-parse --show-toplevel)" || exit 1
MANIFEST=verification/phases.txt
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }

entries=$(grep -vE '^\s*(#|$)' "$MANIFEST")
[ -n "$entries" ] || { echo "FAIL: no phase in $MANIFEST"; echo "PHASES FAILED"; exit 1; }

echo "== build"
lake build > "$TMP/build.log" 2>&1
grep -q "Build completed successfully" "$TMP/build.log" \
  || { tail -20 "$TMP/build.log"; echo "FAIL: build did not complete"; echo "PHASES FAILED"; exit 1; }

if [ "${1:-}" = "--baseline" ]; then
  line=$(echo "$entries" | awk -v p="${2:-}" '$1 == p')
  [ -n "$line" ] || { echo "FAIL: phase '${2:-}' is not in $MANIFEST"; echo "PHASES FAILED"; exit 1; }
  read -r name tag lean ref <<< "$line"
  lake env lean "$lean" > "$ref" 2>&1 || { echo "FAIL: $lean did not run"; echo "PHASES FAILED"; exit 1; }
  echo "  $name: reference written ($(wc -l < "$ref") lines)"
  echo "PHASES OK"
  exit 0
fi

first_tag=""
while read -r name tag lean ref; do
  echo "== $name (frozen at $tag)"
  [ -z "$first_tag" ] && first_tag=$tag
  [ -f "$lean" ] && [ -f "$ref" ] || { bad "$name: $lean or $ref is missing"; continue; }
  if lake env lean "$lean" > "$TMP/$name.txt" 2>&1; then
    if diff -u "$ref" "$TMP/$name.txt" > "$TMP/$name.diff"; then
      echo "  statements: $(wc -l < "$ref") lines, unchanged"
    else
      head -40 "$TMP/$name.diff"; bad "$name: a statement, definition or axiom line changed"
    fi
  else
    tail -20 "$TMP/$name.txt"; bad "$name: $lean did not run"
  fi
  if git rev-parse -q --verify "refs/tags/$tag" > /dev/null; then
    git diff --quiet "$tag" -- "$lean" "$ref" || bad "$name: $lean or $ref differs from $tag"
    git show "$tag:$MANIFEST" > "$TMP/manifest_at_tag" 2>/dev/null \
      || { bad "$name: $MANIFEST does not exist at $tag"; continue; }
    n=$(wc -l < "$TMP/manifest_at_tag")
    head -n "$n" "$MANIFEST" | cmp -s - "$TMP/manifest_at_tag" \
      || bad "$name: the manifest at $tag is not the start of the current manifest"
    echo "  frozen files: checked against $tag"
  else
    echo "  frozen files: tag $tag not created yet (the commit that freezes $name)"
  fi
done <<< "$entries"

if [ -n "$first_tag" ] && git rev-parse -q --verify "refs/tags/$first_tag" > /dev/null; then
  git diff --quiet "$first_tag" -- scripts/check_phases.sh \
    || bad "scripts/check_phases.sh differs from $first_tag"
fi

if [ "$fail" -eq 0 ]; then echo "PHASES OK"; else echo "PHASES FAILED"; exit 1; fi
