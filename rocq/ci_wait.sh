#!/usr/bin/env bash
# Phase V, unit V5: wait for the "rocq" check run of commit $1 on GitHub, then print its
# result and annotations (the Rocq errors). Unauthenticated public API, 60 requests an hour.
# Usage: bash rocq/ci_wait.sh SHA   (in the foreground; it polls every 45 s, up to 9 minutes
# per call; call it again if the run is still in progress).
sha="$1"; api=https://api.github.com/repos/Johaan70/PearlDoCalculus
for i in $(seq 1 12); do
  j=$(curl -s "$api/commits/$sha/check-runs?check_name=rocq" || true)
  st=$(printf '%s' "$j" | python3 -c 'import json,sys
try:
  d=json.load(sys.stdin); r=d["check_runs"]
  print((r[0]["status"]+" "+str(r[0]["conclusion"])+" "+str(r[0]["id"])) if r else "none")
except Exception as e: print("err", e)')
  case "$st" in completed*) break ;; esac
  sleep 45
done
echo "RESULT: $st"
id=$(echo "$st" | awk '{print $3}')
[ -n "$id" ] && curl -s "$api/check-runs/$id/annotations" | python3 -c 'import json,sys
for a in json.load(sys.stdin): print("ANN", a["annotation_level"], a["path"], a["start_line"], a["message"][:900])'
