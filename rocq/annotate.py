#!/usr/bin/env python3
"""Turn Rocq errors in a build log into GitHub annotations (phase V, unit V5).

Usage: python3 -I rocq/annotate.py LOG [SUMMARY]

Rocq reports an error as
    File "./theories/X.v", line 12, characters 4-9:
    Error: ...message, possibly over several lines...
Each becomes a line `::error file=rocq/theories/X.v,line=12::message`, which the runner
shows as an annotation; the public API serves annotations without a login, so the writer
can read them back. With SUMMARY, the errors are also appended there.
"""
import re
import sys

HEAD = re.compile(r'^File "(?:\./)?([^"]+)", line (\d+), characters (\d+)-(\d+):')


def parse(lines):
    errs = []
    i = 0
    while i < len(lines):
        m = HEAD.match(lines[i])
        if m and i + 1 < len(lines) and lines[i + 1].startswith("Error"):
            msg = [lines[i + 1]]
            j = i + 2
            while j < len(lines) and lines[j].strip() and not HEAD.match(lines[j]) \
                    and not lines[j].startswith(("make", "==", "FAIL")):
                msg.append(lines[j])
                j += 1
            errs.append((m.group(1), int(m.group(2)), " ".join(s.strip() for s in msg)))
            i = j
        else:
            i += 1
    return errs


def main():
    lines = open(sys.argv[1], encoding="utf-8", errors="replace").read().split("\n")
    errs = parse(lines)
    for f, line, msg in errs:
        path = f if f.startswith("rocq/") else "rocq/" + f
        text = msg.replace("%", "%25").replace("\r", "").replace("\n", "%0A")[:900]
        print(f"::error file={path},line={line}::{text}")
    if len(sys.argv) > 2 and errs:
        with open(sys.argv[2], "a", encoding="utf-8") as s:
            s.write("\n### Rocq errors\n\n")
            for f, line, msg in errs:
                s.write(f"* `{f}:{line}`: {msg}\n")
    print(f"  {len(errs)} Rocq errors")


if __name__ == "__main__":
    main()
