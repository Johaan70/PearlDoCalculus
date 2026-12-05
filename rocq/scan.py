#!/usr/bin/env python3
"""Forbidden constructs in the Rocq sources (phase V, unit V5; docs/design-rocq.md, section 1).

Usage: python3 -I rocq/scan.py ROCQ_DIR

Removes comments (nested) and strings, then reports, with file and line:
  * Admitted, admit, Axiom(s), Parameter(s), Conjecture, native_compute, Extraction /
    Extract, bypass_check, and Unset Guard / Positivity / Universe Checking;
  * Hypothesis, Variable(s) or Context outside a Section.
Exit 0 when nothing is found, 1 otherwise.
"""
import pathlib
import re
import sys

WORDS = re.compile(
    r"\b(Admitted|admit|Axioms?|Parameters?|Conjecture|native_compute|Extraction|Extract"
    r"|bypass_check)\b"
    r"|Unset\s+(Guard|Positivity|Universe)\s+Checking"
)
SECTIONAL = re.compile(r"^\s*(Hypothesis|Hypotheses|Variables?|Context)\b")
SECTION = re.compile(r"^\s*Section\s+(\w+)\s*\.")
MODULE = re.compile(r"^\s*Module\s+(?!Type\b)(?!Import\b)(?!Export\b)(\w+)\s*(:[^.]*)?\.")
END = re.compile(r"^\s*End\s+(\w+)\s*\.")


def strip(text):
    """Blank out comments and strings, keeping newlines so line numbers stay right."""
    out = []
    i, depth, n = 0, 0, len(text)
    in_string = False
    while i < n:
        c = text[i]
        if in_string:
            if c == '"':
                if i + 1 < n and text[i + 1] == '"':
                    out.append("  ")
                    i += 2
                    continue
                in_string = False
            out.append("\n" if c == "\n" else " ")
            i += 1
        elif text.startswith("(*", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and text.startswith("*)", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth > 0:
            out.append("\n" if c == "\n" else " ")
            i += 1
        elif c == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    if depth != 0:
        raise ValueError("unclosed comment")
    return "".join(out)


def scan(path, rel):
    bad = []
    try:
        lines = strip(path.read_text(encoding="utf-8")).split("\n")
    except ValueError as e:
        return [f"{rel}: {e}"]
    text = "\n".join(lines)
    stack = []
    # Rocq sentences end with a period followed by white space (or the end of the file).
    pos = 0
    for m in re.finditer(r"\.(?=\s|$)", text):
        sentence = text[pos:m.end()]
        no = text.count("\n", 0, pos + len(sentence) - len(sentence.lstrip())) + 1
        pos = m.end()
        w = WORDS.search(sentence)
        if w:
            bad.append(f"{rel}:{no}: forbidden '{w.group(0)}'")
        sec = SECTIONAL.match(sentence)
        if sec and "S" not in stack:
            bad.append(f"{rel}:{no}: '{sec.group(1)}' outside a Section")
        if SECTION.match(sentence):
            stack.append("S")
        elif MODULE.match(sentence) and ":=" not in sentence:
            stack.append("M")
        elif END.match(sentence):
            if stack:
                stack.pop()
    w = WORDS.search(text[pos:])
    if w:
        bad.append(f"{rel}: forbidden '{w.group(0)}' after the last sentence")
    return bad


def main():
    root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "rocq")
    files = sorted(root.rglob("*.v"))
    bad = []
    for f in files:
        bad += scan(f, f.as_posix())
    print(f"  scanned {len(files)} files")
    for b in bad:
        print("  " + b)
    print(f"  hits: {len(bad)}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
