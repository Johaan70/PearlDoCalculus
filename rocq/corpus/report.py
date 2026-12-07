#!/usr/bin/env python3
"""The report of the Rocq check of the corpus (phase V, unit V5, R7-R8;
docs/design-rocq.md, section 4, "How a disagreement is reported").

Usage: python3 -I rocq/corpus/report.py LOG DATA [SUMMARY]

LOG is the output of rocq/corpus_check.sh's container: the compilation of rocq/corpus/Run.v,
which prints, by `Eval vm_compute`, three values in this order:
  * `corpus_counts`, `(Nd, Ni, Nf)`;
  * `corpus_controls`, the negative controls `(kind, number)`;
  * `failures`, one entry `(kind, number, reason, expected, computed)` for every case that
    does not agree (kind 0 d-separation, 1 ID, 2 formula, 3 the header; reason 0 disagrees,
    1 malformed, 2 zero denominator);
and, from R8 on, a fourth, `formula_details`: for each failing formula case, the case
number, the model's index, the environment's values and the two values (the formula's and
P_x(y)); then the assumptions of `corpus_agrees`.

The corpus passes when the failures are exactly the controls, each with reason 0, Run.v
compiled (so `corpus_agrees` was proved by `vm_compute`), and `corpus_agrees` is closed
under the global context. Every other failure is listed in the summary, with the case's
text from DATA, and the first ones become annotations (readable through the public API
without a login). Every zero denominator is reported, control or not. Exit 0 when the
corpus passes, 1 otherwise. No case is ever silenced or skipped here.
"""
import re
import sys

KIND = {0: 'd-separation', 1: 'ID', 2: 'formula', 3: 'header'}
REASON = {0: 'disagrees', 1: 'malformed', 2: 'zero denominator'}
CHUNK = {0: 'dsep_chunk_', 1: 'id_chunk_', 2: 'formula_chunk_'}
MAX_ANN = 9


def esc(s):
    return s.replace('%', '%25').replace('\r', '').replace('\n', '%0A')


def blocks(text):
    """The values printed by `Eval`: from a line `= ...` to the line `: type`."""
    out, cur = [], None
    for line in text.split('\n'):
        if cur is None:
            m = re.match(r'^\s*= (.*)$', line)
            if m:
                cur = [m.group(1)]
        elif re.match(r'^\s*: ', line):
            out.append(' '.join(cur))
            cur = None
        else:
            cur.append(line.strip())
    return out


def top_items(s):
    """The top-level items of a printed list `[:: a; b; ...]`."""
    s = s.strip()
    if not s.startswith('[::'):
        return []
    body, items, depth, cur = s[3:].rstrip(), [], 0, ''
    if body.endswith(']'):
        body = body[:-1]
    for ch in body:
        if ch in '([':
            depth += 1
        elif ch in ')]':
            depth -= 1
        if ch == ';' and depth == 0:
            items.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        items.append(cur.strip())
    return items


def ints(s):
    return [int(x) for x in re.findall(r'\d+', s)]


def case_texts(path):
    """{(kind, number): the case's line in the data file}."""
    res, kind = {}, None
    with open(path, encoding='utf-8') as f:
        for line in f:
            for k, pre in CHUNK.items():
                if line.startswith('Definition ' + pre):
                    kind = k
            if line.startswith('Definition ') and not any(
                    line.startswith('Definition ' + p) for p in CHUNK.values()):
                kind = None
            if kind is None:
                continue
            s = re.sub(r'^\s*(\[::)?\s*', '', line.rstrip('\n'))
            m = re.match(r'^(\(\*.*?\*\)\s*)?\((\d+), ', s)
            if m:
                res[(kind, int(m.group(2)))] = s
    return res


def main():
    log = open(sys.argv[1], encoding='utf-8', errors='replace').read()
    data = sys.argv[2]
    summary = sys.argv[3] if len(sys.argv) > 3 else '/dev/null'
    texts = case_texts(data)
    bs = blocks(log)
    run_exit = re.search(r'^RUN EXIT (\d+)$', log, re.M)
    run_ok = run_exit is not None and run_exit.group(1) == '0'
    closed = 'Closed under the global context' in log
    times = dict(re.findall(r'^TIME (\w+) (\d+)$', log, re.M))
    problems = []

    counts, controls, failures = None, [], []
    if len(bs) >= 3:
        c = ints(bs[0])
        counts = tuple(c) if len(c) == 3 else None
        p = ints(bs[1])
        controls = [(p[i], p[i + 1]) for i in range(0, len(p) - 1, 2)]
        failures = [(int(k), int(i), int(r), e == 'true', v == 'true') for (k, i, r, e, v) in
                    re.findall(r'\((\d+), (\d+), (\d+), (true|false), (true|false)\)', bs[2])]
        if bs[2].strip() not in ('[::]', '[]') and not failures:
            problems.append(f'cannot read the failure list: {bs[2][:300]}')
    else:
        problems.append(f'Run.v printed {len(bs)} of the 3 values (counts, controls, failures)')
    if counts is None:
        problems.append('no case counts')
    total = sum(counts) if counts else 0

    details = {}
    if len(bs) >= 4:
        for it in top_items(bs[3]):
            m = re.match(r'^\(+\s*(\d+)', it)
            if m:
                details.setdefault(int(m.group(1)), []).append(' '.join(it.split()))

    cset = set(controls)
    expected_fail = [f for f in failures if (f[0], f[1]) in cset and f[2] == 0]
    unexpected = [f for f in failures if not ((f[0], f[1]) in cset and f[2] == 0)]
    seen = {(f[0], f[1]) for f in expected_fail}
    missing = [c for c in controls if c not in seen]
    zeros = [f for f in failures if f[2] == 2]
    if not run_ok:
        problems.append('Run.v did not compile: corpus_agrees was not proved '
                        f'(exit {run_exit.group(1) if run_exit else "none"})')
    elif not closed:
        problems.append('corpus_agrees is not closed under the global context')
    ok = not problems and not unexpected and not missing

    def line(f):
        k, i, r, e, v = f
        t = texts.get((k, i), '')
        return (f'{KIND.get(k, k)} case {i}: {REASON.get(r, r)}; Lean {str(e).lower()}, '
                f'Rocq {str(v).lower()}'
                + (f'; details: {" | ".join(details[i])[:400]}' if k == 2 and i in details else '')
                + (f'; case: {t[:600]}' if t else ''))

    timing = ', '.join(f'{k} {v} s' for k, v in times.items())
    with open(summary, 'a', encoding='utf-8') as s:
        s.write('## Rocq check of the corpus exported from Lean\n\n')
        if counts:
            s.write(f'Cases: {total} ({counts[0]} d-separation, {counts[1]} ID, '
                    f'{counts[2]} formula); negative controls: {controls}; Rocq time: '
                    f'{timing or "unknown"}.\n\n')
        if ok:
            s.write(f'**ROCQ-LEAN AGREEMENT OK**: Rocq agrees with Lean on all {total - len(controls)} '
                    f'cases that are not controls, and each of the {len(controls)} negative '
                    'controls disagrees, as it must. `corpus_agrees` is proved by `vm_compute` '
                    'and closed under the global context.\n')
        else:
            k = len(unexpected) + len(missing)
            s.write(f'**ROCQ-LEAN AGREEMENT FAILED: {k} of {total} cases**\n\n')
            for p in problems:
                s.write(f'* {p}\n')
            for f in unexpected:
                s.write(f'* {line(f)}\n')
            for c in missing:
                s.write(f'* negative control {KIND.get(c[0], c[0])} case {c[1]} did NOT '
                        f'disagree; case: {texts.get(c, "")[:600]}\n')
        if zeros:
            s.write(f'\nZero denominators: {len(zeros)} cases\n\n')
            for f in zeros:
                s.write(f'* {line(f)}\n')

    n_ann = 0
    for p in problems:
        if n_ann < MAX_ANN:
            print(f'::error title=Rocq corpus::{esc(p)}')
            n_ann += 1
    for f in unexpected:
        if n_ann < MAX_ANN:
            print(f'::error title=Rocq-Lean disagreement::{esc(line(f))[:900]}')
            n_ann += 1
    for c in missing:
        if n_ann < MAX_ANN:
            print(f'::error title=Negative control::{KIND.get(c[0], c[0])} case {c[1]} did not '
                  'disagree')
            n_ann += 1
    for f in zeros:
        print(f'zero denominator: {line(f)}')
    if ok:
        print(f'::notice title=Rocq corpus::ROCQ-LEAN AGREEMENT OK: {total} cases '
              f'({counts[0]} d-separation, {counts[1]} ID, {counts[2]} formula); the '
              f'{len(controls)} negative controls {controls} disagree and no other case; '
              f'zero denominators: {len(zeros)}; Rocq time: {timing}')
        print(f'ROCQ-LEAN AGREEMENT OK: {total} cases, controls {controls}')
        return 0
    k = len(unexpected) + len(missing)
    print(f'::error title=Rocq corpus::ROCQ-LEAN AGREEMENT FAILED: {k} of {total} cases '
          f'({len(unexpected)} unexpected failures, {len(missing)} controls that agreed, '
          f'{len(zeros)} zero denominators); {"; ".join(problems)}'[:900])
    print(f'ROCQ-LEAN AGREEMENT FAILED: {k} of {total} cases')
    for f in unexpected:
        print('  ' + line(f))
    return 1


if __name__ == '__main__':
    sys.exit(main())
