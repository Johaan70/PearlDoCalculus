r"""Phase 4b, unit F1.2 (docs/design-phase4b.md, section "F1"): how fast this server is against
GitHub's runners, measured on B10's own four-vertex search with decider m.

Usage:
  python3 -I verification/phase4b_f1_calibrate.py verification b OUT [--until S]
      Runs part-B tasks 0 to 3 of shards 0 to 3 of B10 (seeds 'B10|k|j', 400 queries each, as
      phase4b_four.part_b runs them on GitHub), one process, memory cap 2 400 MiB, and appends
      one JSON line per task to OUT (resumable; stops starting tasks after S seconds, default
      540). Run #6 spent about 120 processor-hours on 9 814 400 such queries.
  python3 -I verification/phase4b_f1_calibrate.py verification a
      Part A on 40 four-vertex units drawn with the seed 'F1|calibration A'.
  python3 -I verification/phase4b_f1_calibrate.py verification forms
      The two forms of part A that cannot be residual, (1, 1) and (2, 1), and the others, on four
      random five-vertex graphs (seed 7), 30 queries of each form: a rough cost of those forms.
  python3 -I verification/phase4b_f1_calibrate.py verification summary OUT
      Sums up OUT of `b`.
"""
import json
import os
import random
import resource
import sys
import time

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_four as B  # noqa: E402


def part_b(out, opt):
    B.init_worker(2400, 'm')
    GS = B.graphs()
    stop = time.time() + float(opt.get('--until', 540))
    done = set()
    if os.path.exists(out):
        with open(out, encoding='utf-8') as fh:
            done = {json.loads(line)['task'] for line in fh}
    for k in range(4):
        for j in range(4):
            key = f'{k}|{j}'
            if key in done:
                continue
            if time.time() > stop:
                print('stopped for this call; run again to go on')
                return 0
            t0 = time.time()
            st, _ = B.part_b((key, 400, GS))
            dt = time.time() - t0
            q = sum(v for a, v in st.items() if a.startswith('B queries of'))
            mem = sum(v for a, v in st.items() if a.endswith('out of memory'))
            with open(out, 'a', encoding='utf-8') as fh:
                fh.write(json.dumps({'task': key, 'seconds': dt, 'queries': q, 'memory': mem,
                                     'maxrss': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 10})
                         + '\n')
            print(key, round(dt, 1), q, flush=True)
    print('done')
    return 0


def summary(out):
    rows = [json.loads(line) for line in open(out, encoding='utf-8')]
    s, q = sum(r['seconds'] for r in rows), sum(r['queries'] for r in rows)
    gh = 120 * 3600 / 9814400
    print(f'{len(rows)} tasks, {q} queries, {s:.1f} s here: {s / q * 1000:.1f} ms a query; '
          f'run #6 on GitHub: {gh * 1000:.1f} ms a query (120 processor-hours, 9 814 400 queries); '
          f'GitHub / here = {gh / (s / q):.3f}; tasks took {min(r["seconds"] for r in rows):.1f} to '
          f'{max(r["seconds"] for r in rows):.1f} s; out of memory: {sum(r["memory"] for r in rows)}; '
          f'peak {max(r["maxrss"] for r in rows)} MiB')
    return 0


def part_a():
    B.init_worker(2400, 'm')
    GS = B.graphs()
    units = []
    for pa, bi in GS:
        ev = B.events(B.P.ADMG(4, [list(p) for p in pa], bi))
        units += [((pa, bi), i) for i, e in enumerate(ev) if B.zero(e)]
    rng = random.Random('F1|calibration A')
    t0, q = time.time(), 0
    for u in rng.sample(units, 40):
        st, _ = B.part_a(u)
        q += st['A queries']
    dt = time.time() - t0
    print(f'40 units, {q} queries, {dt:.1f} s: {dt / 40:.2f} s a unit, {dt / q * 1000:.2f} ms a query')
    return 0


def forms():
    import phase4b_f1_count as FC
    resource.setrlimit(resource.RLIMIT_AS, (2400 << 20, 2400 << 20))
    n = 5
    B.n, B.DECIDER = n, 'm'
    rng = random.Random(7)
    dags = FC.dag_classes(n)
    keys = sorted(dags)
    from collections import Counter
    for _ in range(4):
        de = rng.choice(keys)
        be = rng.choice(FC.bidirected_reps(n, dags[de]))
        pa = tuple(tuple(a for a, b in de if b == v) for v in range(n))
        D = B.O.Decider(B.P.ADMG(n, [list(p) for p in pa], list(be)))
        ev = B.events(D.G)
        st, bad = Counter(), []
        for form in [(1, 1), (1, 2), (2, 1), (1, 3)]:
            t1, m = time.time(), 0
            while m < 30:
                g = sorted(rng.sample(ev, form[0]))
                d = sorted(rng.sample([e for e in ev if e not in g], form[1]))
                if not B.least(g, d):
                    continue
                B.query(D, g, d, 'P%d%d' % form, st, bad)
                m += 1
            print(len(de), len(be), len(ev), form, 'mean s/query %.4f' % ((time.time() - t1) / m),
                  flush=True)
        print('  residual and case D:', {k: v for k, v in st.items() if 'case D' in k or 'residual' in k},
              'suspects and errors:', [b[0] for b in bad])
    return 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    if args[0] == 'b':
        return part_b(args[1], opt)
    if args[0] == 'summary':
        return summary(args[1])
    if args[0] == 'a':
        return part_a()
    if args[0] == 'forms':
        return forms()
    raise SystemExit(__doc__)


if __name__ == '__main__':
    sys.exit(main())
