r"""Check C7 (docs/design-phase4b.md, section "C7"): the IDC* findings against an independent
implementation, the R package cfid (Tikka; CRAN), and our port's readings of Fig. 12 revisited.

Usage:
  python3 -I verification/phase4b_cfid.py verification readings      (about a minute)
      Our port of the printed IDC* (SP08 Fig. 12, phase4b_rcounter.py and phase4b_b15.py) under
      the sixteen readings (const, cond, subst, keep) and every order, on the six named queries:
      the runs that say YES with the right value, FAIL, or return a WRONG value (20 random exact
      models, line 5 read two ways). The recorded output is phase4b_cfid_readings_output.txt.
  python3 -I verification/phase4b_cfid.py verification prepare OUT [--shards DIR] [--sample K]
          [--seed S]
      Writes OUT/queries.json and OUT/calls.R: the six named queries, and with --shards a sample
      of K (default 20) of the R suspects in the shard files of B10's runs under DIR (read
      recursively; rows "R", "R, B11", "R, B11 with gamma", as phase4b_b14.py recheck reads
      them), drawn with random.Random(S) (default 20261216) from the distinct queries sorted.
      Each sampled query is decided again by the port's idcStarA and idcStarM.
  Rscript verification/phase4b_cfid.R OUT/calls.R OUT/cfid.jsonl
      Runs cfid's identifiable() on every query (data = "interventions": from P*).
  python3 -I verification/phase4b_cfid.py verification evaluate OUT [--summary F] [--models K]
      Reads cfid's answers. A formula is evaluated exactly (fractions) in K (default 20) random
      binary models and compared with P(gamma | delta) computed directly in the model. Exit 1 on
      a NEW disagreement (cfid NO where identifiability is proved in Lean or by idcStarM's YES,
      on a query other than the two known ones below), a wrong value, a formula that no model
      could check, or an error.

The translation into cfid: vertex i is the variable Vi; an edge p -> v is "Vp -> Vv", a
bidirected edge "Va <-> Vb", and a vertex without edges is named alone. An event (v, sub, x),
V{v} under do(sub) equal to the label x, is cf("Vv", x, c(Vw = l, ...)). cfid's values are
levels: two variables with the same name and level have the same value, as our labels do; in
the binary models the label is the value.

Known disagreements (C7, under verification): cfid says NO on B10's test-run suspects 1 and 2,
which Lean proves identifiable (Examples/MergeRewrite: identifiable_s1, identifiable_s2).
"""
import itertools
import json
import os
import random
import sys
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F

HERE = os.path.abspath(sys.argv[1])
sys.path.insert(0, HERE)
_argv = sys.argv
sys.argv = [_argv[0], HERE, 'query']  # phase4b_four (through phase4b_b15) reads argv
import phase4b_b14 as B14  # noqa: E402
import phase4b_b15 as B15  # noqa: E402
sys.argv = _argv

P, RC11 = B15.P, B15.RC11
SEED = 20261216
R_KINDS = ('R', 'R, B11', 'R, B11 with gamma')

# The six named queries: (id, name in phase4b_b14.KNOWN, what Lean proves).
NAMED = [
    ('b11-chain', "B11's query, chain", 'identifiable (RCounter.identifiable_chain)'),
    ('b11-chain03', "B11's query, chain03", 'identifiable (RCounter.identifiable_chain03)'),
    ('b10-s1', 'B10 test run, suspect 1', 'identifiable (MergeRewrite.identifiable_s1)'),
    ('b10-s2', 'B10 test run, suspect 2', 'identifiable (MergeRewrite.identifiable_s2)'),
    ('b15-01', 'B15, (a, b) = (0, 1)', 'identifiable (DeltaSplit.identifiable_01)'),
    ('b15-10', 'B15, (a, b) = (1, 0)', 'identifiable (DeltaSplit.identifiable_10)'),
]
KNOWN_NO = {'b10-s1', 'b10-s2'}  # cfid 0.2.0 says NO; C7, a finding under verification


def known():
    by = {k[0]: k for k in B14.KNOWN}
    return [(qid, *by[name][1:], lean) for qid, name, lean in NAMED]


# ------------------------------------------------------------------ the translation


def graph_str(pa, bi):
    parts = [f'V{p} -> V{v}' for v in range(len(pa)) for p in pa[v]]
    parts += [f'V{a} <-> V{b}' for a, b in bi]
    touched = {v for v in range(len(pa)) if pa[v]} | {p for ps in pa for p in ps}
    touched |= {x for e in bi for x in e}
    parts += [f'V{v}' for v in range(len(pa)) if v not in touched]
    return '; '.join(parts)


def cf_str(e):
    v, s, x = e
    if not s:
        return f'cf("V{v}", {x}L)'
    return f'cf("V{v}", {x}L, c(' + ', '.join(f'V{w} = {l}L' for w, l in s) + '))'


def conj_str(q):
    return 'conj(' + ', '.join(cf_str(e) for e in q) + ')'


def r_string(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


# ------------------------------------------------------------------ our port's readings


def readings(models=20):
    """Every run of the printed line 4 under the sixteen readings, on the six named queries."""
    for qid, pa, bi, g, d, lean in known():
        G = P.ADMG(len(pa), [list(p) for p in pa], [tuple(b) for b in bi])
        rng, Ms = random.Random(15), []
        while len(Ms) < models:
            M = P.SCM(G, rng)
            if M.prob(d) != 0:
                Ms.append(M)
        tally = Counter()
        print(f'== {qid}: P({", ".join(map(RC11.name, g))} | {", ".join(map(RC11.name, d))}); '
              f'Lean: {lean}')
        for const, cond, subst, fixed in itertools.product((False, True), repeat=4):
            P.cg_dag = B15.const_dag if const else B15.CG_DAG
            try:
                for path, g2, d2 in RC11.runs(G, g, d, cond, subst, fixed):
                    res = Counter()
                    for kind in ('sum', 'lean'):
                        for M in Ms:
                            v = B15.R.run(RC11.line5, G, g2, d2, M, kind)
                            res['FAIL' if v == 'FAIL' else
                                'right' if v == M.prob(g + d) / M.prob(d) else 'WRONG'] += 1
                    verdict = ('WRONG' if res['WRONG'] else 'YES' if res['right'] == 2 * models
                               else 'FAIL' if res['FAIL'] == 2 * models else 'MIXED')
                    tally[verdict] += 1
                    print(f'    const={const:d} cond={cond:d} subst={subst:d} '
                          f'keep={"fixed" if fixed else "random"}: moves',
                          ', '.join(path) or 'none', '|', verdict, dict(sorted(res.items())))
            finally:
                P.cg_dag = B15.CG_DAG
        print(f'  runs: {dict(sorted(tally.items()))}')


# ------------------------------------------------------------------ prepare


def sample_rows(d, k, seed):
    rows, files, per_dir = {}, 0, Counter()
    total = 0
    for root, _, fs in os.walk(d):
        for f in sorted(fs):
            if not f.endswith('.json'):
                continue
            with open(os.path.join(root, f), encoding='utf-8') as fh:
                x = json.load(fh)
            files += 1
            for b in x['list']:
                if b[0] not in R_KINDS:
                    continue
                total += 1
                per_dir[os.path.relpath(root, d).split(os.sep)[0]] += 1
                g, dd = literal_eval(b[4]), literal_eval(b[5])
                key = (repr([list(p) for p in b[2]]), repr([list(e) for e in b[3]]), repr(g), repr(dd))
                rows.setdefault(key, b[0])
    keys = sorted(rows)
    pick = random.Random(seed).sample(keys, min(k, len(keys)))
    return pick, rows, {'shard files': files, 'R suspect rows': total, 'distinct queries': len(keys),
                        'rows per run': dict(sorted(per_dir.items()))}


def prepare(out, opt):
    os.makedirs(out, exist_ok=True)
    qs = []
    for qid, pa, bi, g, d, lean in known():
        qs.append({'id': qid, 'pa': pa, 'bi': [list(b) for b in bi], 'gamma': g, 'delta': d,
                   'claim': 'Lean: ' + lean, 'identifiable': True})
    info = {}
    if '--shards' in opt:
        k, seed = int(opt.get('--sample', 20)), int(opt.get('--seed', SEED))
        pick, rows, info = sample_rows(opt['--shards'], k, seed)
        info['sample'], info['seed'] = len(pick), seed
        for i, key in enumerate(pick):
            pa, bi, g, d = (literal_eval(x) for x in key)
            D = B14.decider(pa, bi)
            a, m = B14.run(D, g, d, False), B14.run(D, g, d, True)
            yes = m[0] == 'YES'
            qs.append({'id': f'sample-{i + 1}', 'pa': pa, 'bi': bi, 'gamma': g, 'delta': d,
                       'kind': rows[key], 'idcStarA': B14.cls(a), 'idcStarM': B14.cls(m),
                       'claim': ('idcStarM (port) YES: identifiable by idcStarM_sound' if yes
                                 else 'idcStarM (port) NOT YES: no claim'),
                       'identifiable': yes})
    for q in qs:
        q['graph'] = graph_str(q['pa'], q['bi'])
        q['cfid_gamma'], q['cfid_delta'] = conj_str(q['gamma']), conj_str(q['delta'])
    with open(os.path.join(out, 'queries.json'), 'w', encoding='utf-8') as fh:
        json.dump({'info': info, 'queries': qs}, fh, indent=1)
    with open(os.path.join(out, 'calls.R'), 'w', encoding='utf-8') as fh:
        fh.write('# Written by verification/phase4b_cfid.py prepare: one call of q() per query.\n')
        for q in qs:
            fh.write(f'q({r_string(q["id"])}, {r_string(q["graph"])}, {q["cfid_gamma"]}, '
                     f'{q["cfid_delta"]})\n')
    print(json.dumps(info, indent=1))
    print(f'{len(qs)} queries written to {out}')
    return 0


# ------------------------------------------------------------------ evaluate


class Undefined(Exception):
    """A division by zero inside the formula, in this model."""


def vid(c):
    return int(c['var'][1:])


def ev(node, M, env, free):
    """cfid's formula in the model M, exactly. A variable is bound by the innermost sum over it
    with the same (name, level); otherwise it is a label of the query (free)."""
    if node['type'] == 'p':
        if node['val'] is not None:
            return F(node['val'])

        def val(c):
            key = (c['var'], c['obs'])
            if key in env:
                return env[key]
            if c['var'] not in free or c['obs'] not in (0, 1):
                raise ValueError(f'unbound variable {key} in the formula')
            return c['obs']
        sub = tuple(sorted((vid(c), val(c)) for c in node['do']))
        var = [(vid(c), sub, val(c)) for c in node['var']]
        cond = [(vid(c), sub, val(c)) for c in node['cond']]
        den = M.prob(cond) if cond else F(1)
        if den == 0:
            raise Undefined
        return M.prob(var + cond) / den
    sums = [(c['var'], c['obs']) for c in node['sumset']]
    tot = F(0)
    for vals in itertools.product((0, 1), repeat=len(sums)):
        e2 = dict(env)
        e2.update(zip(sums, vals))
        if node['terms'] is not None:
            p = F(1)
            for t in node['terms']:
                p *= ev(t, M, e2, free)
        else:
            den = ev(node['den'], M, e2, free)
            if den == 0:
                raise Undefined
            p = ev(node['num'], M, e2, free) / den
        tot += p
    return tot


def evaluate(out, opt):
    with open(os.path.join(out, 'queries.json'), encoding='utf-8') as fh:
        data = json.load(fh)
    with open(os.path.join(out, 'cfid.jsonl'), encoding='utf-8') as fh:
        lines = [json.loads(x) for x in fh if x.strip()]
    head, ans = lines[0], {x['id']: x for x in lines[1:]}
    K = int(opt.get('--models', 20))

    def key(q):
        return json.dumps([q['pa'], q['bi'], q['gamma'], q['delta']])
    known_no = {key(q) for q in data['queries'] if q['id'] in KNOWN_NO}
    rng = random.Random(SEED + 7)
    rep, st, bad = [], Counter(), 0
    rep.append(f'cfid {head["cfid"]}, {head["R"]}; data = "interventions" (from P*)')
    if data['info']:
        rep.append('sample: ' + json.dumps(data['info']))
    for q in data['queries']:
        g = [(v, tuple(map(tuple, s)), x) for v, s, x in q['gamma']]
        d = [(v, tuple(map(tuple, s)), x) for v, s, x in q['delta']]
        a = ans.get(q['id'])
        rep.append(f'== {q["id"]}: graph "{q["graph"]}"; gamma {q["cfid_gamma"]}; '
                   f'delta {q["cfid_delta"]}')
        rep.append(f'   ours: {q["claim"]}' + (f'; row "{q["kind"]}", idcStarA {q["idcStarA"]}, '
                                                 f'idcStarM {q["idcStarM"]}' if 'kind' in q else ''))
        if a is None or 'error' in a:
            verdict = 'ERROR ' + (a['error'] if a else 'no answer')
        elif not a['identifiable']:
            rep.append('   cfid: not identifiable' + (' (undefined)' if a['undefined'] else ''))
            verdict = ('cfid NO, no claim of ours' if not q['identifiable'] else
                       'DISAGREE, known (C7)' if key(q) in known_no else 'DISAGREE, NEW')
        else:
            rep.append('   cfid: identifiable; ' + a['printed'].split('Formula: ')[-1].strip())
            free = {f'V{e[0]}' for e in g + d} | {f'V{w}' for e in g + d for w, _ in e[1]}
            G = P.ADMG(len(q['pa']), [list(p) for p in q['pa']], [tuple(b) for b in q['bi']])
            agree = n = undef = 0
            err = None
            for _ in range(K):
                M = P.SCM(G, rng)
                pd = M.prob(d)
                if pd == 0:
                    continue
                try:
                    v = ev(a['formula'], M, {}, free)
                except Undefined:
                    undef += 1
                    continue
                except ValueError as e:
                    err = str(e)
                    break
                n += 1
                agree += v == M.prob(g + d) / pd
            rep.append(f'   value: equal to P(gamma | delta) in {agree} of {n} random models '
                       f'where delta is possible' + (f'; formula undefined in {undef} more' if undef
                                                     else ''))
            verdict = ('ERROR ' + err if err else 'WRONG VALUE' if agree != n else
                       'too few models' if n == 0 else
                       'agree' if q['identifiable'] else 'cfid YES, no claim of ours')
        st[verdict.split(' (')[0] if verdict.startswith('DISAGREE') else verdict] += 1
        if verdict.startswith(('ERROR', 'WRONG', 'DISAGREE, NEW', 'too few')):
            bad += 1
        rep.append(f'   verdict: {verdict}')
    last = (f'C7: {len(data["queries"])} queries; ' + ', '.join(f'{k}: {v}' for k, v in sorted(st.items()))
            + ('; NOTHING NEW' if not bad else f'; {bad} TO LOOK AT (new disagreement, wrong value or error)'))
    text = '\n'.join(rep)
    print(text)
    print(last)
    if '--summary' in opt:
        with open(opt['--summary'], 'a', encoding='utf-8') as fh:
            fh.write(f'**{last}**\n\n```\n{text}\n```\n')
    return 1 if bad else 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] if i + 1 < len(args) else '' for i, a in enumerate(args)
           if a.startswith('--')}
    if args[:1] == ['readings']:
        readings()
        return 0
    if args[:1] == ['prepare']:
        return prepare(args[1], opt)
    if args[:1] == ['evaluate']:
        return evaluate(args[1], opt)
    print(__doc__)
    return 2


if __name__ == '__main__':
    sys.exit(main())
