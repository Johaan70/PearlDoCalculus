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
      Writes OUT/queries.json and OUT/calls.R: the six named queries and C7's sample-2, and with
      --shards a sample of K (default 20) of the R suspects in the shard files of B10's runs
      under DIR (read recursively; rows "R", "R, B11", "R, B11 with gamma", as phase4b_b14.py
      recheck reads them), drawn with random.Random(S) (default 20261216) from the distinct
      queries sorted. Each sampled query is decided again by the port's idcStarA and idcStarM.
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

Check C8 (section "C8"), the two classes of B10's R suspects:
  python3 -I verification/phase4b_cfid.py verification classes OUT --shards DIR [--sample K]
          [--seed S]
      Writes OUT/queries.json and OUT/calls.R: every distinct "R, B11 with gamma" query in the
      shard files under DIR, each with a companion (id ending in "-rw"): the same query after M's
      rewrite in idcStarM's first round (gamma and delta rewritten by make-cg's merges, before
      the split); and a sample of K (default 100) distinct "R, B11" queries, drawn with
      random.Random(S) (default 20261217) from those sorted, C7's sample of 20 left out.
  python3 -I verification/phase4b_cfid.py verification evaluate-classes OUT [--summary F]
          [--models K]
      The expected pattern: cfid says NO on every query of the gamma class and YES on every
      query of the B11 class. Every formula of cfid (companions included) is checked against
      P(gamma | delta) of the original query in K (default 20) random binary models. For each
      gamma query cfid rejects, our value (idcStarM's line-5 pair, its product formula from P*,
      printed) is checked against P(gamma | delta) in the same way. Exit 1 on an exception to
      the pattern, a wrong value (cfid's or ours), a query idcStarM does not decide YES, a
      formula no model could check, or an error.

Known disagreements (C7, under verification): cfid says NO on B10's test-run suspects 1 and 2,
which Lean proves identifiable (Examples/MergeRewrite: identifiable_s1, identifiable_s2), and on
C7's sample-2, identifiable by hand (C8.1). All three are "B11 with gamma" queries.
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
O = B14.O
SEED = 20261216
SEED8 = 20261217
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
# C7's sample-2 (C8.1): chain, gamma V1_{v0=1} = 0, V3_{v0=1} = 1; delta V2_{v1=0} = 0,
# V2_{v1=1} = 1. Identifiable by hand: P(V1 = 0 | do(V0 = 1)) P(V3 = 1 | do(V2 = 0)).
EXTRA = [('c7-sample-2', [[], [0], [1], [2]], [], [(1, ((0, 1),), 0), (3, ((0, 1),), 1)],
          [(2, ((1, 0),), 0), (2, ((1, 1),), 1)],
          'identifiable by hand (C8.1): P(V1 = 0 | do(V0 = 1)) P(V3 = 1 | do(V2 = 0))')]
KNOWN_NO = {'b10-s1', 'b10-s2', 'c7-sample-2'}  # cfid 0.2.0 says NO; C7, under verification


def known(extra=False):
    by = {k[0]: k for k in B14.KNOWN}
    return [(qid, *by[name][1:], lean) for qid, name, lean in NAMED] + (EXTRA if extra else [])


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


def read_rows(d):
    """The R suspect rows of the shard files under d: {query key: the kind of its first row},
    and counts."""
    rows, files, per_dir, kinds = {}, 0, Counter(), {}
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
                kinds.setdefault(key, set()).add(b[0])
    info = {'shard files': files, 'R suspect rows': total, 'distinct queries': len(rows),
            'rows per run': dict(sorted(per_dir.items())),
            'distinct queries per kind': dict(sorted(Counter(rows.values()).items())),
            'queries listed under two kinds': sum(len(x) > 1 for x in kinds.values())}
    return rows, info


def sample_rows(d, k, seed):
    rows, info = read_rows(d)
    keys = sorted(rows)
    pick = random.Random(seed).sample(keys, min(k, len(keys)))
    return pick, rows, info


def prepare(out, opt):
    os.makedirs(out, exist_ok=True)
    qs = []
    for qid, pa, bi, g, d, lean in known(extra=True):
        qs.append({'id': qid, 'pa': pa, 'bi': [list(b) for b in bi], 'gamma': g, 'delta': d,
                   'claim': ('' if lean.startswith('identifiable by hand') else 'Lean: ') + lean,
                   'identifiable': True})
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
    return write_queries(out, info, qs)


def write_queries(out, info, qs):
    for q in qs:
        q['graph'] = graph_str(q['pa'], q['bi'])
        q['cfid_gamma'], q['cfid_delta'] = conj_str(q['gamma']), conj_str(q['delta'])
    with open(os.path.join(out, 'queries.json'), 'w', encoding='utf-8') as fh:
        json.dump({'info': info, 'queries': qs}, fh, indent=1)
    with open(os.path.join(out, 'calls.R'), 'w', encoding='utf-8') as fh:
        fh.write('# Written by verification/phase4b_cfid.py: one call of q() per query.\n')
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


# ------------------------------------------------------------------ C8: the two classes

GAMMA, B11 = 'R, B11 with gamma', 'R, B11'


def m_rewrite(D, g, d):
    """M's rewrite in idcStarM's first round, before the split (phase4b_b14.merge_step): delta by
    make-cg's merges given the rest of delta, then gamma given the rewritten delta and the rest
    of gamma; after lines 1 to 3 (norm, S2). None if the first round ends before M."""
    G = D.G
    d, g = B14.R.norm(G, d), B14.R.norm(G, g)
    if d is None or g is None or D.check(d) == 'zero':
        return None
    g = B14.s2_single(D, g, d)
    if not g or D.check(g + d) == 'zero':
        return None
    d1 = B14.rw_seq(D.CG, [], d)
    return B14.rw_seq(D.CG, d1, g), d1


def as_query(q):
    return ([(v, tuple(map(tuple, s)), x) for v, s, x in q['gamma']],
            [(v, tuple(map(tuple, s)), x) for v, s, x in q['delta']])


def classes(out, opt):
    os.makedirs(out, exist_ok=True)
    d = opt['--shards']
    k, seed = int(opt.get('--sample', 100)), int(opt.get('--seed', SEED8))
    rows, info = read_rows(d)
    c7 = set(sample_rows(d, 20, SEED)[0])
    gam = sorted(key for key, kind in rows.items() if kind == GAMMA)
    b11 = sorted(key for key, kind in rows.items() if kind == B11 and key not in c7)
    pick = random.Random(seed).sample(b11, min(k, len(b11)))
    info.update({'gamma class (every query)': len(gam), 'B11 class (C7 sample left out)': len(b11),
                 'B11 sample': len(pick), 'seed': seed})
    qs = []
    for tag, keys in (('gamma', gam), ('b11', pick)):
        for i, key in enumerate(keys):
            pa, bi, g, dd = (literal_eval(x) for x in key)
            D = B14.decider(pa, bi)
            a, m = B14.run(D, g, dd, False), B14.run(D, g, dd, True)
            q = {'id': f'{tag}-{i + 1}', 'class': rows[key], 'pa': pa, 'bi': bi, 'gamma': g,
                 'delta': dd, 'idcStarA': B14.cls(a), 'idcStarM': B14.cls(m),
                 'identifiable': m[0] == 'YES'}
            qs.append(q)
            if tag == 'gamma':
                rw = m_rewrite(D, g, dd)
                if rw is not None:
                    qs.append({'id': f'{tag}-{i + 1}-rw', 'class': 'rewritten', 'of': q['id'],
                               'pa': pa, 'bi': bi, 'gamma': rw[0], 'delta': rw[1],
                               'orig_gamma': g, 'orig_delta': dd})
    return write_queries(out, info, qs)


class Sym:
    """A polynomial in the terms P_x(Y = y) of P*, exact coefficients: our formula as text. Passed
    as the model to phase4_checks.ctfid, it gives the product formula of ID* instead of a value."""

    def __init__(self, t=None):
        self.t = t or {}

    def pstar(self, x, y):
        sub = ', '.join(f'v{w}={l}' for w, l in sorted(x.items()))
        ev_ = ', '.join(f'V{w}={l}' for w, l in sorted(y.items()))
        return Sym({((f'P_{{{sub}}}' if sub else 'P') + f'({ev_})',): F(1)})

    def __mul__(self, o):
        if not isinstance(o, Sym):
            return Sym({a: c * o for a, c in self.t.items() if c * o})
        r = Counter()
        for a, c in self.t.items():
            for b, e in o.t.items():
                r[tuple(sorted(a + b))] += c * e
        return Sym({a: c for a, c in r.items() if c})

    __rmul__ = __mul__

    def __add__(self, o):
        r = Counter(self.t)
        for a, c in (o.t if isinstance(o, Sym) else {(): F(o)}).items():
            r[a] += c
        return Sym({a: c for a, c in r.items() if c})

    __radd__ = __add__

    def text(self):
        if not self.t:
            return '0'
        parts = []
        for a, c in sorted(self.t.items()):
            f = ' '.join(a) or '1'
            parts.append(f if c == 1 and a else f'{c} {f}' if a else str(c))
        return ' + '.join(parts)


def sym_text(x):
    return x.text() if isinstance(x, Sym) else str(x)


def our_formula(D, ans):
    """The value of idcStarM's YES as a formula in P*: ID* (phase4_checks.ctfid) on the line-5
    pair, numerator over denominator."""
    if ans[1] in ('zero', 'one'):
        return '0' if ans[1] == 'zero' else '1'
    if ans[1] != 'line5':
        return ans[1]
    g, d = ans[2]
    num, den = P.ctfid(D.G, g + d, Sym()), P.ctfid(D.G, d, Sym())
    return sym_text(num) if sym_text(den) == '1' else f'[{sym_text(num)}] / [{sym_text(den)}]'


def models(G, d, K, rng):
    """K random binary models where delta is possible (at most 4K tries)."""
    Ms = []
    for _ in range(4 * K):
        M = P.SCM(G, rng)
        if M.prob(d) != 0:
            Ms.append(M)
            if len(Ms) == K:
                break
    return Ms


def cfid_value(a, g, d, Ms):
    """cfid's formula against P(gamma | delta) in the models: (agree, compared, undefined, error)."""
    free = {f'V{e[0]}' for e in g + d} | {f'V{w}' for e in g + d for w, _ in e[1]}
    agree = n = undef = 0
    for M in Ms:
        try:
            v = ev(a['formula'], M, {}, free)
        except Undefined:
            undef += 1
            continue
        except ValueError as e:
            return agree, n, undef, str(e)
        n += 1
        agree += v == M.prob(g + d) / M.prob(d)
    return agree, n, undef, None


def evaluate_classes(out, opt):
    with open(os.path.join(out, 'queries.json'), encoding='utf-8') as fh:
        data = json.load(fh)
    with open(os.path.join(out, 'cfid.jsonl'), encoding='utf-8') as fh:
        lines = [json.loads(x) for x in fh if x.strip()]
    head, ans = lines[0], {x['id']: x for x in lines[1:]}
    K = int(opt.get('--models', 20))
    rng = random.Random(SEED8 + 8)
    rep, st, bad = [], Counter(), []
    rep.append(f'cfid {head["cfid"]}, {head["R"]}; data = "interventions" (from P*)')
    rep.append('queries: ' + json.dumps(data['info']))
    rw_of = {q['of']: q for q in data['queries'] if q.get('class') == 'rewritten'}
    for q in data['queries']:
        if q['class'] == 'rewritten':
            continue
        cl = 'gamma' if q['class'] == GAMMA else 'B11'
        g, d = as_query(q)
        G = P.ADMG(len(q['pa']), [list(p) for p in q['pa']], [tuple(b) for b in q['bi']])
        D = B14.decider(q['pa'], q['bi'])
        Ms = models(G, d, K, rng)
        a = ans.get(q['id'])
        rep.append(f'== {q["id"]} ({q["class"]}): graph "{q["graph"]}"; gamma {q["cfid_gamma"]}; '
                   f'delta {q["cfid_delta"]}')
        rep.append(f'   ours: idcStarA {q["idcStarA"]}, idcStarM {q["idcStarM"]}')
        st[f'{cl}: queries'] += 1
        if not q['identifiable']:
            bad.append(f'{q["id"]}: idcStarM does not say YES')
            st[f'{cl}: idcStarM not YES'] += 1
        if a is None or 'error' in a:
            rep.append('   cfid: ERROR ' + (a['error'] if a else 'no answer'))
            bad.append(f'{q["id"]}: cfid error')
            st[f'{cl}: cfid error'] += 1
            continue
        if a['identifiable']:
            agree, n, undef, err = cfid_value(a, g, d, Ms)
            rep.append('   cfid: YES; ' + a['printed'].split('Formula: ')[-1].strip())
            rep.append(f'   cfid value: equal to P(gamma | delta) in {agree} of {n} models'
                       + (f'; undefined in {undef} more' if undef else ''))
            ok = err is None and n > 0 and agree == n
            st[f'{cl}: cfid YES' + ('' if ok else ', value NOT checked right')] += 1
            if not ok:
                bad.append(f'{q["id"]}: cfid formula ' + (err or 'wrong or unchecked'))
            if cl == 'gamma':
                bad.append(f'{q["id"]}: EXCEPTION, cfid YES on a gamma-class query')
        else:
            rep.append('   cfid: NO' + (' (undefined)' if a['undefined'] else ''))
            st[f'{cl}: cfid NO'] += 1
            if cl == 'B11':
                bad.append(f'{q["id"]}: EXCEPTION, cfid NO on a B11-class query')
            else:
                m = B14.run(D, g, d, True)
                agree = n = 0
                for M in Ms:
                    r = O.check_yes(D, g, d, m[1], m[2], M)
                    if r is not None:
                        n += 1
                        agree += bool(r)
                rep.append(f'   our value: {our_formula(D, m) if m[0] == "YES" else m}')
                rep.append(f'   our value: equal to P(gamma | delta) in {agree} of {n} models')
                ok = m[0] == 'YES' and n > 0 and agree == n
                st['gamma, cfid NO: our value ' + ('right' if ok else 'NOT right')] += 1
                if not ok:
                    bad.append(f'{q["id"]}: our value wrong or unchecked')
        r = rw_of.get(q['id'])
        if r is None:
            if cl == 'gamma':
                st['gamma: no rewrite (first round ends before M)'] += 1
            continue
        b = ans.get(r['id'])
        changed = (r['gamma'], r['delta']) != (q['gamma'], q['delta'])
        rep.append(f'   rewritten by M{"" if changed else " (unchanged)"}: gamma {r["cfid_gamma"]}; '
                   f'delta {r["cfid_delta"]}')
        tag = 'gamma, rewritten' + ('' if changed else ' (unchanged)')
        if b is None or 'error' in b:
            rep.append('   cfid on it: ERROR ' + (b['error'] if b else 'no answer'))
            bad.append(f'{r["id"]}: cfid error')
            st[f'{tag}: cfid error'] += 1
        elif b['identifiable']:
            agree, n, undef, err = cfid_value(b, g, d, Ms)
            rep.append('   cfid on it: YES; ' + b['printed'].split('Formula: ')[-1].strip())
            rep.append(f'   its value: equal to P(gamma | delta) of the original in {agree} of {n} '
                       f'models' + (f'; undefined in {undef} more' if undef else ''))
            ok = err is None and n > 0 and agree == n
            st[f'{tag}: cfid YES' + ('' if ok else ', value NOT checked right')] += 1
            if not ok:
                bad.append(f'{r["id"]}: cfid formula ' + (err or 'wrong or unchecked'))
        else:
            rep.append('   cfid on it: NO')
            st[f'{tag}: cfid NO'] += 1
    stats = [f'{k}: {v}' for k, v in sorted(st.items())]
    pattern = (st['gamma: cfid NO'] == st['gamma: queries'] and
               st['B11: cfid YES'] == st['B11: queries'])
    last = (f'C8: gamma class: cfid NO on {st["gamma: cfid NO"]} of {st["gamma: queries"]}; '
            f'B11 class: cfid YES on {st["B11: cfid YES"]} of {st["B11: queries"]}; '
            + ('the expected pattern holds' if pattern else 'NOT the expected pattern')
            + ('; NOTHING ELSE TO LOOK AT' if not bad else f'; {len(bad)} TO LOOK AT'))
    text = '\n'.join(stats + ([''] + bad if bad else []) + [''] + rep)
    print(text)
    print(last)
    if '--summary' in opt:
        with open(opt['--summary'], 'a', encoding='utf-8') as fh:
            fh.write(f'**{last}**\n\n```\n' + '\n'.join(stats + ([''] + bad[:200] if bad else []))
                     + '\n```\n')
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
    if args[:1] == ['classes']:
        return classes(args[1], opt)
    if args[:1] == ['evaluate-classes']:
        return evaluate_classes(args[1], opt)
    print(__doc__)
    return 2


if __name__ == '__main__':
    sys.exit(main())
