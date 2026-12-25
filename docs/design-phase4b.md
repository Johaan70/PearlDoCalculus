# Design note: phase 4b, conditional counterfactual identifiability

*5 December 2026, after v4.365 (the review material for G1, G2, G4, G6 and G7, and its
numbers). Phase 4b of `docs/roadmap.md`. The owner asked for:*

1. *an exact decision procedure for conditional counterfactual identifiability, with the
   reading of "identifiable" fixed (the value `P(γ | δ)`, or the whole conditional
   distribution) and justified against the sources;*
2. *a test for line 4 of IDC\* that is sound and as complete as possible, checked against
   that procedure;*
3. *the amended IDC\* under a new name;*
4. *M12, conditional completeness, only if the checks support it;*

*with units, sizes and risks, largest first, and the freeze plan. The starting point is the
review's conclusions:*
* *G1 is published (T22);*
* *G2 may be a convention;*
* *G6 is mostly a reading of line 5;*
* *the G4 repair may be too strong for completeness (the latent-free chain, query
  (198, 2)).*

*No Lean has been written for this note.*

Sizes: S is up to about 150 lines of Lean, M is 150 to 400, and L is more than 400.

**The answer in brief.**
* **The reading is the value** `P(γ | δ)` at the given values, as frozen in
  `Ctf.CtfIdentifiableCond`, for every set of values (section 2). The conditional
  distribution is a finite conjunction of such values, so a decision procedure for the
  value also decides the distribution; the converse fails (E1).
* **The decision procedure** (section 3) takes steps that keep `P(γ | δ)` in every model,
  so they keep identifiability in both directions:
  * minimization and the zero test;
  * dropping events of γ that the rest of the query implies (D9's amendment, made an
    equation);
  * line 4 as frozen.

  Then line 5, read as in Lean, is **exact** whenever `δ′` or `γ′ ∧ δ′` is identifiable
  (lemmas L1 and L2). Only the **residual** case, where neither is identifiable, rests on
  a conjecture (R).
* **New numbers (check D11).** On D9's 83 open queries:
  * 55 have an identifiable `δ′`, so the frozen `ctfCheck_iff` and L1 decide them: not
    identifiable for some sets of values;
  * 2 fall to L2;
  * 26 are residual, and one of those, (15, 3), is identifiable with binary values but not
    with three values.
* **Line 4** (section 4): the frozen twin-graph test, with the amendment before each test.
  The merged reading is rejected. Line 4 matters for completeness only through the
  residual.
* **The units** (section 7): first an exact oracle in Python (D12), then Lean for the noise
  lemma, L1, L2 and the amended IDC\*. Together they give completeness everywhere except
  on the residual. M12 (completeness on the residual) comes only after D12 is clean and R
  has a proof on paper.

## 0. Sources, marking and checks

**Sources.** I read each passage quoted here in the copies below, downloaded on
4 December 2026. The text was extracted from the PDFs; ligatures are restored and formulas
are written in plain text, as in `docs/review-phase4.md`. Page numbers are those printed
on the page.

| key | source | copy read | SHA-256 prefix |
|---|---|---|---|
| **SP08** | I. Shpitser and J. Pearl, "Complete identification methods for the causal hierarchy", *JMLR* 9 (2008) 1941–1979 | PDF from jmlr.org | `07579e765c025044` |
| **CLB21** | J. Correa, S. Lee and E. Bareinboim, "Nested counterfactual identification from arbitrary surrogate experiments", *NeurIPS 2021* | technical report R-79 (revised March 2025), PDF from causalai.net; arXiv 2107.03190v2 | R-79 `bb83cda13f060923`, arXiv `e01ad764237e9cbd` |
| **T22** | S. Tikka, "Identifying counterfactual queries with the R package cfid", arXiv 2210.14745 | PDF from arXiv (the review read the LaTeX source, tar `e3c789ed62c52313`) | `03a18c6e6feb3896` |

The hashes of SP08, R-79 and arXiv v2 are those of the copies read for phase 4 and the
review. Results are cited by source and number, as in `docs/design-phase4.md`.

**Marks**, as in phase 4:
* **[source]**: read in the source; text in quotation marks is verbatim.
* **[Lean]**: proved in Lean, frozen at v4.363 unless said otherwise.
* **[checked]**: computed by a committed script, with exact arithmetic.
* **[hand]**: an argument given here in full.
* **[analysis]**: my own argument, sketched here, not checked by Lean.
* **[guess]**: an estimate or expectation, with no argument.

All Lean in this note is a sketch: it has not been compiled, and the names are proposals.

### Check D11, committed with this note

`verification/phase4b_open_split.py`, with its output `phase4b_open_split_output.txt`. Run
it with `python3 -I verification/phase4b_open_split.py verification` (about 30 seconds).
* **Queries.** D9's 1 209 conditional queries on 300 random graphs (seed 20261204).
* **Code.** D9's code is used unchanged: the amended IDC\* (reading `a`), its witness
  search (three couplings of one binary model) and its certainty classes.
* **The check.** Identifiability of an unconditional query is decided by the port of
  `Ctf/Check.lean` in `phase4_complete.py`, which follows the Lean text definition by
  definition. Like `Ctf.ctfCheck_iff`, it speaks about every set of values. The earlier
  prototype `phase4_symbolic.py` runs beside it; the two agree on all 514 checks.

**(a) Where the amended IDC\* fails.** For each of its 257 failures, D11 takes the pair
`(γ′, δ′)` that line 5 receives and checks `δ′` and `γ′ ∧ δ′`:

| D9's class | `δ′` identifiable, `γ′ ∧ δ′` not | `γ′ ∧ δ′` identifiable, `δ′` not | neither (the residual) | total |
|---|---|---|---|---|
| witnessed (a coupling witness) | 109 | 5 | 60 | 174 |
| open (no witness, no sound algorithm) | 55 | 2 | 26 | 83 |

Three readings:
* **First column.** Lemma L1 (section 3) makes the verdict exact: these queries are not
  identifiable for some sets of values.
* **Second column.** Lemma L2 gives the same verdict, once L2 is proved.
* **Third column.** This is the residual of section 3.

No query of the first two columns has a coupling witness against it being identifiable.
That is consistent, since every query in the table is a failure.

**(b) Query (15, 3), a residual one.** The graph is `V1 → V2`, with an isolated `V0`. After
minimization the query is

`P(V2 = 0 | V2_{v1=0} = 0, V2_{v1=1} = 0)`.

* **With binary `V1`** the query is 1 in every model [hand]: `V2 = V2_{v1=V1}` is one of
  the two conditioned copies.
* **With `V1` taking three values** it is not identifiable [checked]. Take `V1` uniform and
  let `r` be `V2`'s response function, with `r(0)` and `r(1)` independent fair bits:
  * model A has `r(2) = r(0)`;
  * model B has `r(2)` an independent fair bit.

  The two models have the same kernels, so the same P\* (there are no latents). Both have a
  positive observed law and `P(δ) = 1/4`. The conditional is `1` in A and `5/6` in B.

D9's witness search uses binary values, so it could not settle this query. Section 2.4
draws the consequence.

## 1. The starting point

**What phase 4 froze** [Lean]:
* `Ctf.idcStar`: IDC\* with G4 repaired. Its line 4 is `test4` and `step4`, on the twin
  graph of unmerged copies, conditioned on the other copies of δ. Its line 5 asks the
  check (`ctfCheck`) for `γ ∧ δ` and for `δ`.
* `Ctf.idcStar_sound`.
* `Ctf.CtfIdentifiableCond` (section 2).

Nothing about the completeness of IDC\* was frozen.

**The review's conclusions**, and what each means here:
* **G1 is in T22.** It is cited as T22's remark, not claimed. 4b does not depend on it,
  since make-cg's copies are minimized in Lean (`Ctf/Graph`).
* **G2 may be a convention.** 4b does not depend on it: line 5 calls the check, not ID\*'s
  line 6.
* **G4.** The conditioning set is needed for soundness (D6a, `g4_witness`). But on
  (198, 2), the merged reading with the set fails although the query is identifiable. The
  twin reading succeeds there (`idcStar` by `#eval`, then `idcStar_sound`). So "too
  strong" is a property of the merged graph, not of the frozen test. Section 4 checks
  whether the frozen test is too strong anywhere.
* **G6 is mostly a reading of line 5.**
  * 20 of reading `m`'s 22 certain failures come from line 5 read as a sum of `P′` over
    γ's values (D10 (e)).
  * Under the twin reading only E2 remains, where γ follows from δ. D9's amendment
    removes it.
  * 4b does not pursue G6 as a finding. E2 and (198, 2) become sanity examples
    (question 7).
* **G7 is unchanged.** 4b does not use Lemma 3's "if and only if". Section 2 records what
  the choice of reading implies for it.

**What "open" meant in D9.** A failure was open when:
* D9's witness search (couplings of binary models) found nothing; and
* the Lemma 3 reference `mrg` said "not identifiable", under reading (A), which E1 shows
  is not exact.

Both halves are weaker than they look:
* couplings never change the laws of the latents, which the zig-zag needs (SP08 Lemma 28);
* binary values hide queries such as (15, 3).

D11 shows that most of the open set is decided by results already frozen, once L1 is
proved.

## 2. Which identifiability: the value or the conditional distribution

### 2.1 The two readings

* **(V) the value.** This is the frozen `Ctf.CtfIdentifiableCond G U β γ δ`. For every
  injective interpretation `ι` of the labels of `γ ∧ δ`, any two models that agree on P\*,
  the first with a positive observed law, give `P(γ | δ)` the same value whenever both give
  δ a positive probability. Labels encode which values are equal. A query is therefore a
  value *pattern*, and (V) asks for the value at every interpretation of that pattern.
* **(D) the conditional distribution.** The law of γ's variables given δ at δ's values:
  (V) for every value of γ's variables. In labels: every **refinement** of γ's labels.
  * Each event of γ takes either a label that the query already uses at its vertex or a
    fresh one.
  * Events of γ at one vertex may share a fresh label.

  There are finitely many refinements, so (D) is the finite conjunction of (V) over them.

(D) implies (V), since the given labels are one refinement. The converse fails.
**E1** (`X → Y`, `X ↔ Y`, `X` with at least three values) is the instance [hand; checked:
D10 (a)]:
* (V) holds: `P(X=0 | Y_{x=0}=0) = P(X=0, Y=0) / P_{x=0}(Y=0)`.
* (D) fails: `P(X=1 | Y_{x=0}=0)` needs `P(X=1, Y_{x=0}=0)`, which D10's two models give as
  `4/15` and `1/15`, with the same denominator.

### 2.2 What the sources say [source]

**SP08's general definition speaks of distributions.** Def. 2, p. 1945: "We say that φ is
θ-identified in T if φ is uniquely computable from θ in any M ∈ M." And: "In our context,
the objects φ, θ are probability distributions derived from the PCM, where θ represents
available information, while φ represents the quantity of interest."

**SP08's statements about counterfactuals speak of values:**
* the interventional algorithms take values: "INPUT: x,y value assignments" (ID, p. 1952)
  and "INPUT: x,y,z value assignments" (IDC, p. 1954);
* IDC\* line 1, p. 1961: "if ID*(G, δ) = 0, return UNDEFINED", which depends on δ's
  values;
* Thm 26, p. 1963: "if IDC* does not output FAIL, the expression it returns is equal to
  P(γ|δ) in a given causal graph, if that expression is defined, and UNDEFINED otherwise";
* Lemma 27, p. 1964: non-identifiability "for any value pair".

**CLB21 defines and states everything per value:**
* Def. 5, R-79 p. 6: "A query P(Y∗ = y∗) is said to be identifiable from Z in G, if
  P(Y∗ = y∗) is uniquely computable from the distributions {P_{z_j}(V)} … in any causal
  model which induces G."
* Theorem 6, p. 9: "A counterfactual probability P(Y∗ = y∗ | X∗ = x∗) is identifiable from
  Z and G if and only if CTFID returns an expression for it."
* Only the ctf-factor is called a distribution (Def. 4, p. 5): "A counterfactual factor is
  a distribution of the form P(W_{1[pa1]} = w1, …)".
* Section 4, p. 9, warns that the ratio can be identifiable when its parts are not: "It is
  immediate to write such a query as P(W∗ = w∗)/Σ_{y∗} P(W∗ = w∗) with W∗ = Y∗ ∪ X∗, and
  try to identify it using CTFIDU. Nevertheless, depending on the graphical structure, the
  original query may be identifiable even if the latter is not."

**T22**, after defining P\*: "a counterfactual probability distribution P(γ) is
identifiable if it can be expressed using purely interventional and observational
probabilities of the given causal model". It calls `P(γ)` a distribution, but γ carries
values.

**The algorithms ask for more than their theorems state.**
* SP08's line 5, "P′/P′(δ)", is read on p. 1963 as `P′` summed over γ's values, the
  "analogue of line 2 of IDC". That needs `P′` at every value of γ.
* CLB21's Algorithm 2 (p. 10) has "3: let Q ← CTFIDU(⋃ D_{pa_d}, d∗, Z, G)" and
  "4: return Σ_{d∗∖(y∗∪x∗)} Q / Σ_{d∗∖x∗} Q". That needs `Q` at every value of
  `d∗ ∖ x∗`, `Y∗`'s values included.

  Both ask, of the joint inside the algorithm, what (D) would ask. Both papers' theorems
  are about the value (V). G6's line-5 failures and G7's E1 come from this mismatch.

### 2.3 The choice: (V), with (D) as a corollary [analysis]

Recommended (question 1):
1. Both papers state their theorems per value: SP08 Thms 26, 31 and 32; CLB21 Def. 5 and
   Thm 6.
2. The frozen definition and `idcStar_sound` are (V). A different primary reading would
   need new names for everything.
3. A decision procedure for (V) decides (D), by the finite conjunction over refinements.
   The converse is false (E1).
4. (V) is the finer question, so its procedure carries more information.

**What this means for G7** [analysis; not yet in the review]. Under (V), E1 stands as a
counterexample to Lemma 3's "only if" half under reading (A). Under our reading of CTFIDU
on a symbolic `d∗`, it is also a counterexample to Theorem 6:
* Algorithm 2's line 4 sums `Q` over `X`'s value `x′`;
* at `x′ ≠ 0` the factor `P(X = x′, Y_{x=0} = 0)` is inconsistent (Def. 6 (i));
* so CTFID returns FAIL on a query that is identifiable.

This is a provisional answer to the review's question 12. It goes into the review only if
the owner wants it there before the review is done (question 7).

### 2.4 Value sets, positivity and line 5

* **Every set of values**, as in phase 4 (the `∀ β` form of `ctfCheck_iff`).
  * The binary question stays deferred, with phase 2's.
  * D9's counts are binary, so 4b's checks use the check's label semantics: a summed
    variable ranges over every value, the labelled ones included.
  * Explicit countermodels use at least one more value than the query names at a vertex.
    (15, 3) is the reason (D11 (b)).
  * Residual query (0, 3) shows the same effect differently [hand]. Its δ has
    `V3_{v0=0} = 0` and `V3 = 1`, which implies `V0 ≠ 0`. Labels cannot express such
    negative information; with binary `V0` it becomes the equality `V0 = 1`.
* **Positivity**, as frozen: a positive observed law in the first model, and δ possible
  in both. Every countermodel of 4b must meet this. The noise lemma N (section 3)
  provides it.
* **Line 5** is read as in Lean: the check on `γ′ ∧ δ′` and on `δ′`. It is not p. 1963's
  sum of `P′` over γ. Under (V), lemma L1 shows that this reading loses nothing whenever
  `δ′` is identifiable.

## 3. An exact decision procedure

### 3.1 The idea

Some steps keep `P(γ | δ)` the same in every model and keep δ possible. By the transfer
lemma T below, such steps keep identifiability in both directions. They reduce the query
to a normal form `(γ′, δ′)`. There, line 5 is exact unless both `δ′` and `γ′ ∧ δ′` fail the
check. That last case, the **residual**, is the only place where the procedure rests on a
conjecture.

### 3.2 Steps that keep the conditional

* **S0, normalization** [Lean: `minimize`, `zeroQ`]:
  * minimize every subscript;
  * an event that sets its own vertex holds or is a contradiction.
* **S1, zero** [Lean: `prob_zero_of_zeroQ`]:
  * if `zeroQ` holds for `δ`, the query is vacuously identifiable (SP08: UNDEFINED);
  * if `zeroQ` holds for `γ ∧ δ`, it is identifiable with value `0`.
* **S2, implied events (the amendment, made an equation)** [analysis; Lean:
  `makeCg_known`]. Drop an event `e` of γ when the check of the *rest* of the query (γ
  without `e`, together with δ) gives `e`'s variable the constant `e.val` (`cstW`).
  * On every unit where the rest holds, `e` holds (`makeCg_known` applied to the rest). So
    `P(γ ∧ δ)` does not change.
  * The key equality of `e`'s variable reads only `e`'s ancestors. So the merge that
    implies `e` is found in the rest, without `e`.
  * This generalizes D9's amendment, which drops only events merged with an event of δ.

  The same step drops duplicate events of δ.
* **S3, independent parts** [Lean: `pr_and_of_disjoint`]. Events of δ that read response
  functions disjoint from those of the rest factor out of numerator and denominator. On
  the twin graph there is then no path at all, so S4 already moves them [analysis]. S3 is
  not a separate step.
* **S4, line 4 as frozen** [Lean: `test4`, `step4`, `ratio_step`].

The order is S0 and S1, then S2 and S4 repeated until neither applies. S2 removes events of
γ and S4 removes events of δ, so `|γ| + |δ|` bounds the rounds.

### 3.3 Line 5 is exact when either part is identifiable

**Lemma N, noise** [analysis]. Let `M^ε` be `M` in which every *observed* vertex, with
probability `ε`, independently, uses a uniformly random response function instead of its
own.
1. **P\* passes to the noisy model.** One world reads a uniformly random function at one
   argument, which gives a uniform value independent of the rest. So each world of `M^ε`
   is a mixture of worlds of `M` with more observed vertices intervened. Agreement on P\*
   passes from `M₁, M₂` to `M₁^ε, M₂^ε`.
2. **Positivity.** For `ε > 0`, the observed law is positive. Every query that holds on
   some unit has positive probability.
   * The unit's latents are roots, so its observed response functions can be rewritten
     to ignore the latents.
   * The noise draws those response functions with positive probability.
3. **Continuity.** Every probability is a polynomial in `ε`, so it is continuous at `0`.

The noise flags of M7b's seed models (`Ctf/SeedModel`) are the special case used for one
chain.

**Lemma E, enlargement** [analysis]. A pair of models that witnesses non-identifiability
with value sets `β` gives a witness with any larger value sets `β′ ⊇ β`.
* Extend every response function to the new values arbitrarily. The extended models never
  produce a new value, so every probability of a query with labels in `β`, and P\*, are
  unchanged.
* The observed law is no longer positive. Lemma N restores positivity, and continuity keeps
  the conditionals apart.

**Lemma T, transfer** [analysis]. Let a step map `(γ, δ)` to `(γ₁, δ₁)`, and suppose:
* in every model where δ is possible, δ₁ is possible and the two conditionals are equal;
* `δ` is not `zeroQ`.

Then `(γ, δ)` is identifiable exactly when `(γ₁, δ₁)` is.
* **Identifiability goes back** from `(γ₁, δ₁)` to `(γ, δ)` directly.
* **Non-identifiability goes back** as follows. Take two models that witness it for
  `(γ₁, δ₁)`.
  * Enlarge their value sets (lemma E) until δ holds on some unit. Since δ is not `zeroQ`,
    M8's named unit for δ does this, once every name has its own value.
  * Add noise (lemma N): δ becomes possible in both models.
  * For small `ε` the two conditionals still differ.

S2 meets the hypotheses trivially: it leaves δ unchanged, so the witness itself transfers
and lemmas E and N are not needed. S4 meets the first hypothesis by `ratio_step`. Lemmas E
and N are needed only because the moved event can have probability `0` in the witness of
`(γ₁, δ₁)`.

**Lemma L1** [analysis; the proof is short, from `ctfCheck_iff`]. If `ctfCheck` passes on
`δ′`, then `P(γ′ | δ′)` is identifiable for every set of values exactly when `ctfCheck`
passes on `γ′ ∧ δ′`.
* **"If"** is line 5's soundness.
* **"Only if."** By `ctfCheck_complete`, some value sets have two models with different
  `P(γ′ ∧ δ′)`, the first with a positive observed law.
  * `P(δ′)` is the same in both, since it is identifiable.
  * It is not `0`, or both joints would be `0`.
  * So the two conditionals differ.

**Lemma L2** [analysis]. Suppose `ctfCheck` passes on `γ′ ∧ δ′`, the query is not `zeroQ`,
and `ctfCheck` fails on `δ′`. Then `P(γ′ | δ′)` is not identifiable.
* `ctfCheck_complete` for `δ′` gives two models with different `P(δ′)`.
* Enlarge their value sets (lemma E) until `γ′ ∧ δ′` holds on some unit, then add noise
  (lemma N). Then:
  * the two joints `P(γ′ ∧ δ′)` are equal, because the joint is identifiable;
  * they are positive, because the joint is not `zeroQ`;
  * the two `P(δ′)` still differ for small `ε`.
* So the conditionals differ.

### 3.4 The residual, and conjecture R

A query is **residual** when, after S0–S4:
* it is not `zeroQ`;
* γ′ is not empty;
* no event of δ′ passes the line-4 test;
* `ctfCheck` fails on both `δ′` and `γ′ ∧ δ′`.

**Conjecture R.** Every residual query is not identifiable for some sets of values.

*Since v4.422 there is a suspected counterexample, under verification: section "B11".*

* **For R** [checked: D11]:
  * 60 of the 86 residual failures among D9's queries have a coupling witness;
  * one of the other 26, (15, 3), has a ternary witness;
  * no residual query is known to be identifiable.
* **The strongest argument against R.** The residual is defined by *our* line 4. (198, 2)
  shows that a weaker line 4, the merged reading, leaves identifiable queries in its
  residual.
  * R is the claim that the frozen twin-graph test is strong enough.
  * CLB21's own example (Eq. 24, p. 9) shows the kind of query R must not contain:
    numerator and denominator each contain a non-identifiable factor, `P(Z_x = z, X = x′)`,
    that cancels. There line 4 moves `z_x` (the factor separates), so that query is not
    residual.

  A residual query that is identifiable would show a cancellation that line 4 cannot see.
  Its structure would name the missing step.

### 3.5 The procedure

```
decide(γ, δ):           -- reading (V), for every set of values
  0  normalize γ and δ (S0)
  1  if zeroQ(δ):       return YES          -- vacuous (SP08: UNDEFINED)
  2  if zeroQ(γ ∧ δ):   return YES          -- the value is 0
  3  drop the events of γ implied by the rest (S2); if γ = ∅: return YES   -- the value is 1
  4  if an event of δ passes test4: move it (step4); go to 2
  5  if ctfCheck(δ):      return ctfCheck(γ ∧ δ)    -- exact by L1
  6  if ctfCheck(γ ∧ δ):  return NO                 -- exact by L2
  7  return NO                                      -- the residual: exact iff R holds
```

This is the **amended IDC\***: SP08's lines 1–5, with S2 added to line 4's loop and line 5
read as in Lean. So the decision procedure and the amended IDC\* are one algorithm. What
separates them is a theorem:
* soundness for YES;
* L1 and L2 for NO at lines 5 and 6;
* R for NO at line 7.

### 3.6 The oracle: check D12, exact on a corpus, with certificates on both sides

Before any completeness proof, D12 decides every query of a corpus with a certificate:
* **YES certificates**: steps S1–S4, line 5's check, and the soundness proved or proposed
  for them.
* **NO certificates**:
  * L1 or L2, through the check's completeness;
  * or an explicit pair of models, checked in exact arithmetic: equal P\* (every
    intervention on observed vertices, every value), a positive observed law, δ possible
    in both, and different conditionals.

**The witness generators:**
* **W1, couplings** (D9's), with value sets one larger than the labels at each vertex.
* **W2, linear witnesses** [analysis].
  * D9's graphs have one latent per bidirected edge. When every c-component met by the
    query has at most two vertices, the models on its canonical DAG give exactly the
    joint laws of the response functions of each c-component. A latent of large enough
    type realizes any joint law of two vertices.
  * P\* is linear in each of these laws, and the conditional is a ratio of multilinear
    forms.
  * Take a rational interior point and a direction that keeps every c-factor, found by
    exact linear algebra. If the ratio's derivative along that direction is not zero,
    there is a rational witness close by.
  * For c-components with three or more vertices the model class is not convex, and W2
    does not apply.
* **W3, chain families.**
  * M7b's chain models (`Ctf.Chain`) for a failed Definition 6 pair, with the bit `c`
    drawn with probability `p`, and noise `ε`.
  * The conditional is then a ratio of affine functions of `p`. A non-constant ratio is a
    witness.
  * W3 covers c-components of any size, and it is the route to M12 (section 6).

**The corpus:**
* D9's 1 209 queries;
* every query on at most three observed vertices (every ADMG on three vertices), with at
  most three events, at most two subscript vertices per event, and labels from `{0, 1}`.
  [guess: a few thousand queries after symmetry.]

**What D12 reports:**
* the YES/NO certificates and the open queries;
* the order dependence of S2 and S4 (four random orders, as D6 did);
* exact values for every YES, against the direct conditional in random models;
* the counts per candidate test of section 4.

**When to stop.** D12 succeeds when no query is open and `decide` agrees with every
certificate. If a residual query is shown identifiable (by hand, from a query that no
generator can witness), R is false as stated, and the work stops for the owner.

## 4. Line 4: a sound test, as complete as possible

### 4.1 What completeness asks of line 4

By L1 and L2, line 4 matters for completeness only through the residual. A sound test is
"as complete as possible" exactly when no residual query of its normal form is
identifiable. D12 checks that on the corpus, and R states it in general. The test cannot
be made stronger in the other cases: there the answer is already exact.

### 4.2 The candidates

| test | what it is | sound | on E2 | on (198, 2) | verdict |
|---|---|---|---|---|---|
| T0 | frozen `test4`: twin graph, conditioned on the other copies of δ, edges out of the moved copy removed | yes [Lean] | fails | succeeds | the base |
| **T1** | T0, with S2 before every test | yes [analysis: `makeCg_known`, `ratio_step`] | succeeds | succeeds | **recommended** |
| T2 | the merged graph (reading `m`), with the conditioning set | not proved: merges hold only on the event (`docs/design-phase4.md`, item 3) | succeeds | fails | rejected |
| T2′ | the merged graph without the conditioning set (as printed) | no: D6a, `g4_witness` | – | succeeds (D10 (f)) | rejected |
| T3 | several events of δ moved at once | yes (rule 2) | – | – | no gain [analysis] |
| T4 | CLB21 Def. 7's ancestral components, with merges on a shared vertex, as a pre-step | checked only: Eq. (25) has no wrong value in D9 after that fix | – | – | no gain in D9 |

* **T1 and the review's question 8.** Question 8 asked for a sound line 4 that succeeds on
  both E2 and (198, 2). T1 is one:
  * E2 is solved by S2, since γ follows from δ;
  * (198, 2) is solved by the twin graph, where `V0` is isolated from δ's copies.

  The repair G4 is too strong only on the merged graph.
* **T3 adds nothing** [analysis]. Suppose a set `S` of δ's events passes rule 2's test
  `(γ ⊥ S | δ ∖ S)` without the edges out of `S`. By weak union, which d-separation has,
  each `e ∈ S` passes `(γ ⊥ e | δ ∖ {e})`. The edges out of the other events of `S` do not
  matter there: those events are conditioned on, so a path through them must enter them
  as colliders. So single moves reach the same normal form.
* **T4 adds nothing.** In D9, the Lemma 3 reference with vertex merges (`mrg`) identifies
  exactly one query that the twin reading does not: E2 (`t_fail_mrg_ID: 1`), which S2
  covers.

### 4.3 Recommendation and checks

T1 (question 3). D12 checks it on the corpus:
* no wrong value;
* the same answer in every order of S2 and S4;
* every residual query witnessed (R on the corpus).

If the last check fails, the identifiable residual query shows the missing step. It would
be added as S5, with its soundness on paper, before any Lean.

## 5. The amended IDC\* in Lean

The frozen `idcStar`, `test4`, `step4` and `CtfIdentifiableCond` are reused unchanged. The
new algorithm gets a new name (question 4); `idcStarA` is used below.

### 5.1 Definitions

```lean
namespace PearlDoCalculus.Ctf
variable {V : Type} [DecidableEq V] [Fintype V] (G : DAG V) (U : Finset V)

/-- Lemma N: every observed vertex, with probability `ε`, uses a uniformly random response
function instead of its own. -/
noncomputable def noisy (ε : ℝ≥0∞) (hε : ε ≤ 1) (M : SCM G α) : SCM G α

/-- S2: the events of γ that the rest of the query forces (the check's constant). -/
def dropImplied (γ δ : SQuery V) : SQuery V

/-- The amended IDC*, with fuel: line 3, S2, then line 4 while an event moves, then line 5. -/
def idcStarAN : ℕ → SQuery V → SQuery V → Bool
def idcStarA (γ δ : SQuery V) : Bool := idcStarAN G U (γ.length + δ.length) γ δ

/-- The pair line 5 receives. -/
def line5Pair (γ δ : SQuery V) : SQuery V × SQuery V

/-- The residual: line 5 is reached and the check fails on both parts. -/
def Residual (γ δ : SQuery V) : Prop
```

### 5.2 Target theorems

```lean
-- Lemma N
theorem agree_noisy (h : AgreeStar U M₁ M₂) : AgreeStar U (noisy U ε hε M₁) (noisy U ε hε M₂)
theorem marginal_noisy_ne_zero (hε : ε ≠ 0) : ∀ a, (noisy U ε hε M).toCM.marginal Uᶜ a ≠ 0
theorem prob_noisy_ne_zero (hroot) (hq : q.Observed U) (hε : ε ≠ 0) (ι : Interp q α)
    (hs : ∃ r : Profile G α, Holds r (q.inst ι)) : prob (noisy U ε hε M) (q.inst ι) ≠ 0
theorem tendsto_prob_noisy :
    Tendsto (fun ε => prob (noisy U ε _ M) γ) (𝓝[>] 0) (𝓝 (prob M γ))
-- Lemma E: a witness survives larger value sets
theorem not_idcCond_enlarge (e : ∀ v, β v ↪ β' v) (h : ¬ CtfIdentifiableCond G U β γ δ) :
    ¬ CtfIdentifiableCond G U β' γ δ

-- Lemma T, and the steps
theorem idcCond_iff_of_step (hstep : RatioStep G U (γ, δ) (γ₁, δ₁)) (hz : zeroQ G U δ = false) :
    (∀ β, CtfIdentifiableCond G U β γ δ) ↔ (∀ β, CtfIdentifiableCond G U β γ₁ δ₁)
theorem ratioStep_dropImplied : RatioStep G U (γ, δ) (dropImplied G U γ δ, δ)

-- Lemmas L1 and L2 (root latents; the `exo` forms follow through `Ctf/Transfer`)
theorem idcCond_iff_of_check_delta (hroot) (hq : (γ ++ δ).Observed U)
    (hd : ctfCheck G U δ = true) :
    (∀ β, CtfIdentifiableCond G U β γ δ) ↔ ctfCheck G U (γ ++ δ) = true
theorem not_idcCond_of_check_joint (hroot) (hq : (γ ++ δ).Observed U)
    (hj : ctfCheck G U (γ ++ δ) = true) (hz : zeroQ G U (γ ++ δ) = false)
    (hd : ctfCheck G U δ = false) : ∃ β, ¬ CtfIdentifiableCond G U β γ δ

-- the amended IDC*
theorem idcStarA_sound (hroot) (hq : (γ ++ δ).Observed U) (h : idcStarA G U γ δ = true) :
    ∀ β, CtfIdentifiableCond G U β γ δ
/-- Completeness outside the residual. -/
theorem idcStarA_exact (hroot) (hq) (h : idcStarA G U γ δ = false)
    (hr : ¬ Residual G U (line5Pair G U γ δ).1 (line5Pair G U γ δ).2) :
    ∃ β, ¬ CtfIdentifiableCond G U β γ δ
theorem ctfIdentifiableCond_of_sim … -- conditional identifiability along `Sim`
theorem idcStarA_sound_exo …
theorem idcStarA_exact_exo …
```

### 5.3 Sanity theorems

| query | graph | expected | how |
|---|---|---|---|
| E2 (G6's instance) | `V0 → V1 → V2`, `V0 ↔ V1`, `V1 ↔ V2` | `idcStarA` true, `idcStar` false | `#eval`; identifiability by `idcStarA_sound` |
| (198, 2) | the chain `V0 → V1 → V2` | `idcStarA` true | `#eval` |
| (15, 3) | `V1 → V2`, isolated `V0` | `idcStarA` false; not identifiable with `V1 : Fin 3` | a Lean witness with D11 (b)'s two models, by `decide` on the weights, as `g4_witness` |
| E1 | `X → Y`, `X ↔ Y` | `idcStarA` true; the refinement `X = 1` false (reading (D)) | `#eval` |
| D6a | `Z ↔ C ↔ Y` | `z` not moved; true by line 5 | `#eval` |
| a query of D11's first column | from D11 (a) | `idcStarA` false, and not identifiable by L1 | `#eval` and `idcStarA_exact` |

The statements about runs of the algorithm are `#eval` only. As in phase 4, `decide` does
not reduce `dsepSetB` on the twin graph (left open since M11, risk 5).

## 6. M12: completeness on the residual

**The target:**

```lean
theorem not_idcCond_of_residual (hroot) (hq) (hres : Residual G U γ δ) :
    ∃ β, ¬ CtfIdentifiableCond G U β γ δ
theorem idcStarA_iff (hroot) (hq) :
    idcStarA G U γ δ = true ↔ ∀ β, CtfIdentifiableCond G U β γ δ
theorem idcStarA_iff_exo (hq) : …
```

`idcStarA_iff` follows from `idcStarA_sound`, `idcStarA_exact` and
`not_idcCond_of_residual`.

**Two routes for R** [guess]. Which one to take is decided by which generator covers D12's
residual queries.
1. **Chain families (W3).** Take a failed Definition 6 pair of `γ′ ∧ δ′`, M7b's two models
   with the bit `c` drawn with probability `p`, and noise.
   * The danger is degeneracy. In (198, 2), γ does not read the chain, so both models give
     the same conditional.
   * The residual's hypothesis ("no event of δ′ passes the test") must supply a
     d-connection from γ′ to the chain. Turning that d-connection into a change of the
     ratio is the core of the proof, and the part I cannot yet sketch in full.
2. **Perturbations (W2, generalized).** Find a direction that keeps P\* in the laws of one
   c-component, and show that the ratio's derivative along it is a nonzero polynomial in
   the base point.
   * This is algebraic and close to CLB21's free-parameter argument (Lemma 3's proof,
     R-79 pp. 19–23).
   * It is linear only for c-components with at most two vertices.

**When M12 starts.** All of these must hold:
1. D12 leaves no query open and witnesses every residual query of the corpus.
2. R has a proof on paper, written into this note's Progress.
3. The owner decides whether that proof first goes to an adversarial review (question 6).

Otherwise phase 4b ends with `idcStarA_exact`: completeness outside a decidable residual.
That is a theorem in its own right.

## 7. Units

| unit | content | size | tag |
|---|---|---|---|
| B1 | check D12 (Python): the oracle of section 3.6, the corpus, W1–W3, the tests T0–T4, the order test; stop if a query stays open or R fails | about 800 lines of Python | v4.367 |
| B2 | `Ctf/Noise.lean`: `noisy`, `agree_noisy`, positivity, `prob_noisy_ne_zero`, continuity; lemma E, `not_idcCond_enlarge` | M | v4.368 |
| B3 | `Ctf/CondExact.lean`: lemma T and `RatioStep`, `ratioStep_dropImplied`, L1, L2, conditional transfer along `Sim` | M | v4.369 |
| B4 | `Ctf/IdcAmended.lean`: `dropImplied`, `idcStarA`, `line5Pair`, `Residual`, `idcStarA_sound`, `idcStarA_exact`, the `exo` forms; the sanity table, with the (15, 3) witness | M–L | v4.370 |
| B5 | the proof of R on paper (this note, Progress); stop for the owner | document | v4.371 |
| B6 | M12, `Ctf/IdcComplete.lean`: `not_idcCond_of_residual`, `idcStarA_iff`, `idcStarA_iff_exo` | L | v4.372, may be split |
| B7 | optional: reading (D), `CtfIdentifiableCondD`, the refinements of γ, `idcStarAD_iff` (the conjunction) | S–M | after B4 |
| B8 | documents (HANDOFF, README, `results.md`, roadmap), axioms in `AxiomCheck.lean`, the freeze proposal; stop | S | last |

**Notes on the units:**
* **The order.** B1 comes first: it decides whether R is credible before any Lean is
  written. B2–B4 are worth doing whatever B1 finds, since `idcStarA_exact` stands without
  R. B6 starts only with the owner's go.
* **The rules.** Each unit is one commit and one tag, after `CHECK OK` and `PHASES OK`. The
  units run without a stop, except where the table says stop or a check finds a
  counterexample. The tags shift if a unit is split.
* **[guess] Size:** B2–B4 together 900 to 1 400 lines of Lean; M12 1 500 to 3 000 more.
  M12 stops for the owner if it passes 3 000 lines, as phase 4 decided.

## 8. Risks, largest first

1. **R is false, or its proof is long (M12).**
   * The evidence for R is D9's 60 witnessed residual queries and (15, 3); 25 residual
     queries have no witness yet.
   * The route through chain models has a known degeneracy (section 6), and the residual
     hypothesis is a d-separation fact that must become an inequality between two ratios.
   * Fallback: `idcStarA_exact`, with the residual as a decidable exception.
   * [guess] M12 is 1 500 to 3 000 lines, and the likeliest unit to stall.
2. **The oracle may not close the corpus.**
   * W2 needs c-components of at most two vertices.
   * W3 can be degenerate.
   * Value sets of three or more make the exact comparison of P\* expensive: every
     intervention, at every value, on up to four vertices.

   If queries stay open, B1 stops for the owner with the list.
3. **Lemma N in the library's terms.** The interventional law of a noisy model as a
   mixture over the sets of noisy vertices needs bookkeeping with `doModel`. [guess] This
   is the largest proof of B2. An alternative is to prove agreement world by world, as
   `Chain.agree` does, without the mixture formula.
4. **Lemma T needs the steps in a common form** (`RatioStep`), and lemma E.
   * `ratio_step` gives S4's hypotheses.
   * For S2 the merge must be found in the rest of the query (section 3.2). That needs a
     lemma that key equality reads only ancestors.
   * Going back through S4 needs value sets large enough for M8's named unit of δ
     (lemma E). The value types of the witnesses (`Ctf/SeedModel`) are built from the
     names of one query, not of δ.

   [guess] S–M each; lemma E is the one most likely to grow.
5. **Kernel evaluation.** `decide` does not reduce `dsepSetB` on the twin graph, so
   statements about runs of `idcStarA` are `#eval` only. Finding why the reduction gets
   stuck (open since M11) would give `decide`-checked sanity theorems. It is a separate
   item.
6. **Frozen definitions.** `test4` asks that the moved copy not be a copy of γ, and S2
   changes γ between tests. Both are reused unchanged. If T1 needs a different test,
   that test gets a new name.
7. **Reading (D)** (B7): enumerating the refinements of labels in Lean is fiddly. It is
   optional.

## 9. Essential, optional, and the order

| part | status |
|---|---|
| the choice of reading (section 2) | essential: everything else depends on it |
| D12, the oracle (B1) | essential, and first: it tests R before Lean |
| lemmas N, T, L1, L2 (B2, B3) | essential: they make line 5 exact |
| the amended IDC\*, sound and exact outside the residual (B4) | essential: the roadmap's step 2, and the fallback result |
| R on paper (B5) | essential before M12 |
| M12 (B6) | the roadmap's step 3; only with the owner's go |
| reading (D) (B7) | optional |
| the CTFID trace on E1 in the review (section 2.3) | the owner's decision |

## 10. Questions for the owner

1. **The reading.** Reading (V), the value, as frozen, with (D) as an optional corollary
   (B7)? Recommended.
2. **Value sets.** Every set of values, as in phase 4, with the binary question deferred
   and 4b's checks using the label semantics? Recommended.
3. **Line 4.** T1: the frozen twin-graph test, with S2 before each test. T2–T4 rejected for
   the reasons in section 4? Recommended.
4. **The name.** `Ctf.idcStarA`, with `idcStarAN`, `dropImplied`, `line5Pair`, `Residual`,
   `noisy` and `RatioStep`? Or another name for the amended algorithm?
5. **D12 first.** D12 before any Lean, with a stop if a query stays open or a residual
   query turns out identifiable? Recommended.
6. **M12's go.** M12 only after D12 is clean and R has a proof on paper. Should that proof
   have an adversarial review first? Stop at about 3 000 lines?
7. **The review.**
   * G6: with line 5 read as in Lean and S2 in place, it reduces to E2. Retire G6 as a
     claim, and keep E2 and (198, 2) as sanity examples?
   * G7: leave it as the review left it. Add the CTFID trace on E1 (section 2.3) to the
     review now, as a provisional answer to its question 12, or only after the review?
8. **Positivity.** Unchanged: a positive observed law of the first model, δ possible in
   both, and laws with zeros left to phase 5b? Recommended.

### The owner's answers (5 December 2026)

The owner reviewed the note and answered the eight questions:
1. **The reading:** (V), the value, as frozen, with (D) as a corollary.
2. **Value sets:** every set of values; the binary question is deferred.
3. **Line 4:** T1, the frozen twin-graph test, with S2 before each test.
4. **The name:** `Ctf.idcStarA` (with the helper names of question 4).
5. **D12 first:** D12 before any Lean, with a stop if a query stays open or a residual
   query turns out identifiable.
6. **M12's go:** only after D12 is clean and R has a paper proof that has passed an
   adversarial review. Stop at about 3 000 lines.
7. **The review:** G6 is retired as a claim; E2 and (198, 2) stay as sanity examples. The
   CTFID trace on E1 (section 2.3) is not added to the review document until the review is
   done, so as not to bias it.
8. **Positivity:** unchanged.

No 4b code is started yet: phase V (verification) comes first (`docs/roadmap.md`).

## 11. Freeze plan

At the end of the phase, `verification/phases.txt` gets the line

```
phase4b  v4.3NN  verification/StatementsPhase4b.lean  verification/statements_phase4b.txt
```

`StatementsPhase4b.lean` sets `pp.fullNames true` and `pp.proofs false`, as phases 2 to 4
do, and prints the following.
* **Definitions:**
  * `Ctf.noisy`, `Ctf.dropImplied`, `Ctf.idcStarAN` (by its defining equations),
    `Ctf.idcStarA`, `Ctf.line5Pair`, `Ctf.Residual`, `Ctf.RatioStep`;
  * `Ctf.CtfIdentifiableCondD` if B7 is done;
  * the example graphs and models of the sanity theorems;
  * the helpers they depend on that no earlier phase prints.
* **Statements:**
  * Lemma N: `agree_noisy`, `marginal_noisy_ne_zero`, `prob_noisy_ne_zero`,
    `tendsto_prob_noisy`; lemma E: `not_idcCond_enlarge`;
  * `idcCond_iff_of_step`, `ratioStep_dropImplied`;
  * L1 `idcCond_iff_of_check_delta`, L2 `not_idcCond_of_check_joint`;
  * `ctfIdentifiableCond_of_sim`;
  * `idcStarA_sound`, `idcStarA_exact`, and their `exo` forms;
  * if M12 is done: `not_idcCond_of_residual`, `idcStarA_iff`, `idcStarA_iff_exo`;
  * the (15, 3) witness, and the sanity theorems that are proofs, not `#eval`.
* **Their axioms**, which must be the standard three.

**Earlier freezes are untouched.**
* Nothing in `StatementsPhase{1,2,3,3b,4}.lean` or `verification/public_statements.txt`
  changes.
* `idcStar`, `test4`, `step4`, `CtfIdentifiableCond` and `idcStar_sound` keep their frozen
  statements.
* Phase 4b adds new files under `PearlDoCalculus/Ctf/` and changes no existing definition.

**Who writes what**, as `CLAUDE.md` requires:
* `phases.txt` and the phase files are the owner's;
* B8 proposes the content of `StatementsPhase4b.lean` in this note;
* with the owner's go-ahead, one commit writes the file and the manifest line;
* the owner runs `scripts/check_phases.sh --baseline phase4b`;
* the freezing commit is tagged, and `check_phases.sh` is run again after the tag.

## W4-A: lemma W4, the latent swap keeps P\*

Asked by the owner after C2 (v4.412): state lemma W4 exactly, and prove on paper that its
two models agree on P\*, by an involution of the latent bit. Paper only at v4.412, for
adversarial review (passed: no mathematical errors). Text fixes from the review, and the
Lean, at v4.413: `Ctf/W4.lean` proves the P\* agreement (`w4_pstar_eq`), and
`Examples/W4Smallest.lean` the smallest W4 case of D12 (unit W4-B, Progress). In this section, **[proved]** marks a step argued in full
here, **[proved in Lean: …]** a step that is a Lean definition or theorem, and
**[argued]** a step that is not a full proof.

### The setting

Everything is as in the rest of 4b [proved in Lean: definitions].
* `G` is a latent DAG with observed vertices `O` and latent vertices `L`. Every latent is
  a root (`hroot`), and every vertex `z` has a finite, nonempty set of values `dom(z)`
  (`Fintype` and `Nonempty` in Lean; the uniform noise needs `dom(z)` nonempty).
* A model (`SCM`) gives each vertex `z` a law on its response functions
  `R_z : dom(pa(z)) → dom(z)`, independently across vertices. **Locality:** a response
  reads only the vertex's parents, so a vertex that is not a child of `ℓ` cannot read
  `ℓ`'s value. For a latent root this is
  a law `π_z` on `dom(z)`. Write `pa_O(z)` and `pa_L(z)` for the observed and the latent
  parents of `z`.
* The kernel of `z` at a parent value `p` is `K_z(p)(y) = P(R_z(p) = y)` (`SCM.toCM`).
* P\* is the family of interventional laws of the observed vertices, under every
  intervention `do(X = a_X)` on observed vertices (`AgreeStar`). Write `P^M_X(a)` for its
  value at a full assignment `a` of `O` that agrees with the intervention on `X`.
* Two models with the same latent laws and the same kernels agree on P\*: `AgreeStar` is
  a statement about `toCM`, which keeps only the kernels. At an `a` that disagrees with
  the intervention, both laws are 0. So it is enough to compare `P^M_X(a)` at the `a`
  that agree with it.

### The two models

**Data.**
* **(H1)** Two observed vertices `w`, `v` with an edge `w → v`.
* **(H2)** A latent `ℓ` whose children are exactly `v` and `w`. In D12, this is the latent
  of a bidirected edge `v ↔ w`. Its values are `{0, 1}` and its law is uniform. The other
  latents have any laws. *The proof of P\* agreement uses only `ch(ℓ) ⊆ {v, w}`*, so
  that no vertex other than `v` and `w` can read `ℓ`. That `v` and `w` are children of `ℓ`
  is needed only to define the responses below, which read `ℓ` there.
* **(H3)** An argument `x` of `v`: a value of `pa_O(v)`. Write `x_w` for its value at `w`.
* **(H4)** `w` has at least two values other than `x_w`. `σ_w` is a permutation of
  `dom(w)` that fixes `x_w` and has no other fixed point, for example a cycle through the
  other values.
* For every observed `z`, a law on base functions `t_z(p, u′)`, where `p` is a value of
  `pa_O(z)` and `u′` a value of the latent parents other than `ℓ`. These functions **do
  not read `ℓ`**. For `v`, the law is on pairs `(t_v, t′_v)`, where `t′_v(u′) ∈ dom(v)`
  is an alternative value at the argument `x`.
* A noise level `ε ∈ [0, 1]`.

**The responses** in model `m ∈ {1, 2}`. Write `s_1 = 0`, `s_2 = 1`; `b` is the value of
`ℓ`, `u′` the values of the other latent parents, and `⊕` is addition mod 2.
* `z ∉ {v, w}`: `R_z(p, u) = t_z(p, u′)`.
* `w`: `R_w(p, u) = σ_w^b(t_w(p, u′))`. With `b = 1`, the values other than `x_w` are
  permuted.
* `v`, at `p ≠ x`: `R_v(p, u) = t_v(p, u′)`.
* `v`, at `p = x`: `R^m_v(x, u) = t′_v(u′)` if `b ⊕ s_m = 1`, and `t_v(x, u′)` otherwise.
  This is the only place where the two models differ: model 2 swaps `v`'s two laws at
  `x`.
* **Noise.** With probability `ε`, independently for each observed `z` and of everything
  else, `R_z` is replaced by a uniformly random function from `dom(pa(z))` to `dom(z)`.

This is D12's `w4_models` (`verification/phase4b_oracle.py`), which draws the base laws
at random. There `ℓ` is the uniform bit `U`, `t′_v` is `tabx`, and `σ_w` is the cycle
`perm` [checked against the code by reading].

### Lemma W4

*In Lean (v4.413):* `W4.Data` holds the data, `W4.Data.model s` the two models (`s = false`
is `M_1`, `s = true` is `M_2`), and `W4.Hyp` the hypotheses. The Lean form is a little more
general:
* a test `A` on `v`'s parents' values replaces "`a_{pa_O(v)} = x`"; it must not read `ℓ`, and
  must force `w = x_w`;
* `ℓ` may have any values, with a bit `bit` and an involution `τ` that flips the bit and
  keeps `ℓ`'s law;
* `σ_w` need only send `x_w`, and nothing else, to `x_w`.

`w4_pstar_eq` is the lemma without noise, and `w4_pstar_eq_noisy` adds noise (lemma N's
`agree_noisy`); positivity with noise is `marginal_noisy_ne_zero`. The Lean proof is the
proof below, read on cells: Step 3's involution acts on full vectors of values
(`W4.flipIf`), and the factor of `ℓ` itself is kept by the law of `ℓ` (`W4.fac_l`).

Assume (H1)–(H3). Then, for every `ε`, the models `M_1` and `M_2` agree on P\*. If
`ε > 0`, both have a positive observed law.

(H4) is not used here. It is what lets the swap change a counterfactual (the remarks
below).

### Proof

**Step 1, truncated factorization** [proved in Lean: `doModel_fullJoint`, summed over the
latents]. For every model `M`, every `X ⊆ O` and every `a`:

`P^M_X(a) = Σ_u π(u) · I^M_{X,a}(u)`, where `I^M_{X,a}(u) = Π_{z ∈ O∖X} K_z(a_{pa_O(z)}, u_{pa_L(z)})(a_z)`.

Here `u` ranges over the values of all latents, and `π(u) = Π_{l ∈ L} π_l(u_l)`. The
latents are not intervened on, since `X ⊆ O`.

**Step 2, the kernels** [proved]. Write `u = (b, u′)` and `K°` for a kernel without
noise. Noise turns every observed kernel into `K_z = (1 − ε) K°_z + ε / |dom(z)|`: a
uniformly random function takes a uniform value at each single argument. The same affine
map is applied to every kernel, so each of (a)–(d) below holds for `K` as for `K°`.
* **(a)** `z ∉ {v, w}`: `K°_z(p, u)(y) = P(t_z(p, u′) = y)`. It depends on neither `b`
  nor `m`.
* **(b)** `w`: `K°_w(p, (b, u′))(y) = P(t_w(p, u′) = σ_w^{−b}(y))`. It does not depend on
  `m`. At `y = x_w` it does not depend on `b` either, since `σ_w` fixes `x_w`:
  `K°_w(p, (b, u′))(x_w) = P(t_w(p, u′) = x_w)`.
* **(c)** `v` at `p ≠ x`: `K°_v(p, u)(y) = P(t_v(p, u′) = y)`. It depends on neither `b`
  nor `m`.
* **(d)** `v` at `p = x`: `K°^m_v(x, (b, u′)) = λ_{b ⊕ s_m}(u′)`, where
  `λ_0(u′)(y) = P(t_v(x, u′) = y)` and `λ_1(u′)(y) = P(t′_v(u′) = y)`. Hence
  **`K^2_v(x, (b, u′)) = K^1_v(x, (1 − b, u′))`**.

No other kernel reads `b`: by (H2), `ℓ`'s children are among `v` and `w`, and by
locality (the setting) a response reads only its own parents, so the response of any
`z ∉ {v, w}` does not see `ℓ`. Every other latent's law, and `ℓ`'s, is the same in both
models.

**Step 3, an involution for each term** [proved]. Fix `X` and `a`. Let `τ` be an
involution of the values of the latents:
* `τ` flips `b` and keeps `u′` if `v ∉ X` and `a_{pa_O(v)} = x`;
* `τ` is the identity otherwise.

Claim: `I^2_{X,a}(u) = I^1_{X,a}(τ u)` for every `u`. Compare the two products factor by
factor:
* *Case `τ` = identity.* Either `v ∈ X`, and `v` has no factor; or `v ∉ X` and
  `a_{pa_O(v)} ≠ x`, and `v`'s factor is the same kernel in both models, by (c). Every
  other factor is the same kernel in both models, by (a) and (b). So the products agree at
  the same `u`.
* *Case `τ` = flip.* Here `v ∉ X` and `a_{pa_O(v)} = x`. By (H1), `w ∈ pa_O(v)`, so
  `a_w = x_w`.
  * `v`'s factor: `K^2_v(x, u)(a_v) = K^1_v(x, τu)(a_v)`, by (d).
  * `w`'s factor: absent if `w ∈ X`; otherwise it is `K_w(a_{pa_O(w)}, u)(x_w)`. That does
    not depend on `b`, by (b), so it takes the same value at `u` and at `τu`, and it is
    the same in both models.
  * Every factor of `z ∉ {v, w}` does not read `b` and is the same in both models, by (a).

  So the products agree, `I^2` at `u` and `I^1` at `τu`.

**Step 4, `τ` keeps the law of the latents** [proved]. `ℓ` is uniform and independent of
the other latents, so `π(b, u′) = ½ · π′(u′)`, where `π′` is the law of the others. Hence
`π(τu) = π(u)` for both choices of `τ`. Since `τ` is a bijection:

`P^{M_2}_X(a) = Σ_u π(u) I^1(τu) = Σ_u π(τu) I^1(τu) = Σ_u π(u) I^1(u) = P^{M_1}_X(a)`.

This holds for every `X ⊆ O` and every `a`, so `M_1` and `M_2` agree on P\* ∎.

**Step 5, positivity** [proved]. For `ε > 0`, every observed kernel is at least
`ε / |dom(z)| > 0`. So `P_∅(a) ≥ Σ_u π(u) Π_{z ∈ O} ε / |dom(z)| = Π_{z ∈ O} ε / |dom(z)| > 0`
for every `a`.

**What each hypothesis does.**
* (H1) is used in Step 3: an intervention-free term that reads `v` at `x` has `w = x_w`.
* (H2) is used in Steps 2 and 4: only `v` and `w` read `ℓ`, and `ℓ` is a root,
  independent of the others.
* That `ℓ` is uniform is used in Step 4. With another law, the flip does not keep `π`.
* (H4), the other latents' laws and the base laws are not used.

**A single involution for all terms?** None works pointwise for every term [proved].
Where `v ∈ X`, `w ∉ X` and `a_w ≠ x_w`, `w`'s factor depends on `b`, so `I^1(τu) ≠ I^1(u)`
in general, while `I^2(u) = I^1(u)`. The flip still works there after summing, by the
re-indexing of Step 4. So "the flip for every term" is also a correct proof, provided the
pointwise step is made only in the case `v ∉ X`, `a_{pa_O(v)} = x`. The proof above keeps
the two cases apart.

### Remarks: what the swap changes

* **(H4) is necessary for the swap to change anything** [proved]. *This concerns this
  construction only*, not every pair of models with the same P\*. Not (H4) means
  `|dom(w)| ≤ 2`: then `w` has at most one value other than `x_w`, and a permutation that
  fixes `x_w` must fix that one too, so `σ_w = id`. Suppose `σ_w` is the identity. Then
  only `R_v` at `x` reads `b`, apart from the noise.
  * Describe a unit by `b`, `u′`, the base functions, and the noise draws. Map a unit of
    `M_1` to the unit of `M_2` with `b` flipped and everything else the same, except that
    each function drawn by the noise is composed with the flip of `b`.
  * Every observed potential response, under every intervention on observed vertices, is
    the same at the two units:
    * `v` reads `b` at `x` through `b ⊕ s_m`, and the flip and the change of model cancel;
    * a noise function sees the same arguments;
    * nothing else reads `b`.
  * The map keeps the law of the units: `ℓ` is uniform, and composing a uniformly random
    function with a bijection of its arguments keeps it uniform.

  So the two models give every counterfactual query the same probability.
* **With (H4) the swap can change a counterfactual, for a suitable choice of base laws**
  [argued]. It does not for every choice: with `t′_v` equal in law to `t_v(x, ·)`, for
  example, the two models are the same. Take a world in which `w` is not `x_w`, and
  another in which `v` is read at `x`. In D12's smallest W4 query,
  `P(V2 = 0 | V0 = 0, V1_{v0=1} = 0)` on `V0 → V1`, `V0 ↔ V1`, `V0 ↔ V2`, `w` is `V0`,
  `v` is `V1` and `x` is `v0 = 1`. There:
  * the actual `w = σ_w^b(t_w)` carries information about `b`;
  * `v` at `x` has the law `λ_{b ⊕ s_m}`, which differs between the models for each `b`.

  So the joint law of the two can differ. No term of P\* holds both (Step 3): there `v` is
  read at `x` only with `w = x_w` or `w` intervened on. That it differs for some base
  laws is not proved here in general. For D12's smallest W4 case it is proved in Lean,
  with base laws chosen for the purpose (`Examples/W4Smallest.lean`, v4.413). D12 verifies it with exact arithmetic on its 18 W4
  witnesses, for the base laws drawn there.
* **Why a third value appears in W4's witnesses.** (H4) needs `|dom(w)| ≥ 3`, so W4's
  witnesses use at least three values at the parent `w` [proved, from the previous two
  remarks]. This agrees with D13: W4 does not apply with binary values.

## B5: conjecture R on paper

Asked by the owner after W4-B (v4.415): prove conjecture R (section 3.4) on paper, with W4,
the chain models and W1+. If R cannot be proved, say exactly where the proof fails and which
residual queries that affects. No Lean in this unit. The marks are as in section W4-A:
* **[proved]**: argued in full here;
* **[proved in Lean: …]**: a Lean definition or theorem;
* **[argued]**: not a full proof;
* **[checked]**: an exact computation in Python, on D12's corpus only.

### Verdict

**R is not proved.** The proof splits the residual queries into two cases, by a property
of the chain models of the check's completeness proof (phase 4, M7b and M8).
* **Case J.** Lemma J below proves every case-J query not identifiable, on every graph.
  * Its proof rests on Lean theorems; only the glue between them is new, and that glue
    is elementary.
  * *Since v4.416 (unit B6) the whole chain is in Lean* (`Ctf/LemmaJ.lean`): lemma J,
    reduction 1, and a computable case test. `not_idcCond_of_caseJ` states that the
    original query `(γ, δ)` is not identifiable when `idcStarA` says NO and `caseJ`
    holds for its line-5 pair.
  * In D12's corpus, 7 138 of the 8 219 residual queries are in case J [checked].
* **Case D**, the rest: 1 081 of D12's 8 219 [checked]. Here **the proof fails**. Every
  case-D query of the corpus has an exact witness, so R holds on the whole corpus
  [checked], but no lemma covers case D in general.
  * **D-chain, 942 queries.** The chain models of the joint, with noise `1/1000`, are a
    witness. Their agreement on P\* is a Lean theorem, and the difference of the
    conditionals is computed exactly per query [checked]. Why they separate is only
    [argued].
  * **D-open, 139 queries.** Witnessed only by the other generators: W1 for 111, W1+ for
    10 and W4 for 18 (all 18 of D12's W4 cases) [checked]. Each generator keeps P\* by a
    proof, but nothing says in general when it separates the conditionals.

Lemma J uses neither the failure of the check on δ′ nor the line-4 condition. So the
strongest argument against R (section 3.4: our line 4 may miss a cancellation) concerns
case D alone.

### B5.1 The statement and two reductions

**R** (section 6's target, `not_idcCond_of_residual`). Let the latents be roots, let the
query `(γ, δ)` mention only observed vertices, and let it be residual: its line-5 pair
`(γ′, δ′) = line5Pair γ δ` is not `zeroQ`, and `ctfCheck` fails on both `δ′` and
`γ′ ∧ δ′`. Then some finite value sets `β` make `P(γ | δ)` not identifiable:
`¬ CtfIdentifiableCond G U β γ δ`.

**Reduction 1, to the line-5 pair.** It is enough to show `¬ IdcAll G U γ′ δ′`, that is,
`(γ′, δ′)` not identifiable for some value sets.
* Each step of S2 and S4 keeps `IdcAll` in both directions [proved in Lean:
  `idcCond_iff_of_step`, `ratioStep_dropImplied`, `ratioStep_step4`].
* The induction along the steps is that of `idcStarAN_exact`, with the residual pair's
  non-identifiability in place of `not_idcAll_line5` [proved in Lean at v4.416:
  `line5PairN_spec`, `not_idcCond_of_line5`]. The hypotheses are only that `(γ, δ)` is
  observed and that `idcStarA` says NO. The residual condition is not used.

**Reduction 2, positivity is free.** Two models on `G` with value sets `β` suffice, if
they meet three conditions:
* they agree on P\*;
* δ′ has nonzero probability in both;
* the conditionals of `γ′` given δ′ differ.

Neither model needs a positive observed law: noise adds it [proved in Lean:
`not_idcCond_of_models`, from `agree_noisy`, `marginal_noisy_ne_zero` and
`eventually_div_ne`].

### B5.2 The moves that keep P\*

| move | keeps P\* | in D12 |
|---|---|---|
| recoupling one vertex's response functions, with the same one-argument law at each value of its latents | the same kernels, so the same P\* [proved in Lean: `AgreeStar` is a statement about `toCM`] | W1 |
| larger value sets | [proved in Lean: `agree_lift`] | W1+ (W1 with two extra values) |
| the chain models `c = true` and `c = false` of a failed Definition 6 pair | [proved in Lean: `Chain.agree`, every noise level] | W3, lemma J |
| noise on any pair that agrees | [proved in Lean: `agree_noisy`] | all |
| the latent swap | [proved in Lean: `w4_pstar_eq`] | W4 |

### B5.3 Lemma J

**The chain models of the joint.** Let `q = γ′ ++ δ′`. It is not `zeroQ` and the check
fails on it, so Definition 6 fails for it. Then:
* there is a chain `ch` from a failed pair of `q` [proved in Lean: `exists_chain`];
* its table is `tab G U q`, and each of its elements is a variable of `q` with the names
  of its parents [proved in Lean: `exists_chain`].

Write:
* `A = ch.model 0 true` and `B = ch.model 0 false`: the two models without noise, on the
  value sets `ch.Vals` (names, junk and bits);
* `ι = iota G U q ch.m`: each label is its own name.

**Lemma J.** Let `(γ′, δ′)` be residual. Suppose some chain `ch` built as above has
`P_B(δ′) ≠ 0`. Then `¬ CtfIdentifiableCond G U ch.Vals γ′ δ′`, and so, by reduction 1,
the query `(γ, δ)` is not identifiable for some value sets.

*Proof.*
1. `A` and `B` agree on P\* [proved in Lean: `Chain.agree` at noise `0`].
2. `P_B(γ′ ∧ δ′) = 0` [proved in Lean: `prob_model0_false`; its hypotheses are those of
   `exists_chain`, and `hz` holds because the pair is not `zeroQ`].
3. `P_A(γ′ ∧ δ′) ≥ ∏ v, μ(onesSeed v) > 0` [proved in Lean: `prob_model0_true_ge`,
   `prod_onesSeed_ne_zero`].
4. `P_A(δ′) ≥ P_A(γ′ ∧ δ′) > 0` [proved]: every unit on which `γ′ ∧ δ′` holds satisfies
   δ′ (`Holds` of a longer list implies `Holds` of a sublist; `pr` is monotone). [Proved
   in Lean: `prob_instF_append_le`, on the instantiated events `(γ′ ++ δ′).instF f` and
   `δ′.instF f`.]
5. `P_B(δ′) ≠ 0` is the hypothesis.
6. The conditionals [proved]:
   * in `B` the conditional is `0 / P_B(δ′) = 0`;
   * in `A` it is `P_A(γ′ ∧ δ′) / P_A(δ′)`. That is nonzero, because the numerator is
     nonzero and the denominator is at most `1`, so finite.

   So the two conditionals differ.
7. Reduction 2 gives `¬ CtfIdentifiableCond G U ch.Vals γ′ δ′` [proved in Lean:
   `not_idcCond_of_models`, with `ι`; the list `q.inst ι` is `(γ′ ++ δ′).instF ι.val`].
   ∎

In Lean (v4.416): `lemmaJ`; for the original query, with reduction 1,
`not_idcCond_of_chain`.

**What the hypothesis means** [the first direction proved in Lean at v4.416:
`prob_delta_ne_zero`, with the seeds `cutSeed`; the converse argued]. `P_B(δ′) ≠ 0` holds
exactly when some element
`(W_i, τ_i)` of the chain is not read by δ′: no world of δ′ evaluates `W_i` at the parent
names `τ_i`.
* *If such an element exists:* take the all-ones unit with `c = false`, and flip the edge
  bits from link `i` on. In Lean's equality form, only the success bit `s_i` is then `0`
  (the argument of `Chain.agree`). δ′ never reads it, so every variable of δ′ gets its
  name, and δ′ holds on a unit of positive weight.
* *Conversely:* if δ′ reads every element, then wherever δ′ holds, every success bit is
  `1` (the collapse of `sg_of_holds`, applied to δ′). That forces `c = true`, so
  `P_B(δ′) = 0`.

This reading is not needed for lemma J, which uses the model condition itself.

**Example.** The smallest case-J query of the corpus is `V0 → V1`,
`P(V1 = 0 | V1_{v0=0} = 0, V1_{v0=1} = 0)`. It has the shape of D11's (15, 3) after
minimization, which `Examples/IdcStar153` proves not identifiable with value sets `Fin 3`
[proved in Lean: `not_idc153`].
* The chain links the actual `V1`, whose parent `V0` carries its own name (a third value),
  to `V1_{v0=0}`.
* δ′ never reads `V1` at that name. So `B` keeps δ′ possible and kills the joint.

### B5.4 Case D: the chain models without noise are no witness

**Case D.** For every chain of the joint built as above, `P_B(δ′) = 0`. Then `B` gives δ′
probability `0`, and the pair `(A, B)` without noise fails reduction 2 [proved, by the
definition of case D].

**Lemma D-chain** [argued, with an exact certificate per query of the corpus]. Add noise
`ε` to `A` and `B`, independently at each observed vertex: with probability `ε` the vertex
uses a uniformly random response function.
* The noisy pair agrees on P\* [proved in Lean: `agree_noisy` applied to `Chain.agree`].
  δ′ is possible in both [proved in Lean: `prob_noisy_ne_zero`, since δ′ holds on a unit
  of `A`].
* Both conditionals are continuous in `ε` [proved in Lean: `tendsto_prob_noisyN`, for
  each probability].
  * `A`'s conditional tends to `P_A(γ′ ∧ δ′) / P_A(δ′)` as `ε → 0`.
  * `B`'s conditional is `0/0` at `ε = 0`. Its limit is an average over the units of
    `B` that a single noisy vertex rescues [argued]: the noisy vertex sits at an element
    whose success bit is `0`, answers the name δ′ needs there, and answers at random at
    its other arguments.
* When the noisy vertex is read by γ′ at another argument, γ′ can fail on the rescued
  units although it holds on all of `A`'s units. Then the two limits differ, and so do
  the conditionals for small `ε` [argued].
* What is *not* proved is a condition on `(γ′, δ′)` that guarantees this. Without one, the
  rescues could cancel, as the chain models cancel on D12's W4 cases.
* [checked] For 942 of the 1 081 case-D queries of D12, the chain models of a failed
  pair of the joint, with noise `1/1000`, are an exact witness:
  * the same P\*, positive, δ′ possible (`verify_pair`);
  * different conditionals.

  Their P\* agreement is the Lean theorem above. Only the difference of the conditionals
  is a computation.

The smallest D-chain query is `V0 → V1`, `P(V0 = 0 | V1 = 0, V1_{v0=1} = 0)`.
* Its chain links the actual `V1`, read at `V0`'s name `0`, to `V1_{v0=1}`, read at
  `1`. δ′ reads both elements, so `P_B(δ′) = 0`: case D.
* With noise, a rescue at `V1` makes `V1 = 0` hold with `V0` at its name and the chain's
  last bit wrong; the conditional of `V0 = 0` then differs between the two models
  [argued; the difference is checked exactly].

### B5.5 Case D-open: where the proof fails

**139 queries** of D12's corpus are in case D, and their chain models do not separate them
even with noise [checked]. For each, D12's witness search, run again with a seed of its own,
finds a witness [checked].

| generator | queries | P\* kept | separation |
|---|---|---|---|
| W1, a recoupling at one vertex | 111 | [proved in Lean: same kernels] | [checked] per query |
| W1+, the same with two extra values | 10 | [proved in Lean: `agree_lift` and same kernels] | [checked] per query |
| W4, the latent swap | 18 | [proved in Lean: `w4_pstar_eq`] | [checked] per query; [proved in Lean] for the smallest: `not_idc_w4` |

The smallest D-open query is `V0 → V1`, `V0 ↔ V2`,
`P(V2 = 0 | V1 = 0, V1_{v0=0} = 0)`.
* When `V0 = 0`, its two events of δ′ are the same event. When `V0 ≠ 0`, they read `V1`'s
  response function at two arguments.
* So `P(V0 = 0 | δ′)` depends on how `V1`'s answers at `0` and at `V0` are coupled.
  Through `V0 ↔ V2`, `V2` depends on `V0`.
* A recoupling of `V1` therefore moves the conditional (W1) [argued, and checked on the
  witness].

**Exactly where the proof fails.** A proof of R needs, for every case-D query, a P\*-kept
move that separates the conditionals. The moves are those of B5.2, and keeping P\* is proved
for each. What is missing is a **separation lemma**: a condition on `(γ′, δ′)`, implied by
case D and the residual's hypotheses, under which one of the moves changes `P(γ′ | δ′)`.
Two ingredients would be needed, and neither is proved:
1. **A path.** The residual's hypothesis that no event of δ′ passes the line-4 test gives,
   for each event of δ′, a d-connecting path in the twin graph from γ′ to it. That path
   must be turned into a dependence, given δ′, between γ′ and the coordinate the move
   changes: a chain's bit, a recoupled vertex's answers at two arguments, or a swapped
   latent bit [argued for the corpus's examples; open in general].
2. **Faithfulness of the chosen models.** The dependence must not cancel. The models of
   the moves are special (tables of names, XOR chains, deterministic responses), and
   cancellations do occur: the chain models are degenerate on the 139 D-open queries,
   with and without noise. A proof would choose the remaining parameters generically
   and show that the derivative of the ratio along the move is a nonzero polynomial.
   That is section 6's route 2 [open].

**Which residual queries are affected.**
* *In general:* every residual query in case D. For those, R is unproved. Case D is
  decidable for a given query: build the chain models of the joint's failed pairs and
  compute `P_B(δ′)`.
* *In D12's corpus:*

  | | residual | case J | D-chain | D-open |
  |---|---|---|---|---|
  | D9's queries | 86 | 62 | 22 | 2 |
  | the small corpus | 8 133 | 7 076 | 920 | 137 |
  | **all** | **8 219** | **7 138** | **942** | **139** |

  * Case J is proved (lemma J).
  * D-chain and D-open are each witnessed per query: in D-chain the P\* agreement is a
    Lean theorem and the separation a computation; in D-open, likewise for W1, W1+ and
    W4.
  * Every residual query of the corpus is therefore not identifiable, and R holds on the
    corpus. Two of the queries are proved so in Lean: (15, 3), a case-J query, and
    W4's smallest, a D-open one.
* *What has not been tested:* graphs larger than the corpus. There, case D could hold
  queries that none of the moves separates. That would be a counterexample to R, or a
  sign that another move is needed.

**Checks** (`verification/phase4b_r_cases.py`, output `phase4b_r_cases_output.txt`, about
a minute) [checked].
* For each residual query, the script builds the chain models of every failed pair of the
  joint, 14 713 chains in all, with the port of phase 4 (`phase4_complete.Countermodels`).
* On every chain it confirms Lean's two facts: the joint has probability `0` with
  `c = false`, and a positive one with `c = true`. The port's success bits are XORs of
  the edge bits, where Lean's are equalities, so its `c` is Lean's up to the parity of
  the chain. The model in which the joint is `0` is taken as `c = false`, and on every
  chain exactly one of the two is.
* It then sorts the queries into cases J, D-chain and D-open, and runs the witness search
  on the D-open ones.

## B7: case D-chain on paper

Asked by the owner after the review of B5 (v4.417). Try to prove that the noisy chain models
separate every D-chain query, by showing that the difference of the two conditionals is a
nonzero polynomial in the noise (the argument of Meek 1995 for faithfulness). Two notes from
an external review shape the answer:
1. the limit `N(ε)/D(ε)`, with both terms tending to `0`, needs equal leading order;
2. genericity only reduces "nonzero for generic parameters" to "nonzero at one point".
   Proving that such a point exists for every D-chain query is the real gap. The argument
   must not be circular.

Marks as in section B5. No Lean in this unit. The checks are in
`verification/phase4b_dchain.py`, with output `phase4b_dchain_output.txt`.

### Verdict

**Case D-chain is not proved structurally.** What is proved:
* **B7.1:** the noisy chain models separate a query for all small noise exactly when one
  polynomial, `Δ`, is not identically zero. No limit is taken; this answers note 1.
* **B7.2–B7.4:** in case D, `Δ = N_A R_B − N_B R_A`, a difference of two products of
  non-negative polynomials. When the orders of the two products differ, `Δ ≢ 0`. Each
  order is the least number of noisy vertices that make an event possible, so this is a
  combinatorial certificate, with no cancellation to fear.

On D12's corpus [checked], the deciding chain of each of the 942 D-chain queries is
certified as follows:

| certificate | queries |
|---|---|
| the orders differ (B7.4 (i)) | 907, among them 461 at first order (B7.3) |
| equal orders, different leading coefficients (B7.4 (ii)) | 34 |
| leading terms cancel; a later coefficient is nonzero (B7.4 (iii)) | 1 |

On all 139 D-open queries, `Δ ≡ 0` on every chain.

**How the nonzero point is obtained** (note 2). For each query separately: by the three
orders (907 queries), or by an exact nonzero coefficient (35). **In general it is not
obtained.** "D-chain" is, by B7.1, the property `Δ ≢ 0` for some chain of the joint. That
makes "the noisy chain models separate every D-chain query" true by definition. The real
question is which case-D queries are D-chain, and no theorem answers it. The D-open
queries show that the answer is not "all of them": there the two conditionals are equal
at every noise level. Meek's genericity adds nothing in this one-parameter family. See
B7.5 for what more parameters could do.

### B7.0 The setting

Take a residual query in case D, with line-5 pair `(γ′, δ′)`, and a chain `ch` of the joint
`γ′ ∧ δ′`, as in lemma J. Write:
* `A = ch.model 0 true` and `B = ch.model 0 false`, the two chain models without noise;
* `A_ε = noisy A ε` and `B_ε = noisy B ε`: lemma N's noise, where every observed vertex,
  independently, uses a uniformly random response function with probability `ε`.

Then:
* `A_ε` and `B_ε` agree on P\* for every `ε` [proved in Lean: `agree_noisy` applied to
  `Chain.agree`];
* for `ε > 0`, δ′ has positive probability in both [proved in Lean: `prob_noisy_ne_zero`,
  which accepts any unit on which δ′ holds, and A's all-ones unit is one].

Let `n` be the number of observed vertices. Write:
* `N_A(ε) = P_{A_ε}(γ′ ∧ δ′)` and `D_A(ε) = P_{A_ε}(δ′)`, and `N_B`, `D_B` likewise;
* `R_A = D_A − N_A` and `R_B = D_B − N_B`, the probabilities that δ′ holds and γ′ does not.

**The expansion** [proved; for cells, in Lean: `cell_noisy`]. For every event `E`,

    P_ε(E) = Σ_{S ⊆ observed} ε^|S| (1 − ε)^(n − |S|) P^S(E),

where `P^S` is the probability when exactly the vertices of `S` use a uniformly random
response function. This holds because each observed vertex's law of response functions is
the mixture `(1 − ε)·own + ε·uniform`, and the product over the vertices expands over
the set of noisy vertices.

So every `P_ε(E)` is a polynomial in `ε` of degree at most `n`, and `Δ` below has degree
at most `2n`.

**Orders** [proved]. The order of `P_ε(E)` (its lowest power of `ε` with a nonzero
coefficient) is `ord E = min {|S| : P^S(E) > 0}`. Its leading coefficient is
`Σ_{|S| = ord E} P^S(E) > 0`. Every term is non-negative, and a set `S` with `|S| < j`
contributes nothing to the coefficient of `ε^j` once `P^S(E) = 0`. And `P^S(E) > 0` holds
exactly when `E` holds on some unit of positive weight in which the vertices of `S` are
noisy. So an order is a **combinatorial** quantity, witnessed by one set `S` and one unit.

### B7.1 No limit is needed

**Lemma B7.1** [proved]. Let `Δ = N_A D_B − N_B D_A`.
* For `ε ∈ (0, 1]` both denominators are positive (B7.0), so the two conditionals
  `N_A/D_A` and `N_B/D_B` differ exactly when `Δ(ε) ≠ 0`.
* `Δ` is a polynomial of degree at most `2n`. So either `Δ ≡ 0`, and the conditionals are
  equal at every noise level, or `Δ` has at most `2n` roots, and the conditionals differ
  for every `ε` in some interval `(0, ε₀)`.
* In the second case, a fixed `ε ∈ (0, ε₀)` gives two models that agree on P\*, give δ′ a
  positive probability, and have different conditionals. By reduction 2
  (`not_idcCond_of_models`), the pair is not identifiable, and by reduction 1
  (`not_idcCond_of_line5`), neither is the query. [The Lean assembly is not written. Each
  piece is a Lean theorem, except "a nonzero polynomial has finitely many roots", which
  is in Mathlib.]

Whether `Δ ≢ 0` is decidable: evaluate `Δ` exactly at `2n + 1` points. D12's certificate at
`ε = 1/1000` is a single such point, so by B7.1 it already proves separation for all
small `ε`.

### B7.2 Leading order in case D (note 1)

**Fact (a): without noise, A's conditional is 1 in case D**, that is, `R_A(0) = 0`
[argued; checked exactly on all 1 253 chains examined].
1. Case D means `P_B(δ′) = 0` for this chain. By the contrapositive of
   `prob_delta_ne_zero`, every element `(W_i, τ_i)` of the chain is read by a variable of
   δ′ [proved in Lean].
2. Suppose δ′ holds on a unit of `A`. Then every variable of δ′ takes its name. This is the
   collapse `named_of_holds`, applied to δ′ with the names of the joint [argued: the proof
   of `named_of_holds` with δ′ in place of the query; not written in Lean].
3. So every element is read with its name, and its success bit is `1` [proved in Lean:
   `sg_of_named`].
4. So the joint holds on that unit [proved in Lean: `holds_of_sg`].

Hence `N_A(0) = D_A(0) = a`, and `a > 0` [proved in Lean: `prob_model0_true_ge`].

**Lemma B7.2** [proved, given (a)]. Let `k = ord_B(δ′)`, the order of `D_B`.
* `k ≥ 1`, since `D_B(0) = 0`; and `k ≤ n`, since `D_B(ε) > 0` for `ε > 0`.
* `N_B ≤ D_B` term by term (`P^S(γ′ ∧ δ′) ≤ P^S(δ′)`), so `ord N_B ≥ k`. With
  `d_k = Σ_{|S|=k} P_B^S(δ′) > 0` and `n_k = Σ_{|S|=k} P_B^S(γ′ ∧ δ′)`:

      N_B(ε) / D_B(ε) → n_k / d_k   as ε → 0.

  **The leading orders are equal, or `N_B`'s is larger** (then `n_k = 0`), and the limit
  is the ratio of the `ε^k` coefficients. This is the point of note 1.
* `Δ = a (d_k − n_k) ε^k + O(ε^(k+1))`, with
  `d_k − n_k = Σ_{|S|=k} P_B^S(δ′ ∧ ¬γ′) ≥ 0`.

[checked] On every chain examined: `k = 1` always; (a) holds; `ord N_B ≥ k`; and the
`ε^k` coefficient of `Δ` is `a (d_k − n_k)`.

### B7.3 First order: a single rescue

**Lemma B7.3** [proved, given (a)]. Suppose some set `S` of `k` noisy vertices, with
`k = ord_B(δ′)`, gives a unit of `B` on which δ′ holds and γ′ fails. Then `d_k > n_k`, so
`Δ ≢ 0`, and the query is not identifiable (B7.1).

The certificate is one set `S`, one unit and one choice of noisy response functions. All
the terms of `d_k − n_k` are non-negative, so nothing can cancel.

In the corpus `k = 1`. So the condition says: **one noisy vertex lets δ′ hold in `B`
without γ′.** [checked] 461 of the 942 D-chain queries are decided at first order.

### B7.4 Higher order: an identity, and where cancellation can occur

**Lemma B7.4** [proved, algebra]. Since `D = N + R` in both models,

    Δ = N_A D_B − N_B D_A = N_A R_B − N_B R_A,

a difference of two products of non-negative polynomials. With `ord N_A = 0` by (a), and
`ord` of the zero polynomial taken as `∞`:
* **(i)** if `ord R_B < ord N_B + ord R_A`, then `Δ > 0` near `0`; if
  `ord R_B > ord N_B + ord R_A`, then `Δ < 0` near `0`. In both cases `Δ ≢ 0`. The
  certificate is three orders, each a least number of noisy vertices for an event:
  * `ord R_B`: `B` gets δ′ without γ′;
  * `ord N_B`: `B` gets the joint;
  * `ord R_A`: `A` gets δ′ without γ′.

  This is combinatorial, as in B7.0. B7.3 is the case `ord R_B = k ≤ ord N_B`.
* **(ii)** if the orders are equal, the leading terms are `a·r_B` and `n_B·r_A`, products of
  sums of `P^S` values. They can cancel, and nothing in the construction prevents it.
  When they differ, `Δ ≢ 0`, but the certificate is a numerical inequality.
* **(iii)** if they cancel, `Δ` can still be nonzero at a higher order. Each later
  coefficient mixes terms of both signs.

[checked] On the 942 D-chain queries, the chain that decides is:

| | D-chain queries |
|---|---|
| (i), `ord R_B < ord N_B + ord R_A` | 907 (461 of them first order, B7.3) |
| (ii), equal orders, leading terms differ | 34 |
| (iii), leading terms cancel, `Δ ≢ 0` later | 1 |

No deciding chain has `Δ < 0` near `0`. Where `Δ ≢ 0` but the first-order coefficient
vanishes, `Δ` has order 2 (474 chains) or 3 (7 chains).

**D-open is a true cancellation** [checked]. On every chain of the 139 D-open queries,
`Δ ≡ 0`, the orders are equal, and the leading terms cancel. No chain anywhere has
`R_A = R_B = 0`. So the two conditionals are **equal at every noise level, but not equal
to 1**: in `A` and in `B`, a few noisy vertices break γ′ given δ′ in exactly the same
proportion.

### B7.5 Exactly where the proof fails

1. **Which case-D queries satisfy (i)?** That is three minimal rescue sizes, decidable per
   query. A structural proof would derive (i) from the residual hypotheses. In particular
   it would need the d-connection that line 4's failure provides, from γ′ to each event
   of δ′ [section 3.4; argued]. It would have to show that `B` can be rescued into
   δ′ ∧ ¬γ′ with fewer noisy vertices than it takes to rescue the joint in `B` and break
   γ′ in `A`. **Open.** The D-open queries satisfy the same residual hypotheses and fail
   (i), so the d-connection alone cannot suffice.
2. **Cases (ii) and (iii)** have no positivity argument. They are exactly Meek's
   situation: a polynomial that is nonzero once is nonzero generically. But the one
   nonzero point must be computed. For the 35 corpus queries it is, exactly. In general
   it is not.
3. **What more parameters could do** [argued; not checked]. Lemma N's argument works for
   any fixed noise law and any noise rate per vertex, since the noise does not depend on
   the model. With rates `ε_v` and noise laws `π_v` as parameters, `Δ` becomes a
   polynomial in many variables. If that polynomial is not identically zero, the
   one-parameter curve used here may simply lie in its zero set. So the D-open queries
   might separate with **non-uniform** noise. That would be Meek's argument used
   properly: one nonzero point, found by computation, then genericity. It needs an exact
   computation with non-uniform noise laws, which the port does not have. **Tested at
   v4.421, and refuted: independent noise never separates a D-open query (B8.1). Noise
   correlated through the latents does (B8.2).**
4. **A sign that may matter.** Every deciding chain in (i) has `Δ > 0`: `B`'s conditional
   is below `A`'s near `0`. A proof might use this direction. It is only observed.

**Which residual queries are affected.** For R, nothing changes from B5:
* case J is proved in Lean (B6: 7 138 queries, plus 20 of case D by `caseJ`'s
  middle-vertex form);
* the 942 D-chain queries are proved not identifiable *per query* by B7.1, from an exact
  certificate (907 of them combinatorial, by B7.4 (i));
* the 139 D-open queries are witnessed only by W1, W1+ or W4 (B5.5).

No general proof covers case D.

**The check** (`verification/phase4b_dchain.py`; about 15 minutes in ten parts) [checked].
* For each case-D query, the chains of the joint are taken in the port's order, up to the
  first chain with `Δ ≢ 0`.
* For each chain it computes `N_A`, `D_A`, `N_B`, `D_B` exactly as polynomials, by
  interpolation at `n + 1` noise levels.
* On every chain examined it verifies (a), B7.2 and the leading coefficient. It sorts the
  chains as in B7.4, and compares the query's class with D12's D-chain/D-open split. The
  two agree on all 1 081 queries.
* One pitfall was found and avoided. The response functions of the port's `w3_models` read
  the generator's current chain. A first version built every chain before computing, which
  gave every model the last chain. The script now computes each chain before the next is
  built. D12's own use of `w3_models` is not affected.

## B8: case D-open on paper

Asked by the owner after B7 (v4.421): does noise that is not uniform separate the 139 D-open
queries, where `Δ ≡ 0` on every chain with uniform noise? If not, why not, and does that
point to a counterexample to R? Marks as in section B5. No Lean in this unit. The checks
are in `verification/phase4b_dopen.py`, with output `phase4b_dopen_output.txt`.

### Verdict

| noise added to the chain models | D-open queries that separate |
|---|---|
| a rate per vertex | 0 of 139 |
| a rate and a law per vertex | 0 of 139 |
| the same, at some arguments only | 0 of 139 |
| **correlated between vertices that share a latent of `G`** | **139 of 139** |

* **Why independent noise fails** (B8.1). It is not a symmetry. The chain models read only
  the chain's latents, and independent noise adds no dependence. So the noisy pair lives on
  the smaller graph `H` that keeps only those latents. On `H` the query **is identifiable**,
  so `Δ` must be zero.
* **What separates** (B8.2 to B8.4). Noise that also reads the other latents of `G`. One
  lemma, the joint rescue, then certifies all 139 queries by a combinatorial condition.
* **Nothing contradicts R.** The zeros point to the reason W1, W1+ and W4 were needed: they
  put randomness on every latent of `G`, and the old chain generator W3 did not. With
  correlated noise the chain models alone witness every case-D query of the corpus, and W1,
  W1+ and W4 are not needed there.
* **R is still not proved.** What is missing is now one statement (B8.5).

### B8.1 Why independent noise cannot separate

Let `H` be `G` with only the latents that the chain uses. For a chain at one vertex, `H` has
no latent at all.

**Lemma B8.1** [proved, from Lean theorems and B8.2]. Let the noise at each vertex read only
its observed parents, its own randomness and the chain's latents. If `idcStarA` says YES
for `(γ′, δ′)` on `H`, then `Δ ≡ 0`, as a polynomial in all the noise parameters.

*Proof.*
1. Every response in `A` and `B`, and all the noise, reads only latents of `H`. So the noisy
   `A` and `B` are models on `H`.
2. They agree on P\* (B8.2). P\* is about the observed vertices, so it does not matter
   whether they are seen as models on `G` or on `H`.
3. Let every noise parameter be positive. Then the observed law is positive, and δ′ is
   possible in both models.
4. `idcStarA` is sound for every set of values [proved in Lean: `idcStarA_sound`], so the
   two conditionals are equal: `Δ = 0` at that parameter.
5. This holds on an open set of parameters, and a polynomial that vanishes on an open set
   is zero. ∎

[checked] On all 311 chains of the 139 D-open queries, `idcStarA` (the port) says YES on
`H`: 258 chains at one vertex, 53 through one latent. Independently of the lemma, `Δ` was
evaluated at a random point of each of the three families, and was 0 every time.
* One point is enough to decide, up to a small chance. `Δ` is quadratic in each vertex's
  noise law, and product laws span all laws, so a mixture of two product laws with free
  parameters stands for every law [proved, by polarization, one vertex at a time]. A
  nonzero polynomial vanishes at the random point with a chance of about `10⁻⁴` at most.

**This corrects B7.5, item 3**, which hoped that independent noise with rates and laws per
vertex would separate the D-open queries. It never does.

**It also answers B7.5, item 1, on the corpus.** Which case-D queries are D-chain? Those for
which `idcStarA` still says NO on `H`. That `Δ ≢ 0` implies NO is lemma B8.1. The converse
is [checked] (B8.5).

### B8.2 Correlated noise keeps P\*

**Lemma B8.2** [proved]. Let `M₁`, `M₂` agree on P\*. Give each latent `l` a second
coordinate `e_l`, independent of everything else and with the same law in both models. Let
each observed vertex, depending on its `e_l` and on its own randomness, either keep its own
response or use a noisy one that reads only its observed parents and its `e_l`, by a rule
that is the same in both models. Then the new models agree on P\*.

*Proof.* Fix an intervention `x` and values `t` of the observed vertices. Given the latents,
the vertices are independent. Each vertex `v ∉ X` contributes
`k_v(t_v) · p_v + n_v`, where:
* `k_v` is its own kernel, which reads the first coordinates;
* `p_v` is the probability of keeping it, and `n_v` that of a noisy response `t_v`. Both
  read only the `e_l`.

Expand over the set `S` of noisy vertices. The two groups of coordinates are independent, so

    P*(x, t) = Σ_S E[∏_{v ∉ S} k_v(t_v)] · E[∏_{v ∉ S} p_v · ∏_{v ∈ S} n_v],

with products over vertices outside `X`. The first factor is the P\* of the old model under
`do(x, t_S)`, which is the same in both. The second does not depend on the model. ∎

Independent noise is the case where nothing reads the `e_l`. Noise must not read a latent's
*first* coordinate: then the two groups are not independent, and P\* can change.

### B8.3 Two examples by hand

**The smallest D-open query** [proved, and checked]: `V0 → V1`, `V0 ↔ V2`,
`P(V2 = 0 | V1 = 0, V1_{v0=0} = 0)`. The chain is at `V1`, between its answers to `V0`'s own
name and to `0`. In `A` the two success bits are equal, in `B` opposite.
* *Without `V0 ↔ V2`*, `V2` is independent of everything else. So `P(γ′ | δ′)` is `P(V2 = 0)`
  in every model on `H`: this is why `Δ ≡ 0`.
* *With it*, let the latent, with probability `ε`, set `V0 = 0` and `V2` to a wrong value.

| | quiet, `1 − ε` | rescue, `ε` | `P(γ′ given δ′)` |
|---|---|---|---|
| `A` | both bits `1` with probability `1/2`: δ′ and γ′ hold | the two events of δ′ are one: probability `1/2`, γ′ fails | `1 − ε` |
| `B` | δ′ impossible | the same as in `A` | `0` |

**D12's smallest W4 query** [checked], the one of `Examples/W4Smallest`: `V0 → V1`,
`V0 ↔ V1`, `V0 ↔ V2`, `P(V2 = 0 | V0 = 0, V1_{v0=1} = 0)`. The chain runs through `V0 ↔ V1`.
The same rescue, through `V0 ↔ V2`, gives the same conditionals, `1 − ε` and `0`. So the
latent swap is not needed even here.

### B8.4 The joint rescue

The examples are one lemma. Add to every vertex a fresh value `★`, different from all names
and from junk. At an argument that contains `★`, let the vertex answer uniformly on its
values, independently of everything. Without a rescue `★` never occurs, so nothing changes
in the quiet models. Let `R` be one observed vertex, or several observed children of one
latent, with a response function `h_v` of the observed parents for each `v ∈ R`. Write
`B[h]` for `B` with the responses of `R` replaced by `h`.

**Lemma B8.4** [proved, given fact (a) of B7.2]. Let the query be in case D, with the chain
models `A` and `B`. Suppose some `R` and `h` satisfy

    P_{B[h]}(δ′ ∧ ¬γ′) > 0.        (the rescue condition)

Then the query is not identifiable for some value sets.

*Proof.*
1. With probability `ε`, by a coin in the second coordinate of the latent (or in the vertex's
   own randomness, if `|R| = 1`), all of `R` answers `h`. The new models agree on P\*. For
   `R`'s coin this is B8.2. The answers at `★` use the same argument with `p_v` and `n_v`
   depending on the argument: for fixed `t`, a vertex whose parents contain `★` contributes
   a constant.
2. Each probability is `P_ε(E) = (1 − ε) P(E) + ε P[h](E)`.
3. *In `B`*, `P_B(δ′) = 0` (case D). So the conditional is `r = P_{B[h]}(γ′ | δ′)` for every
   `ε > 0`, and `r < 1` by the rescue condition.
4. *In `A`*, `P_A(γ′ ∧ δ′) = P_A(δ′) > 0` by fact (a). So the conditional tends to `1` as
   `ε → 0`.
5. For small `ε` they differ. Reductions 1 and 2 of B5.1 finish the proof. ∎

The condition is **combinatorial**: one unit of `B[h]` on which δ′ holds and γ′ fails. There
is no cancellation to fear, and no polynomial. It extends B7.3, which is the case of one
noisy vertex.

[checked] With `h_v` either a constant or `v`'s own table with every success bit `1`:

| | queries | one vertex | two vertices sharing a latent | none of these |
|---|---|---|---|---|
| D-open | 139 | 0 | **139** | 0 |
| D-chain | 942 | 926 | 0 | 16 |

* In all 139, some rescue through a latent that **the chain does not use** has `r = 0`. The
  models (`ε = 1/4`, with uniform noise `1/1000` for positivity) pass D12's exact check of
  witnesses: the same P\*, positive, δ′ possible, different conditionals.
* The remaining 16 D-chain queries keep their certificates of B7.
* Fact (a) is [argued] in general. It was checked on every chain used.

So of the corpus's 1 081 case-D queries, 1 065 now have one common combinatorial certificate.

### B8.5 What this says about R

**Conjecture R′** [open]. For a residual query in case D, the chain models of the joint, with
noise correlated through the latents of `G`, separate the conditionals.

*The suspected counterexample to R (section "B11", v4.422) is in case D, so it would refute R′
too.*

R′ implies R for case D [proved, by B8.2 and the reductions of B5.1]. With lemma J it would
prove R, and one family of models would serve every residual query.

**The evidence** [checked]. For every case-D query of the small corpus, every chain, and every
set `E` of bidirected edges between the chain's and `G`'s, noise correlated through `E` was
compared with `idcStarA`'s answer on the graph with the edges `E`:

| `idcStarA` on `E` | separates | `Δ = 0` |
|---|---|---|
| NO | 11 005 | 0 |
| YES | 0 | 471 |

* The zero under "YES, separates" is forced by lemma B8.1 (a test of the script).
* The zero under "NO, `Δ = 0`" is not forced by any theorem. A chain model with enough noise
  has missed no non-identifiable query.
* This is not new evidence for R itself, since the graphs are those of the corpus. It is
  evidence that this one family of models is enough.

**Where a proof would come from** [argued]. A NO of line 4 gives, for each event of δ′, a
d-connecting path from γ′ to it in the twin graph. The rescue condition asks for a dependence
between γ′ and a rescue of δ′, along such a path. In the corpus the path is one latent. The
completeness proof of IDC already builds a channel along a whole path, with colliders, and
proves that it carries a bit (`Idc.lemmaP`, the bit networks of `Idc/PathChannel`). A path
channel used as the rescue's coin is the natural next attempt.

**What is not covered:**
1. **The rescue condition is not derived from the hypotheses.** It is checked per query.
2. **Larger graphs.** A rescue through one latent cannot suffice in general: γ′ and the
   rescued vertex may be linked only through several latents, with a collider in δ′. The
   corpus, with three observed vertices and D9's few with four, hardly tests this. It is
   where a counterexample to R′ would be looked for first.
3. A counterexample to R′ would not be one to R. Another family of models might still
   separate.

## B11: a suspected counterexample to conjecture R

Asked by the owner after the search of B10 stopped (v4.422): record the query as a
**suspected counterexample, under verification**, and verify it. It becomes a finding only
when the owner says so. No repair is proposed here. Marks: **[proved in Lean]**, **[proved]**
(on paper), **[argued]**, **[checked]** (by a script).

### The query

On the chain `V0 → V1 → V2 → V3`, without latents (`chain`) and with `V0 ↔ V3` (`chain03`,
where the search found it):

`P(V3_{v1=0} = 1 | V1_{v0=0} = 0, V2_{v0=0} = 0, V2_{v0=1} = 1)`

### Verdict

| statement | status |
|---|---|
| `idcStarA` says NO, and the query is residual, on both graphs | [proved in Lean] |
| the query is identifiable, for every set of values, on both graphs | [proved in Lean] |
| the published IDC\* says NO | **not confirmed**: it can say YES [checked] |
| this gap in IDC\* is known | nothing found; its cause is well known |

* **If the owner confirms it, R and R′ are false as stated.** Lean has checked the two proofs.
  What a review should look at is the reading: that `gamma`, `delta` and the two graphs in
  `Examples/RCounter.lean` are the query above, and that `Residual` is the residual of section 3.4.
* **It speaks about our algorithm, not about the published one.** The test T1, chosen in G4's
  repair, reads the graph without make-cg's merges. The published line 4 reads the merged
  graph, and there the step that T1 misses is visible (B11.3).
* **What stays**: every Lean theorem. `idcStarA` is sound, and exact outside the residual;
  lemma J and W4 hold. R holds on D12's corpus (three vertices, and D9's queries), where it
  was checked; this query has four vertices and four events.

### B11.1 The query is identifiable

`Examples/RCounter.lean`, for any graph of this shape (`Shape`):
1. On δ, `V1_{v0=0} = 0` and `V2_{v0=0} = 0`. The only parent of `V2` is `V1`, so `V2` answers
   `0` to `V1 = 0`: `V2_{v1=0} = 0`. By composition `V3_{v1=0} = V3_{v2=0}` there, so on δ the
   event γ is `V3_{v2=0} = 1` [proved in Lean: `holds_joint_iff`].
2. That event reads the response function of `V3` and the latents. δ reads those of `V1`
   and `V2`, since its subscripts set `V0`. The two are independent, so
   `P(γ | δ) = P(V3_{v2=0} = 1)` in every model where δ is possible [proved in Lean:
   `prob_joint`, `cond_eq`].
3. The right-hand side is identified from P\*, by the check [proved in Lean:
   `identifiable_chain`, `identifiable_chain03`].
4. It is not vacuous: some model with a positive observed law gives `γ ∧ δ` a positive
   probability [proved in Lean: `possible`].

### B11.2 `idcStarA` says NO

1. S2 keeps γ, lines 1 to 3 do not apply, and the check fails on δ and on `γ ∧ δ` [proved in
   Lean: `Facts`, by `decide +kernel`].
2. Line 4 moves no event of δ [proved in Lean: `test4_V1`, `test4_V2`]. The twin graph has
   three copies of `V2`, with one response node `R2`:
   * `V3_{v1=0} ← V2_{v1=0} ← R2 → V2_{v0=n}` is open, so neither event on `V2` moves;
   * it goes on, through the collider `V2_{v0=1}` that δ observes, as
     `← V1_{v0=1} ← R1 → V1_{v0=0}`, so the event on `V1` does not move.

   `V2_{v1=0}` is not in the conditioning set, although δ fixes its value.
3. So `idcStarA` is `false` and the query is residual [proved in Lean: `idcStarA_chain`,
   `residual_chain`, and the same for `chain03`]. The frozen `idcStar` is `false` too
   [proved in Lean: `idcStar_no`].

**Why `decide` is stuck on `dsepSetB`** (open since M11) is now known [checked]. The equality
test of two nodes of the twin graph compares subscripts, which are functions. For two that
are equal, but not by definition, it returns its answer through a cast along `funext`, where
the kernel stops. The open paths are therefore given by hand (`dsepSetB_false`).

### B11.3 The published IDC\*

`verification/phase4b_rcounter.py` runs line 4 of SP08's Fig. 12 on make-cg's graph, with every
order of picking events, under the readings that Fig. 12 and G4 leave open. The two graphs
give the same result.
1. **make-cg merges `V2_{v1=0}` with `V2_{v0=0}`** [checked]. SP08's Lemma 24 allows it: the
   parent is fixed to `0` in one copy and observed to be `0` in the other.
2. **There are runs that say YES** [checked]. Line 4 moves `V2_{v0=0} = 0` first: it is the
   only parent of `V3` in the merged graph, so it is separated from `V3` when its outgoing
   edges are cut. The query becomes `P(V3_{v1=0, v2=0} = 1 | …)`, the other events move,
   and the value is right in 20 of 20 random models. This is so under **every** reading tried.
3. **Other runs FAIL** [checked]. As printed, if line 4 picks `V1_{v0=0} = 0` first, the
   reason for the merge leaves δ, and line 5 fails. Fig. 12 says "if ∃ y_x", and not which
   one to pick.

   | reading of line 4 | runs that say YES | runs that FAIL |
   |---|---|---|
   | as printed | 2 | 1 |
   | with G4's repair, a merged node keeping its random parent | 6 | 0 |
   | with G4's repair, a merged node keeping its fixed parent | 3 | 2 |

   No run returns a wrong value.
4. So **nothing here shows that the published IDC\* is incomplete** [argued]. Read as "if some
   choice succeeds", it succeeds. Read as "any choice may be taken", the failing run needs
   the events of δ not to be rewritten, or the fixed parent to be kept; the first is the
   part of G4 that D6b already showed.
5. T2, the merged graph with the conditioning set, says YES on this query, as does T2′
   [checked]. T2 is unsound on 4 queries of D12, so it is not a replacement for T1.

The script reads the printed algorithm through our port of make-cg. The R package of T22 was
not run (it was in C7: cfid 0.2.0 says YES on this query, C7.2).

### B11.4 The literature

Searched on 11 December 2026 (six web searches, and the sources below read).
* **The cause is well known**: d-separation is not complete on a graph that represents one
  variable by several nodes.
  * SP07, p. 354, of the parallel worlds graph: "multiple nodes can sometimes correspond to
    the same random variable … These equality constraints among nodes can make the
    d-separation criterion misleading if not used carefully." Its Lemma 2 merges nodes whose
    parents "attain the same value (either by intervention or observation)", which is this
    case exactly. make-cg exists for this reason.
  * Richardson and Robins, "Single World Intervention Graphs: a primer" (2013), p. 2: "d-separation
    is not complete for twin-networks since they include more variables amongst which there
    are deterministic relations." The counterfactual graph is there said to be only
    *conjectured* complete, for independence among events.
  * Shpitser, Richardson and Robins, arXiv 2008.06017, appendix 6.1 (p. 28), gives an example
    and the same remark.
  * Correa and Bareinboim, "Counterfactual Graphical Models: Constraints and Inference", ICML
    2025 (PMLR 267; report R-115), Table 1 (p. 7): twin network "Complete: No".
* **Their ctf-calculus solves the query** [argued]. Rule 1 (consistency) and rule 3 (exclusion)
  turn `V2_{v0=0} = 0` into `V2_{v1=0} = 0`, given `V1_{v0=0} = 0`, then `V3_{v1=0}` into
  `V3_{v2=0}`; rule 2 drops δ. Their Theorem 3.2 claims completeness for conditional
  queries, by way of CLB21's CTFID.
* **Nothing found** on an identifiable query that IDC\* rejects for this reason, nor on an
  implementation that leaves out the merges. G6 has the same shape (the merged reading
  solves it), and its note already says that it may come from G4's repair.

### B11.5 B10 and B9

* **B10** stopped under the owner's rule when its pilot met this query. Its script is committed
  as it was, `verification/phase4b_four.py`. The pilot looked at some 5 700 sampled queries,
  422 of them in case D, and found this one suspect. The workflow
  `four-vertices.yml` that the script's docstring names was **not** made, and the full
  search was not run (it was made in v4.424: section "B10").
* **B9** (R′ by the path channel) was not started.

## B10: the search on four vertices

Asked by the owner (v4.424): run B10's search on the whole four-vertex corpus, and test every
suspect against B11's mechanism. No repair is designed here. Script
`verification/phase4b_four.py`, workflow `.github/workflows/four-vertices.yml` (by hand only).

### What is searched

* **Units.** The 1 567 ADMGs on four observed vertices, up to renaming, and on each the events
  with at most two subscript vertices and labels in {0, 1}. A unit is a graph and an event of
  gamma whose labels are all 0: 16 056 units.
* **Part A, the whole corpus**: every query of two or three events on every unit, up to
  swapping labels; about 13 million queries (by a sample of 30 units). Measured here at about
  2.3 s a unit, some 10 processor-hours: it fits many times over.
* **Part A4, a uniform sample**: every query of four events with gamma one event (the shape of
  B11's query) on the same units, which each shard takes in random order after part A. It does
  **not** fit: units took 3.6 s, 7.4 s, 268 s and more than 5 minutes here, the time going to
  the separation search (0.6 s a case-D query), not to the B11 test. The report says how many
  of the 16 056 units part A4 reached; those are a uniform sample of units, each complete.
* **Part B**, random samples of four or five events, as in the pilot, if time is left.
* **Size of a run.** 20 shards of 300 minutes, on runners that had 4 processors in C3: about 400
  processor-hours. A task running at the budget may take 40 minutes more, so a job ends within
  about 345 minutes, under its limit of 355 and under 6 hours.

### B11's test

For every residual query in case D, whatever separates it [checked by `b11`]:
1. make-cg's merges (SP08, Lemma 24) are run on **every** variable `(v, s)` of `G`, given δ: two
   copies of `v` are merged when each parent is fixed to, or observed by δ (through its class)
   to be, or merged into the same thing. Merged variables are equal in every unit where δ holds,
   in every model on `G` [argued: induction in topological order, as SP08's Lemma 24; this is
   composition and exclusion with the values δ forces].
2. If δ forces the labels of all of gamma's variables, `P(γ | δ)` is 0 or 1. Otherwise gamma's
   events are rewritten with other members of their classes (at most 64 choices), so that
   `γ′ ∧ δ` and `γ ∧ δ` are the same event, and `decide` is run on `(γ′, δ)`; it is tried on
   the query and then on its line-5 pair.
3. A YES is sound, since `idcStarA` is: the query is identifiable.

A suspect so explained is listed as "R, B11". An **R suspect that B11 does not explain** is
listed apart and fails the run, and so does a **clash**: a query that something separates and
that B11 explains, which would mean a bug.

**B11 with gamma** (v4.425, `b11_gamma`), tried when the first test says no. The value that
rewrites gamma may be forced by δ together with gamma's own events. One event `e` of gamma at a
time is rewritten with the merges given δ and the rest of gamma, and the rest is kept in γ′
[argued: on `(γ ∖ e) ∧ δ` the merged variables are equal, by step 1, so `γ′ ∧ δ` and `γ ∧ δ`
are the same event]. If the rest and δ force `e`'s label, γ′ is the rest (or the query has
probability 0). Its rows are listed as "R, B11 with gamma"; a YES on a separated query is a
clash, as before.

### Tests here [checked]

* B11's query: explained on both graphs, by `γ′ = V3_{v0=0} = 1` (equal to γ wherever δ holds).
* D12's 8 219 residual queries, which all have exact witnesses: B11 says no on every one (no
  clash), in 8 seconds.
* A tiny shard (shard 3 of 20, 2 units, budget 60 s, 2 processes, 140 s): parts A, A4 and B ran,
  5 323 A4 queries and 2 800 of part B; no suspect, no clash, no error. The merge passed on it,
  and failed, as it should, on a missing shard and on a made-up unexplained R suspect.
* The workflow itself was not run here: GitHub Actions only.

### The owner's test run, and its two suspects

The owner ran the workflow with 2 shards of 2 units (v4.424's code): 4 units of parts A and A4,
and 68 400 queries of part B. No error, no clash. Five R suspects were explained by B11, all
four-event queries of part B, so B11's query is not a single case. **Two were not**, both in
part B; both are explained by B11 with gamma [argued by hand; `decide` says YES on γ′, checked]:

1. Chain `V0 → V1 → V2 → V3` with `V0 ↔ V3`:
   `P(V0 = 1, V3 = 1 | V2_{v0=1} = 0, V2_{v1=0} = 1)`.
   Gamma's `V0 = 1` gives `V2 = V2_{v0=1}` by consistency, and δ makes it `0`; so `V3 = V3_{v2=0}`
   on γ ∧ δ. With `γ′ = {V0 = 1, V3_{v2=0} = 1}`, γ′ reads `U0`, `U3` and the latent of
   `V0 ↔ V3`, δ reads `U1` and `U2`, so `P(γ | δ) = P(V0 = 1, V3_{v2=0} = 1)`, which is identified.
2. `V0 → V1`, `V0, V1 → V2`, `V2 → V3`, no latents:
   `P(V1_{v0=0} = 1, V3_{v0=0} = 1 | V2_{v0=0,v1=1} = 1, V2_{v1=0} = 0)`.
   Gamma's `V1_{v0=0} = 1` gives `V2_{v0=0} = V2_{v0=0,v1=1}`, and δ makes it `1`; so
   `V3_{v0=0} = V3_{v2=1}` on γ ∧ δ. γ′ = `{V1_{v0=0} = 1, V3_{v2=1} = 1}` reads `U1` and `U3`,
   δ reads `U0` and `U2`, so `P(γ | δ) = P(V1 = 1 | V0 = 0) · P(V3 = 1 | V2 = 1)`.

In both, the event that the merge uses stays in γ′. `b11_gamma` picks other members of the same
classes (`V3_{v0=1}`, `V3_{v0=0,v1=1}`), equal to γ's variable on γ ∧ δ, and `decide` says YES.

Tests of v4.425 [checked]: both suspects are explained by B11 with gamma and tagged so; B11's
query is still explained by the first test; both tests say no on all of D12's 8 219 residual
queries (no clash); a tiny shard and its merge ran without error.

### The full run [reported by the owner]

The owner ran `four-vertices.yml` with v4.425's code (B11's test and B11 with gamma). Every shard
finished without error, and the merge found no clash.

| part | units | queries | case D | R suspects | B11 | B11 with gamma | unexplained | clash | error |
|---|---|---|---|---|---|---|---|---|---|
| A, whole corpus | 16 056 of 16 056 | 12 031 508 | 398 438 | 0 | 0 | 0 | 0 | 0 | 0 |
| A4, uniform sample | 7 897 of 16 056 | 40 060 485 | | 5 404 | 5 404 | 0 | 0 | 0 | 0 |
| B | not reached | | | | | | | | |

* **Part A is complete.** On every query of two or three events on four observed vertices
  (labels in {0, 1}, at most two subscript vertices) conjecture R has **no suspect at all**:
  every residual query of case D has an exact witness.
* **Part A4** reached 7 897 of the 16 056 units, a uniform sample, each unit complete. All 5 404
  R suspects are explained by B11's first test (merges given δ); none needed gamma's own events,
  and none is unexplained.
* **Part B** was not reached: part A4 used the time. The two suspects of the owner's test run,
  which came from part B, are therefore the only ones known that need B11 with gamma.
* What it says [argued]: on this corpus every counterexample to R found is of B11's kind, an
  identifiable query that T1 rejects because it does not merge copies. No residual query was
  found that is identifiable for another reason. R itself stays false as stated (B11).

### Inputs for a second run (v4.428)

Four inputs of `four-vertices.yml`, whose defaults keep the first run's behaviour:
* `part_a` (`yes`/`no`): `no` skips part A, which the first run completed.
* `a4_order` (`forward`/`reverse`): each shard takes its units for part A4 in a fixed random
  order; `reverse` takes the same order from its end. Tasks start in that order, and every task
  that starts either ends and is counted or is given up. So a run reached at most the first
  `units of part A4 + tasks given up` units of its order. Two runs with opposite orders reached
  disjoint sets in a shard when those numbers add up to at most the shard's units.
* `b_share` (percent, 0 to 100): no task of part A or A4 starts in the last `b_share` percent of
  the budget, which goes to part B. Part B now counts its queries by number of events
  (`B queries of k events`), so the report shows whether five-event queries were reached.
* `previous` (a run id, empty by default): the last job downloads that run's shard files and
  checks the rule above in every shard; it fails if the two runs are not shown disjoint, or are
  not comparable (another number of shards or units, or the same order).

Tests here [checked]: shard 3 of 20 with 2 units and the defaults ran parts A, A4 and B as
before (65 of 2 800 part-B queries had five events). The same with `part_a` = no, `a4_order` =
reverse and `b_share` = 50 skipped part A. With `b_share` = 100 no A4 task started. The merge's
check passed on files with 1 + 1 of 2 units, and failed on 2 + 2 of 2 and on two runs with the
same order.

### The second run [reported by the owner]

Run #4 of `four-vertices.yml` (id 49066714807), with v4.428's code: `part_a` = no, `a4_order` =
reverse, `b_share` = 50, `previous` = run #3 (id 48991661967, the first run). The search itself
(`query`, `classify`, both B11 tests) is the first run's: v4.428 changed only the scheduling and
part B's counts [checked: `git diff 7428379 11add36`].

| part | units | queries | five events | B11 | B11 with gamma | unexplained | clash | error |
|---|---|---|---|---|---|---|---|---|
| A | skipped | | | | | | | |
| A4, reverse order | 4 458 | 21.8 M | | | | | | |
| B | | 16.6 M | 398 296 | | | | | |
| all | | | | 3 787 | 115 | **2** | 0 | 0 |

* **Two R suspects are not explained**, the same query up to swapping `V0`'s labels, on
  `V0 → V1 → V2`, `V0, V1, V2 → V3`, `V0 ↔ V2`, `V1 ↔ V3` (pa `[[],[0],[1],[0,1,2]]`, bi
  `[[0,2],[1,3]]`):
  `P(V0 = 0 | V1_{v0=0} = 0, V2_{v0=0} = 0, V3_{v0=1,v1=0} = 0)`. Unit B15 (v4.430) decides
  it: it is **identifiable**, by a mechanism that B11's tests do not cover (section "B15").
* **Where it was found** [checked, by recomputing the orders]: its unit (this graph, γ's
  event `V0 = 0`) is in shard 14, at place 749 of 803 in the forward order of part A4 and 55
  in the reverse one. The first run (forward, about 395 units a shard) could not reach it; the
  second reached it early. The version with `V0 = 1` in γ is not of part A4's form (γ's event
  there has label 0), so it came from part B [argued, from the code].
* **B11 with gamma** now explains 115 suspects (none in the first run): part B reached
  queries with two events in γ, and only those can need it [argued: with one event in γ, the
  rest of γ is empty and the test is B11's first one].
* **Only 19 of the 20 shards are counted**; shard 7 is lost (below). The merge job failed, as
  it should: an unexplained R suspect, a missing shard, and part A4 not shown disjoint.

**Why the disjointness check has no line for shard 7** [checked, from the run's public record].
The job of shard 7 ran 354.3 minutes; the others ran 300 to 310. Its step "Run shard 7" never
ended, and GitHub's annotation reads: "The hosted runner lost communication with the server.
Anything in your workflow that terminates the runner process, starves it for CPU/Memory, or
blocks its network access can cause this error." So no `shard-7.json` was written and no
artifact `four-vertices-shard-7` exists (the other 19 do). `previous` writes one line for each
shard file of the current run, so shard 7 has none; the merge counted 19 files, so it also
reported the missing shard. Why the runner was lost is not in the public record (the job's log
needs a sign-in). The likeliest cause is memory [argued]: a part B task of five events whose
search grew without bound, since the script sets no memory limit; the rule that gives up tasks
40 minutes after the budget did not save the shard, so the runner was already unresponsive.
What is lost: the second run's part A4 units and part B queries of shard 7, and any suspect
among them. The first run's results for shard 7 stand.

**Why shards 15 and 19 may overlap with the first run** [proved, from the code and the job
times]. The check is a bound: a run reached at most `units of part A4 + tasks given up` units
of its order, and it says "MAY OVERLAP" when the two runs' bounds add up to more than the
shard's units (803 in shards 0 to 15, 802 in shards 16 to 19). A task is given up only 40
minutes after the budget, at 340 minutes. No shard of either run got there (first run: 301 to
320 minutes; second run: 300 to 310, shard 7 apart), so no task was given up, and the bound is
exact: the first run took exactly the first `a` units of the order and the second exactly the
last `b`. So the two runs **share exactly `a + b − 803` units in shard 15 and `a + b − 802` in
shard 19** (`a` and `b` are the two numbers on the report's line). Those units were searched
twice with the same code and the same seeds (the witness search is seeded by the query), so
the two results agree; they are counted twice, and nothing is lost or wrong. They are the only
shards where the two runs met. Over both runs, part A4 reached `7 897 + 4 458` units minus those two
overlaps, without shard 7's second run.

### Run #5: decider m was asked for, idcStarA was used (v4.432)

Run #5 of `four-vertices.yml` (id 49122498087, v4.431's code `f68c738`, `decider` = m,
`part_a` = yes, `a4_order` = forward, `b_share` = 30, `mem_mb` = 2500), reported by the owner:
part A complete, part A4 5 519 units, part B 10.6 M queries; 4 320 R suspects explained by B11,
70 by B11 with gamma, 0 unexplained, 0 clash, 0 error, 8 queries out of memory. The report's
first line read `decider: m`.

**What went wrong** [checked here; the runner's Python from the public record]. `DECIDER` is a
module global of `phase4b_four.py`, set by `shard()` in the parent process. The search runs
in a `multiprocessing.Pool`; a worker sees the parent's value only if it is **forked** from
the parent after the assignment. Since November 2026 `ubuntu-latest` is Ubuntu 26.04, whose
`python3` is 3.14 (actions/runner-images, issue 14748 and the image's readme), and Python 3.14's
default start method on Linux is **forkserver**: each worker imports the script afresh, so
`DECIDER` is `'a'` there. Here (Python 3.12) a worker reports `'m'` under fork and `'a'` under
forkserver and spawn. So in run #5 **every query, and both B11 tests, were decided by
`idcStarA`**. Only the parent's report said `m`. The memory cap did work: it is passed to the
workers as an argument of the pool's initializer. This also explains the counts: a row "R, B11"
needs `decide` to answer residual, and `b14-recheck` found `idcStarM` YES on all 9 308 such rows
of runs #3 and #4; so under `idcStarM` rows like these would not have been R suspects at all.

**The fix** (v4.432). The pool's initializer (`init_worker`) now sets the decider in every
worker, whatever the start method. Every task counts the decider its worker ran with
(`tasks run with decider X`), and the merge fails if any task of a shard ran with another
decider than the shard asked for, or if a shard file has no such count (files from before
v4.432). `--start` picks the start method, for tests. Tests here [checked]: shard 3 of 20,
1 unit, budget 60 s, decider m, under `--start` forkserver, spawn and fork: in all three the
same counts (A 466, A4 4 975 and B 2 800 queries) and `tasks run with decider m: 9`. The merge
passes on such a file, and fails on the same file with the count renamed to decider a
(`9 TASKS WITH ANOTHER DECIDER`) and on a file without the count.

**What of run #5 still stands** [argued, from the code: v4.431 changed the search only by the
decider, which the workers did not see, by the memory cap and by emptying caches, which change
no answer; the witness search is seeded by the query, part B by shard and task number]:
* Run #5 is a run **with `idcStarA`**, and as such it is correct, with the memory cap. But it
  repeats earlier runs almost entirely. Part A repeats run #3's part A (0 R suspects again).
  Part A4 forward took each shard's units in the order run #3 took them, and covered units
  run #3 had already searched (the owner's statement), with the same answers. Part B task `j`
  of shard `k` is the same set of queries in runs #4 and #5, so run #5's part B repeats the
  first tasks of run #4's in each shard, except shard 7, whose runner was lost in run #4.
  Run #4's part-B copy of B15's query lay beyond them, or in shard 7.
* **"0 unexplained" is a result about `idcStarA`**: every residual query of case D that run #5
  searched, if nothing separates it, is explained by a B11 test. It says nothing directly about
  R for `idcStarM`. Once `b14-recheck` on run #5 (the owner's) gives YES on all 4 390 rows, it
  says this: on the queries run #5 searched, an `idcStarM`-residual query in case D is separated
  whenever `idcStarA` is residual on it too.
* **Part A under `idcStarM` has not been run.** Neither has any part with `idcStarM`.
* **The 8 queries out of memory** ran out under `idcStarA` (they are listed below).

### Inputs for a run with `idcStarM` (v4.432)

* A short test first (minutes): `shards` 2, `budget` 5, `units` 2, `part_a` yes, `a4_order`
  forward, `b_share` 30, `previous` empty, `decider` m, `mem_mb` 2500. The merge's first line
  must read `decider: m (a = idcStarA, m = idcStarM); tasks whose worker used another decider:
  0`, and each shard file's stats have only `tasks run with decider m`.
* The overnight run: `shards` 20, `budget` 300, `units` 0, `part_a` yes, `a4_order` forward,
  `b_share` 30, `previous` empty, `decider` m, `mem_mb` 2500. The run fails on an unexplained
  R suspect, a clash, an error, a missing shard, or a task with another decider; queries out of
  memory are listed, not failed.

### Run #5's 8 queries out of memory, decided (v4.433)

Decided here one at a time, with `nice -n 19`, by `verification/phase4b_run5_memory.py` (output
`phase4b_run5_memory_output.txt`; the server has 2 processors and 3.9 GB). All eight have five
events, γ one event at `V2` and δ four, so they came from part B [argued: part A has at most
three events, part A4 four]. γ and δ are in the script; the witness column gives W1's two
values of `P(γ | δ)` (a random model against its independent recoupling, noise 1/10).

| # | pa | bi | idcStarM | idcStarA | case | B11, B11 with gamma | witness | noise step at 2 500 MiB |
|---|---|---|---|---|---|---|---|---|
| 1 | `[[],[0],[1],[0,1,2]]` | `[[0,2],[0,3],[1,3]]` | NO, residual | NO, residual | D | no, no | W1, `1662241/21841761` vs `6463088719/13554821433` | out, 146 s |
| 2 | `[[],[0],[1],[0,1,2]]` | `[[0,1],[1,3],[2,3]]` | NO, residual | NO, residual | D | no, no | W1, `342292862/1191388887` vs `1916132617/2721439116` | out, 140 s |
| 3 | `[[],[0],[1],[0,1,2]]` | `[[0,2],[1,3],[2,3]]` | NO, residual | NO, residual | D | no, no | W1, `2143108/9864627` vs `20713500235/26382483339` | out, 138 s |
| 4 | `[[],[0],[1],[0,1,2]]` | `[[0,1],[0,2],[2,3]]` | NO, residual | NO, residual | D | no, no | W1, `260488776/267103097` vs `883976277/1099667819` | out, 131 s |
| 5 | `[[],[0],[0],[0,1,2]]` | `[[0,3],[1,2],[1,3]]` | NO, residual | NO, residual | D | no, no | W1, `14311865/14485543` vs `2681403262/2961646839` | out, 128 s |
| 6 | `[[],[0],[0,1],[0,1,2]]` | `[[0,1],[0,3],[2,3]]` | NO, residual | NO, residual | D | no, no | W1, `7637789/544146019` vs `546029856/3429041555` | separates (independent noise), 148 s |
| 7 | `[[],[0],[0,1],[0,1,2]]` | `[[0,3],[1,2],[1,3]]` | NO, residual | NO, residual | D | no, no | W1, `5744745227/6424627920` vs `108055355935981/186124863787050` | out, 118 s |
| 8 | `[[],[],[0,1],[0,2]]` | `[[0,3],[1,2],[2,3]]` | NO, residual | NO, residual | D | no, no | W1, `4213/5912` vs `219705951/290005724` | out, 144 s |

* **`idcStarM` says NO on all eight** (residual), as `idcStarA` does: M rewrites no event and
  drops none, and the line-5 pair is the query itself [checked].
* **None is identifiable** [checked]: D12's witness search (`find_witness`) on the line-5 pair
  finds a W1 witness for each one in under 10 s and under 45 MiB: two models with the same P\*,
  a positive observed law, δ possible in both, and different values of `P(γ | δ)`, all in exact
  arithmetic. So they are not suspects for R, under either procedure, and no B11 or B15
  explanation is needed (both B11 tests say no, as they must on a query that is not
  identifiable).
* **Where the memory went** [checked]: in the search's order (rescues, then noise, then D12's
  witness search) the step that runs out is the **noise step** (`noise_kind`: generic noise,
  independent and then correlated, with up to 99 values a coordinate on the chain models).
  Alone at 2 500 MiB it runs out on seven of the eight after 120 to 150 s. On query 6 it
  separates by independent noise just under the cap (about 2 470 MiB, 148 s). A worker of the run
  also holds its caches, so query 6 too ran out there. The joint rescues of query 1 took
  642 s and 79 MiB and found none (80 chains).
* **Query 1 by hand** [checked with the oracle's `verify_pair`, ε = 1/10: 1 against 0]. γ = `V2_{v1=0} = 0` and δ's event `V2_{v1=1} = 1` ask for the
  joint response of `V2` to `V1` at two values, which no interventional distribution sees. Take
  `V0`, `V1` uniform, `V3 = (1 − V0) ⊕ N3` with `P(N3 = 1) = ε`, and `V2` either `V1` or `1 − V1`
  with probability ½ each (model A), or a fair coin that ignores `V1` (model B). Both models
  have the same, positive, interventional distributions. δ holds exactly when `V0 = 1`,
  `N3 = 0` and `V2_{v1=1} = 1`, so `P(γ | δ)` is 1 in A and 0 in B.
* **For later runs** (proposed, not done): the search could catch a `MemoryError` in the noise
  step and go on to D12's witness search, which is cheap on all eight. Such queries would then
  be decided in the run instead of listed as out of memory.

### Run #6, the first run with `idcStarM` [reported by the owner] (v4.434)

Run #6 of `four-vertices.yml` with the inputs of "Inputs for a run with `idcStarM` (v4.432)"
(`decider` m, `part_a` yes, `a4_order` forward, `b_share` 30, `mem_mb` 2500). The merge's
count: **all 45 962 tasks ran with decider m**, so this time the workers searched with
`idcStarM` (the defect of run #5 is fixed).

| part | units | queries | of them | R suspects (any row) | clash | error | out of memory |
|---|---|---|---|---|---|---|---|
| A, whole corpus | 16 056 of 16 056 | 12 031 508 | 398 438 in case D | 0 | 0 | 0 | 0 |
| A4, forward | 5 370 | 27 155 380 | | 0 | 0 | 0 | 0 |
| B | | 9 814 400 | 236 062 with five events | 0 | 0 | 0 | 6 |
| all | | 49 001 288 | | **0** | **0** | **0** | 6 |

* **No R suspect of any kind**: no row "R, B11", "R, B11 with gamma" or unexplained. Every
  residual query of `idcStarM` that the run decided was separated by an exact witness. Under
  `idcStarA`, run #3 found 5 404 R suspects in part A4 (all B11's kind) in the same forward order
  over 7 897 units; the 5 370 units of run #6 are the first of them in each shard [argued:
  forward takes each shard's units in the same seeded order]. There `idcStarM` says YES where
  `idcStarA` was residual, or the query would be an R suspect again.
* **No clash**: no query got a YES and a witness. A YES there would contradict
  `idcStarM_sound`.
* **6 queries out of memory**, all with five events, so from part B [argued: part A has at
  most three events, part A4 four]. Five are among run #5's eight,
  decided in v4.433 (owner's statement). The sixth is new, query 9 of
  `verification/phase4b_run5_memory.py`, decided below.

**Query 9**, on `V0 → V1 → V2`, `V0, V1, V2 → V3`, `V0 ↔ V3`, `V1 ↔ V2`, `V2 ↔ V3`
(pa `[[],[0],[1],[0,1,2]]`, bi `[[0,3],[1,2],[2,3]]`): γ = `V2_{v0=0} = 1`, δ = `V2 = 1`,
`V3_{v0=0} = 1`, `V3_{v0=0,v1=1} = 1`, `V3_{v0=1,v2=0} = 0`. Decided as the eight were
(`--only 9 --noise 2500`, output `phase4b_memory_query9_output.txt`) [checked]:
* `idcStarM` NO, residual, as `idcStarA`; M changes nothing, and the line-5 pair is the query;
  case D; B11 no, B11 with gamma no;
* D12's witness search finds a verified W1 witness in under a second, `P(γ | δ)` =
  `318889739/621345609` against `231521947/359046747` (a random model against its independent
  recoupling, noise 1/10): **not identifiable**, so not a suspect for R;
* the noise step alone runs out at 2 500 MiB after 128 s, as on seven of the eight.

## B13: the general lemma behind B11, in Lean

Asked by the owner (v4.427): B11's mechanism as one theorem, in four layers, with B11's query
and B10's two hand-checked suspects as corollaries. No repair of IDC\* is designed here.
Files `PearlDoCalculus/Ctf/Merge.lean` (324 lines) and `PearlDoCalculus/Examples/MergeRewrite.lean`
(206 lines); the estimate was about 450. Everything here is **[proved in Lean]**, with no
`sorry` and no new axiom.

### (a) The rewrite

`Merged G E v s t` is an inductive derivation that the copies `v_s` and `v_t` are merged given
the evidence `E`, a list of events. Its rules:
* `set`: `s` and `t` set `v` to the same label;
* `obs`: `E` contains `v_s = n`, and `t` sets `v` to `n`;
* `parents`: neither `s` nor `t` sets `v`, and every parent `p` of `v` has `p_s` and `p_t`
  merged (a latent root that neither sets is merged by this rule, with no premise);
* `symm` and `trans`.

So a parent may be set in one copy and observed in the other, through its class, which is
make-cg's condition in SP08's Lemma 24. Copies whose subscripts differ only on vertices that
are not ancestors are merged by `parents` too, since only the ancestors are visited.
`Merged.refl` is derived.

`Rewrite G E γ γ'` holds when γ' is γ with the subscript of each event replaced by a merged one,
on the same vertex and with the same value. The evidence must be events of δ or events of γ that
γ' keeps unchanged (the hypothesis `hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ')`); this covers B11's
first test (`E = δ`) and B11 with gamma (`E` = δ and the events of gamma it uses).

The rewrite is a derivation, not a function: Lean checks a given γ' and its merges, it does not
search for them. The search stays in `verification/phase4b_four.py`.

### (b) Soundness of the merges

`Merged.eval_eq`: if `E` holds in a unit `r`, merged copies have the same potential response in
`r`, for every interpretation of the labels and every model. By induction on the derivation:
`set` and `obs` are consistency (`eval_of_some` and the event of `E`); `parents` is the
recursion of `eval` (`eval_of_none`), one response function applied to equal arguments, which
is composition. So `γ ∧ δ` and `γ' ∧ δ` hold on the same units (`Rewrite.holds_append_iff`).

### (c) Independence

`readsAt G s v` is the set of response functions the event `v_s = n` reads: the ancestors of `v`
in `G_{S̄}` (`ancCut`) that `s` does not set; `SQuery.reads` is the union over a query. A query
depends only on them (`dependsOn_holds`, from `eval_eq_of_agree`). If γ' and δ read disjoint
sets, `P(γ' ∧ δ) = P(γ') P(δ)` in every model (`prob_append_of_disjoint`, from
`pr_and_of_disjoint`), so `P(γ | δ) = P(γ')` wherever δ is possible (`cond_eq_of_rewrite`).
The sets are computed, so `decide` checks disjointness on a given graph.

### (d) Identifiability

* `idcAll_of_rewrite`: if `P(γ' | δ)` is identifiable for every set of values, so is
  `P(γ | δ)`. The labels of γ' must be labels of the query (`hL`); `labelsAt_of_rewrite`
  reduces this to the labels of the new subscripts.
* `idcAll_of_rewrite_idcStarA`: the same when `idcStarA` says YES on `(γ', δ)`.
* `idcAll_of_rewrite_indep` and `idcAll_of_rewrite_check`: with (c), if `P(γ')` is
  identifiable, for instance when the check says YES on γ'.

### The corollaries

| query | graph | evidence | γ′ | proved |
|---|---|---|---|---|
| B11's query | any graph of `RCounter.Shape`; `chain`, `chain03` | δ | `V3_{v2=0} = 1` | `identifiable`, `identifiable_chain`, `identifiable_chain03` |
| suspect 1 of B10 | `chain03` | `V0 = 1` and δ | `V0 = 1, V3_{v2=0} = 1` | `identifiable_s1` |
| suspect 2 of B10 | `med3` | `V1_{v0=0} = 1` and δ | `V1_{v0=0} = 1, V3_{v2=1} = 1` | `identifiable_s2` |

In each, γ′ and δ read disjoint response functions and the check says YES on γ′ (both by
`decide +kernel`), so `P(γ | δ) = P(γ′)`, identified for every set of values. For B11's query
this reproves `RCounter.identifiable` from the general lemma; `RCounter` itself is unchanged.
That `idcStarA` says NO on the two suspects is B10's computation, not proved in Lean.

## B15: the suspect of B10's second run, decided

Asked by the owner (v4.430): decide exactly the query that neither of B11's tests explains in
B10's second run; (a) if it is identifiable, give the argument, how it differs from B11's
mechanism, and a Lean proof, and stop at once; (b) if not, a witness. **It is (a).** Step (b)
was not taken. Files `PearlDoCalculus/Ctf/MergeDelta.lean` (141 lines),
`PearlDoCalculus/Examples/DeltaSplit.lean` (197 lines), `verification/phase4b_b15.py` (output
`phase4b_b15_output.txt`). Marks: **[proved in Lean]**, **[proved]** (on paper), **[argued]**,
**[checked]** (by a script).

### The query

On `g15`: `V0 → V1 → V2`, `V0, V1, V2 → V3`, `V0 ↔ V2` (latent `L`), `V1 ↔ V3` (latent `M`),
for `(a, b) = (0, 1)` and `(1, 0)` (the two suspects, one query up to swapping `V0`'s labels):

`P(V0 = a | V1_{v0=a} = 0, V2_{v0=a} = 0, V3_{v0=b,v1=0} = 0)`

### Verdict

| statement | status |
|---|---|
| `decide` (idcStarA's port) says NO, residual, case D; nothing separates; both B11 tests say no | [checked] |
| the query is identifiable, for every set of values, both label versions | [proved in Lean] |
| `P(γ \| δ) = P(V0 = a) P(V2 = 0 \| V0 = a, V1 = 0) / Σ_v P(V0 = v) P(V2 = 0 \| V0 = v, V1 = 0)` | [proved] on paper; [checked] exactly in 196 models |
| `decide` says YES once one event of δ is rewritten by the merges | [checked] |
| the published IDC\* says YES | **no**, under all eight readings of B11.3; only under a ninth convention [checked, with our port] |

* **This is a second mechanism**, in the sense of the owner's question: B11's tests, and
  B13's lemma, rewrite γ and need all of δ to drop out. Here γ (`V0 = a`, an event on a root)
  has nothing to rewrite; the merges rewrite **δ**, and only a part of δ drops out.
* **Its root is B11's**: our test T1 reads the twin graph without make-cg's merges. With one
  event of δ moved to a merged copy, `decide` says YES (B15.3).
* **The published IDC\* fails on it** with our port, under every reading that B11.3 tried,
  where on B11's query some runs said YES. This is the new fact that matters before anything
  is sent (B15.4).
* **What stays**: every Lean theorem; `idcStarA` is sound. R and R′ were already false as
  stated (B11).

### B15.1 The argument

Write `f_v` for the response function of `V_v`: `f0(U0, L)`, `f1(v0, U1, M)`, `f2(v1, U2, L)`,
`f3(v0, v1, v2, U3, M)` [proved; the Lean steps are named]:
1. **Merge in δ, V3's event.** On δ, `V1_{v0=a} = 0`, so `V2_{v0=a} = f2(0, ·)`; and
   `V2_{v0=b,v1=0} = f2(0, ·)` too, since `V2`'s only observed parent is `V1`. So
   `V2_{v0=b,v1=0} = V2_{v0=a} = 0` on δ, and `V3_{v0=b,v1=0} = V3_{v0=b,v1=0,v2=0}`: δ becomes
   δ₁ (`merged_v3`, the rule `obs` of B13's `Merged`, with evidence `V1_{v0=a} = 0` and
   `V2_{v0=a} = 0`).
2. **Merge in δ, V2's event.** Given `V1_{v0=a} = 0`, `V2_{v0=a} = V2_{v1=0}`: δ₁ becomes
   `δ₂ = {V1_{v0=a} = 0, V2_{v1=0} = 0, V3_{v0=b,v1=0,v2=0} = 0}` (`merged_v2`). In both
   rewrites the evidence is made of events that δ and its rewrite both keep, so the event is
   the same (`Rewrite.holds_iff_of_kept`, `holds_delta15`).
3. **The split.** δ₂ is `δa ∧ δb` with `δa = {V2_{v1=0} = 0}`, reading `f2` and `L`, and
   `δb = {V1_{v0=a} = 0, V3_{v0=b,v1=0,v2=0} = 0}`, reading `f1`, `f3` and `M`. γ reads `f0` and
   `L`. So `γ ∧ δa` and `δb` read disjoint response functions (by `decide +kernel`), and
   `P(γ ∧ δ) = P(γ ∧ δa) P(δb)`, `P(δ) = P(δa) P(δb)`: wherever δ is possible,
   `P(γ | δ) = P(γ | δa) = P(V0 = a | V2_{v1=0} = 0)` (`cond_eq_of_split`). The factor
   `P(δb)`, a cross-world event on `V1 ↔ V3` (`V1` under `v0 = a`, `V3` under `v0 = b`),
   cancels; the proof never needs its value.
4. **Line 5.** The check says YES on `γ ∧ δa` and on `δa` (by `decide +kernel`), so
   `P(γ | δa)` is identifiable (`cond_of_check`), and so is `P(γ | δ)`
   (`idcAll_of_split_check`; `identifiable_01`, `identifiable_10`). By back-door adjustment on
   `V0` this is the formula of the verdict [proved on paper; checked exactly, (4) below].

It is not vacuous [checked]: in 196 random models with a positive observed law, δ is possible
and `P(γ | δ)` equals the formula exactly (`phase4b_b15.py`, part 4; value sets of 2 and 3).

The general lemmas are in `Ctf/MergeDelta` [proved in Lean, standard axioms only]:
* (e) `Rewrite.holds_iff_of_kept`: B13's `Rewrite`, applied to δ, keeps the event δ when its
  evidence lies in δ and in the rewrite;
* (f) `cond_eq_of_split`: if δ is the event `δa ∧ δb` and `γ ∧ δa` and `δb` read disjoint
  response functions, `P(γ | δ) = P(γ | δa)`;
* (g) `idcCond_of_split`, `idcAll_of_split`, `idcAll_of_split_check`.

### B15.2 How it differs from B11

| | B11 (and B13) | B15 |
|---|---|---|
| what the merges rewrite | γ | δ |
| what drops out | all of δ | a part `δb` of δ |
| the result | `P(γ \| δ) = P(γ′)` | `P(γ \| δ) = P(γ \| δa)` |
| evidence for the merges | δ, and events of γ kept in γ′ | events of δ kept in the rewrite |
| B11's tests | YES | no: γ has nothing to rewrite |

B13's (c) is the case `δa = []` of (f), after a rewrite of γ. The two can combine (rewrite both,
then split); no query seen so far needs that.

### B15.3 What `decide` sees [checked]

`phase4b_b15.py`, parts 1 and 2, on both label versions:
* on the query: NO, residual, case D (`('D', 2, True)`); nothing separates (rescues, noise,
  correlated noise, W1, W1+, W3, W4), and both B11 tests return nothing;
* on `(γ, δ₁)`, only V3's event rewritten: **YES** (line 5 on `(γ, δa)`): line 4 of
  `idcStarA` then moves `V3_{v0=b,v1=0,v2=0}` and `V1_{v0=a}` itself;
* on `(γ, δ₂)` and on `(γ, δa)`: YES.

So a test that also rewrites the events of δ by the merges given δ would explain it. None is
designed here.

### B15.4 The published IDC\* [checked, with our port]

`phase4b_b15.py`, part 3, with B11.3's machinery (`phase4b_rcounter.py`: our port of make-cg
and of Fig. 12's line 4, every order of picking events, 20 random exact models):
1. **make-cg merges `V2_{v0=b,v1=0}` with `V2_{v0=a}`**, the merge of step 1, and also, from γ's
   own event `V0 = a`, `V1_{v0=a}` with `V1` and `V2_{v0=a}` with `V2`.
2. **Every run FAILS under B11.3's eight readings** (printed or repaired line 4, the random or
   the fixed parent kept). On B11's query, some runs said YES; here none does.
3. **A ninth convention**, that a fixed node is a constant (no edge out of it carries
   dependence; SP08 does not say), gives one run that says YES with the right value: G4's
   repair, the fixed parent kept, V3's event moved first, then V1's. With the same convention
   and the half repair (conditioning, no new subscripts), the same order returns **wrong**
   values (in 28 of 40 and 26 of 40 evaluations), which is G4's known defect (D6b).
4. Why [argued]: γ's `V0 = a` merges the classes that δ observes with `V1` and `V2` of the
   actual world, which are next to γ's node (`V0 → V1`, `V0 ↔ V2`). Kept with its random parent,
   `V1`'s class is a child of γ's node, so its event never moves; kept with its fixed parent,
   that constant node is shared by `V2`'s class and by `V3_{v0=b,v1=0}`, and read as a node it
   keeps V3's event connected to γ. Only when it is read as a constant does V3's event move.

**Revisited in C7 (v4.436): the conclusion of this paragraph is withdrawn** (C7.4); cfid 0.2.0
says YES on this query. As first written:

So, **if our port reads Fig. 12 right, the published IDC\* is incomplete on this query**: it
says FAIL on a query that is identifiable, under every reading of B11.3. That is stronger than
B11, where the published algorithm could succeed. The caveats of B11.3 stand: the port of
make-cg is ours, the readings are ours, and the R package of T22 was not run. No source was
searched for this case.

### B15.5 Why B10 did not explain it

* **B11's tests** rewrite only γ (`b11`: γ by the merges given δ; `b11_gamma`: one event of γ,
  with the rest of γ as evidence). γ is `V0 = a`, whose class holds only `V0`'s copies under
  subscripts that do not touch it, so no rewrite helps; δ is never rewritten [checked: both
  return nothing].
* **Nothing separates it**, since it is identifiable [proved in Lean]: every witness search
  must fail.
* **The first run did not meet it**: four events (not in part A), its unit at place 749 of 803
  in shard 14's forward order of part A4 (not reached), and no part B (B10, "The second run").

### What was not done

No witness search (step (b)), since the query is identifiable. (The NO is proved in Lean in C7,
`Examples/IdcStarANo`.) No proof in Lean that
`idcStarA` says NO on it (B10's computation and part 1 of `phase4b_b15.py`), as in B13. No new
test in `phase4b_four.py`, and no repair of IDC\*. Stopped for the owner.

## B14: the repair, `idcStarM`

Asked by the owner (v4.431): repair `idcStarA` where both known failures come from, make-cg's
merges, which T1 ignores (B11 and B13: the merges given δ rewrite γ; B15: they rewrite δ, and a
part of δ splits off). Before line 4, and every time line 4 is tried again, apply the sound
merges of `Ctf/Merge` to γ and δ, drop the part of δ that reads no response function of γ or
of the rest of δ (`Ctf/MergeDelta`), then run T1 as before. Files
`PearlDoCalculus/Ctf/IdcMerged.lean` (491 lines; estimated at about 400 before writing, the limit 800),
`verification/phase4b_b14.py` (the port and its tests, output `phase4b_b14_output.txt`),
`.github/workflows/b14-recheck.yml`, and changes to `verification/phase4b_four.py` and
`four-vertices.yml`. Marks: **[proved in Lean]**, **[argued]** (on paper), **[checked]** (by a
script).

### Verdict

| statement | status |
|---|---|
| `idcStarM` is sound: a YES means `P(γ \| δ)` is identifiable, for every set of values (`idcStarM_sound`, `idcStarM_sound_exo`) | [proved in Lean] |
| the Python port of `idcStarM` agrees with Lean's `#eval` on the six known suspects and a sample of D12 | [checked] |
| on D12's 38 817 queries `idcStarM` gives `idcStarA`'s class every time: no YES lost, no new YES, no clash | [checked] |
| B11's query (both graphs), B10's two test-run suspects and B15's suspect (both label versions) get YES, with the right value in random models | [checked] |
| every R suspect of B10's two runs gets YES | **not run here**: the lists are in the runs' artifacts; `b14-recheck.yml` runs it |
| the step M does not depend on the order of the events, except when the evidence is contradictory | [argued], and [checked] on D12, B14.3 |
| a sample of B10's part A4 on chain graphs: 4 R suspects, all YES under `idcStarM` | [checked] |
| `idcStarM` is exact outside its residual: a NO whose line-5 pair is not residual and whose joint is not `zeroQ` means `P(γ \| δ)` is not identifiable for some sets of values (`idcStarM_exact`, `idcStarM_exact_exo`; v4.434, B14.8) | [proved in Lean] |
| conjecture R_M, `idcStarM` is complete (v4.434, B14.9) | open; no counterexample in B10's run #6 |

* **What is new is one step, M, not a new test.** Line 4 is still T1 on the twin graph without
  merges; M moves the events of γ and δ to merged copies first, where T1 and the split see what
  the merges know. Line 5 is unchanged.
* **What stays**: `idcStarA` and every theorem about it. `idcStarM` is a new definition; since
  v4.434 it is proved exact outside its residual too (B14.8).

### B14.1 The algorithm

```
idcStarM(γ, δ):                                      Lean: idcStarMN, fuel δ.length
  1  if zeroQ(δ):        YES                          as idcStarA
  2  γ′ := S2(γ, δ)                                   as idcStarA (dropImplied)
  3  if zeroQ(γ′ ∧ δ):   YES;   if γ′ = ∅: YES        as idcStarA
  M  (γ″, δ″) := mergeStep(γ′, δ)                     new
  4  if an event e of δ″ passes test4 on (γ″, δ″):    T1, as idcStarA
        move it (step4) and go to 1
  5  return ctfCheck(γ″ ∧ δ″) && ctfCheck(δ″)        as idcStarA (line5A)
```

**M.1 The merges** (`nodeW`, `forcedW`, `mergedN`) [defined in Lean]. Given evidence `E`, a list
of events, and fuel `n`, for a vertex `w` and two subscripts `s`, `t`:
* the node of `w_s` equals that of `w_t` (`nodeW`) when neither subscript sets `w` and every
  parent `p` of `w` in the latent DAG (latents included) has `p_s` and `p_t` merged at fuel
  `n − 1`;
* `w_s` is **forced** to the label `c` (`forcedW`) when `s` sets `w` to `c`, or else when the
  first event `w_{s′} = c` of `E` that does not set `w` has a node equal to `w_s`'s;
* `w_s` and `w_t` are **merged** (`mergedN`) when both are forced to one label, or their nodes
  are equal. At fuel 0 nothing is merged. The fuel used is `|V|`, latents included.

This is a congruence closure computed by recursion on the parents, the hash-consing form of
make-cg's merges (SP08, Lemma 24) and of B10's `merged_classes`: give `w_s` the **key**
`const c` when it is forced to `c`, and `node(w, keys of its parents under s)` otherwise. Then
[argued]:
* forcing depends only on the node, since `nodeW` compares nodes, so the key is well defined;
* at a fuel at least the height of `w` plus one, `mergedN` is exactly equality of keys, so it
  is reflexive, symmetric and transitive. With fuel `|V|` that holds at every vertex, since a
  path has at most `|V| − 1` edges.

Soundness does not need any of this. **A true answer of `mergedN` is a derivation of B13's
`Merged`** (`mergedN_sound`) [proved in Lean]:
* a forced copy `w_s` is merged with any copy that sets `w` to `c`, by the rule `set`, or by
  `parents` and `obs` through the event `w_{s′} = c` and `trans`;
* two copies forced to one label meet at a copy that sets `w` to it (`trans`, `symm`);
* equal nodes are the rule `parents`.

So merged copies are equal on every unit where `E` holds (`Merged.eval_eq`).

**M.2 The rewrite of one event** (`rwSub`, `rwAtom`) [defined in Lean]. For an event `v_s = x`
that does not set `v`:
1. at every **observed strict ancestor** `w` of `v` in `G` with the incoming edges of `s`'s
   vertices cut (`ancCut`), that `s` does not set, put the label the merges force on `w_s`,
   if there is one;
2. minimize the result for `v`, as the check does (`minimize`).

The event becomes `v_t = x` only if `mergedN` says that `v_s` and `v_t` are merged (a check
that keeps the proof short); otherwise it stays. So the rewrite is always a merged copy
(`rwAtom_spec`) [proved in Lean]. The check never fails on a copy built this way [argued]: at
each parent the two copies are either forced to the same label, or both unset with merged
parents. This is the **largest** rewrite the merges allow: every value they know on the way to
`v` is set, so the event reads as few response functions as possible. B11's γ (`V3_{v1=0}`)
becomes `V3_{v2=0}`, and B15's δ events become `V2_{v1=0}` and `V3_{v0=b,v1=0,v2=0}`, as by
hand.

**M.3 In turn** (`rwSeq`) [defined in Lean]. The events of a list are rewritten one at a time,
left to right. The evidence for an event is a fixed list, the events already rewritten and
the events still to do (all but the event itself):
* δ first, with no fixed list: **δ is rewritten by the merges given δ**;
* then γ, with the rewritten δ fixed: **γ is rewritten by the merges given δ and the other
  events of γ**, which stay in γ″ (as rewritten copies of themselves).

Each step is B15's (e) for one event: the evidence is in the list before and after, so the
list is the same event (`holds_rwAtom`, from `Rewrite.holds_iff_of_kept`). By induction, δ″
and δ hold on the same units, and so do `γ″ ∧ δ″` and `γ ∧ δ` (`holds_rwSeq`) [proved in
Lean]. The labels of the new subscripts are labels of the query, and they set no latent
[proved in Lean].

**M.4 The split** (`readsClos`, `linkedA`) [defined in Lean]. Starting from the response
functions γ″ reads (`SQuery.reads`, B13), add those of every event of δ″ that shares one with
the set, `|δ″|` times. The events of δ″ that read the final set are **linked** to γ″ (`δa`),
the others are not (`δb`). If `γ″ ∧ δa` and `δb` read disjoint sets (checked by the
algorithm, again to keep the proof short), δ″ becomes `δa`; otherwise it stays.

* **The check always passes** [argued]: after `|δ″|` rounds the set is closed (each round
  that changes it adds an event), so an event outside it shares nothing with it.
* **`δa` is the least possible** [argued]: any split `δ″ = δa′ ∧ δb′` with `γ″ ∧ δa′` and
  `δb′` reading disjoint sets has `δa′ ⊇ δa`, since every event linked to γ″ by a chain must
  be on γ″'s side. So the rule is canonical.
* **It keeps the conditional**: `P(γ″ ∧ δ″) = P(γ″ ∧ δa) P(δb)` and `P(δ″) = P(δa) P(δb)`, so
  `P(γ″ | δ″) = P(γ″ | δa)` wherever δ is possible (B15's `cond_eq_of_split`), and `δa` is
  then possible too [proved in Lean].

**M is a step that keeps the conditional** (`ratioStep_mergeStep`: the rewrite, then the split,
as `RatioStep`s of `Ctf/CondExact`) [proved in Lean].

### B14.2 Termination and size

Every function terminates by its definition [proved, by Lean's acceptance of the definitions]:
`mergedN` by its fuel, `rwSeq` on the list, `readsClos` on its count, `idcStarMN` on its fuel
`δ.length`. M never adds an event to δ (the rewrite keeps the length, the split filters), and
every move of line 4 removes at least one, so `δ.length` rounds suffice, as for `idcStarA`
[argued]; soundness does not use it. Without memoization `mergedN` can take time exponential
in the height of the graph (at each level two forced tests that scan `E`, and one test per
parent). On four observed vertices that is small; the Python port memoizes, which gives the
same answers.

### B14.3 Order independence [argued]

* **Of the merges.** By M.1, at full fuel `mergedN` is equality of keys, and the label forced
  on a node is that of the first event of `E` with that node. If `E` has no two events with the
  same node and different labels, the forced labels depend on `E` only as a set of nodes and
  labels, and an event of `E` replaced by a merged copy of itself (as `rwSeq` does to the
  events already rewritten) has the same node and label. So every event's rewrite is the same
  whatever the order of the events in the list and whatever has been rewritten before.
* **The exception**: if `E` has two events with the same node and different labels, `E` holds
  on no unit of any model (they are merged copies with different values), so δ, or `γ ∧ δ`
  when the conflict needs γ's events, is impossible in every model. Which of the two `forcedW`
  sees first can then depend on the order; every answer is still sound, since soundness holds
  for every order.
* **Checked**: where M runs (δ and `γ ∧ δ` not `zeroQ`), on all 31 278 such queries of D12, the
  known suspects and the rechecked lists, M on the events in the given order, reversed and
  shuffled gives the same sets of events. Applied to all of D12 regardless of lines 1–3, it
  differed on 104 queries, all with δ `zeroQ` (for example `V0 = 0` and `V0 = 1` in δ): the
  exception above, which line 1 answers before M runs.
* **Of the split**: `δa` is the least set (M.4), so it does not depend on the order.
* **Line 4** still moves the first event that passes, as `idcStarA` does; D12's order test
  (four random orders of S2 and S4 per query) is about that, and is not repeated here.

### B14.4 Soundness [proved in Lean]

`idcStarMN_sound`, `idcStarM_sound`, as `idcStarAN_sound`: lines 1–3 by `sound_prefix`, M by
`ratioStep_mergeStep`, line 4 by `ratioStep_step4`, each carried back by
`RatioStep.idcCond_back`, and line 5 by `cond_of_check`. On every latent DAG,
`idcStarM_sound_exo` runs it on `exo G U`, as `idcStarA_sound_exo`. No `sorry`, no new axiom.
The proof uses B13's `Merged`, `Rewrite`, `Rewrite.holds_iff_of_kept` (B15's (e)),
`SQuery.reads` and B15's `cond_eq_of_split`; from `idcStarA`, `sound_prefix`, `line5A` and the
steps of its soundness proof.

### B14.5 The tests [checked]

`verification/phase4b_b14.py` ports `idcStarM` line by line (its `run`, with `merge` off, is
C1's port of `idcStarA`, asserted on the whole corpus).

| test | result |
|---|---|
| D12, 38 817 queries: `idcStarA` YES 13 656, L1 16 779, L2 163, residual 8 219 | `idcStarM` the same, query by query: 0 YES lost, 0 new YES, 0 clash |
| D12: queries where M rewrote an event, or dropped events of δ, in some round | 4 548 rewrote, 3 632 dropped |
| D12: M on the events in the given, reversed and shuffled order, where M runs (δ and `γ ∧ δ` not `zeroQ`) | the same sets on all 31 278; the other 7 539 skipped |
| B11's query (chain, chain03), B10's test-run suspects 1 and 2, B15's suspect (two label versions) | 6 of 6 YES (residual under `idcStarA`); the value through the line-5 pair equals `P(γ \| δ)` in every random binary model where δ is possible |
| B10's part A4 (with `idcStarA`, as run) on the first 2 units of a fixed random sample of the units whose graph has the chain `V0 → V1 → V2 → V3` (12 922 queries) | 4 R suspects, all explained by B11; all 4 YES under `idcStarM`, the value right in random models |
| Lean's `idcStarM` (`#eval`) against the port: the six known suspects, and two queries of D12 per corpus and class of the port (at most five Lean vertices) | 18 of 22 agree (the six known suspects YES in Lean too, 8 to 232 s), 0 disagree, 4 timeouts at 1 200 s; about 3 hours of Lean, cached in `phase4b_b14_lean.txt` |

* A local sample of B10's part A4 had no R suspect in 7 units of the whole corpus (12 s to
  4 minutes each here), so the sample is taken from graphs with the chain that both mechanisms
  need; 8 units ran, the first 2 gave the 4 suspects (recorded with `--units 2`).
* **No new YES on D12 is what D12 predicts**: every NO there is exact (L1 and L2 by theorems,
  every residual query by a verified witness), so a new YES would be a clash. M rewrites
  events on D12 and drops parts of δ (row 2) without changing any answer.
* **The suspect lists of B10's two runs** (5 404, 3 787 and 115 R suspects explained by B11's
  tests, and B15's two) are in the runs' artifacts, which need a sign-in to download; they
  could not be fetched here. `phase4b_b14.py recheck DIR` decides every R suspect in a
  directory of shard files with `idcStarM` and fails unless each gets YES (the value is
  checked in random models for the first 200). `.github/workflows/b14-recheck.yml` (by hand,
  input `runs`, the run ids; by default the first and the second run) downloads the shard files
  and runs it, one job per run. Tested here on a shard file made of the six known suspects (all
  YES) and on one that adds a residual query of D12 as an `R` row (it fails, as it should). The
  workflow itself runs only on GitHub Actions.

### B14.6 What `idcStarM` does not claim

* **Exactness outside its residual** was not proved in v4.431; it is since v4.434 (B14.8), with
  one more hypothesis than for `idcStarA`.
* **R for `idcStarM`** (every residual query of `idcStarM` is not identifiable) is open:
  conjecture R_M, B14.9.
* **The published IDC\*** is not changed or compared further: `idcStarM` keeps T1 on the twin
  graph and adds only rewrites that hold on every unit where the evidence holds.

### B14.7 The search with `idcStarM`

`verification/phase4b_four.py` takes `--decider m` (search and B11 tests with `idcStarM`;
default `a`, `idcStarA` as before), and `four-vertices.yml` the input `decider` (default `a`).
**The memory cap**: each worker process gets an address-space limit (`--mem-mb`, input
`mem_mb`, default 2 500 MiB; 4 workers on a runner with 16 GB). A query that runs out raises
`MemoryError`; it is caught per query, the worker's caches are emptied, the query is listed as
`memory` (not searched) and counted, and the search goes on. Before each part B task the
cache of deciders (`phase4b_dopen.DEC`, whose memos grew without bound over a shard's part B)
is emptied. B10's "The second run" argued that shard 7 was lost to memory; whether it was one
query growing without bound or the deciders' caches growing over hours is not known, and
neither can now exhaust the runner [argued: each worker is capped, and the caps add up to
10 GB of the runner's 16]. Tests here [checked]:
* shard 3 of 20, 2 units, `--decider m`: parts A, A4 and B ran (617, 5 323 and 800 queries, as
  v4.424's test for A and A4); no suspect, clash, error or query out of memory; the merge
  reports the decider and passes;
* the same with the default decider: the same counts for parts A and A4;
* 1 unit with a cap of 160 MiB: no query ran out (the search's own needs are small);
* one query run under a cap 300 MiB above the process's size, with an allocation of 10 GB
  added: it is listed as `memory`, counted, and the next query runs normally.

The workflows themselves run only on GitHub Actions.

**Defect, found after run #5 (v4.432)**: on Python 3.14 (Ubuntu 26.04, now `ubuntu-latest`)
the workers are not forked, and with this version's code they searched with `idcStarA` whatever
`decider` said; the memory cap did reach them. See B10, "Run #5". The inputs below are
superseded by B10's "Inputs for a run with `idcStarM` (v4.432)".

**Inputs for an overnight run** (proposed; the owner starts it):
* `four-vertices.yml`: `shards` 20, `budget` 300, `units` 0, `part_a` yes (the whole corpus of
  two and three events again, now decided by `idcStarM`; about 10 processor-hours), `a4_order`
  forward, `b_share` 30, `previous` empty, `decider` m, `mem_mb` 2500. The run fails on an R
  suspect that neither B11 test explains, a clash, an error or a missing shard; queries out of
  memory are listed, not failed.
* `b14-recheck.yml`: `runs` = `48991661967 49066714807` (the default), at any time; it fails
  unless every R suspect of the two runs gets YES.

### B14.8 Exactness outside the residual, and check C5 (v4.434)

**The theorem** [proved in Lean, `Ctf/IdcMerged`, 90 lines; estimated at about 90, the limit
400]. `line5PairMN`, `line5PairM`: the pair that line 5 of `idcStarM` receives, after M.
`idcStarMN_exact`, `idcStarM_exact`: if `idcStarM` says NO, the line-5 pair is not residual and
its joint `γ″ ∧ δ″` is not `zeroQ`, then `P(γ | δ)` is not identifiable for some sets of values;
`idcStarM_exact_exo` on every latent DAG. The proof is `idcStarAN_exact`'s, with M in the chain of
steps: S2, M and line 4 are `RatioStep`s, Lemma T (`idcCond_iff_of_step`) carries
non-identifiability back along their composition (it needs only δ not `zeroQ`, which line 1
gives), and line 5 is exact outside the residual by `not_idcAll_line5` (L1, L2).

**Why the extra hypothesis.** "M only adds YES answers" is right for the answers, but line 3
(`zeroQ` of the joint, YES) runs before M, not after it, and M can move an event of γ onto a
copy that δ sets to another label. For `idcStarA` the joint at line 5 is the one line 3 has just
checked, so `idcStarA_exact` needs no such hypothesis; for `idcStarM` it is the joint after M.
* A residual pair satisfies the hypothesis (`ctfCheck` is `zeroQ || def6`, and a residual pair
  fails `ctfCheck` on its joint), and so does an L1 pair (`ctfCheck` of δ″ passes, which does not
  need it). Only an **L2 pair with a `zeroQ` joint** is left out: there `idcStarM` says NO while
  `P(γ | δ) = 0` wherever δ is possible, so the query **is** identifiable (lines 1–3's
  `idcCond_of_zeroQ_joint`, carried back), and `idcStarM` would be incomplete on it.
* Whether that case occurs is not known. On D12 it does not [checked: of the 38 817 queries,
  `idcStarM`'s port says NO on 25 161 (L1 16 779, L2 163, residual 8 219), and on none of them is
  the joint at line 5 `zeroQ`; 36 s]. A fix, if wanted, is to run line 3 again after M (a YES
  is then sound by `idcCond_of_zeroQ_joint`); this unit does not change `idcStarM`.

**Check C5: complete since v4.445.** All 38 817 queries agree, 0 disagree, 0 timeout, 0 skipped,
0 error (last run 50541979145; the result and its scope: C10.5). On D12 line 4 moves no event
after M, so C5 never exercises `idcStarM`'s second round. The rest of this section is as written at
v4.434, before the first run.

The check (`.github/workflows/lean-cross-m.yml`, by hand only). Like C3 for
`idcStarA`: Lean's `idcStarM` (`#eval`) on every query of D12 against its port
(`phase4b_b14.run`), the class of a NO read from `line5PairM`.
`verification/phase4b_cross_full.py` takes `--decider m` (default a, C3 as before); each shard
file records its decider, and the merge reports "C5" and fails on shard files of different
deciders, besides a disagreement, an error or a missing shard. Tests here [checked]: shard 0
of 60 with `--limit 4` (2 YES, 2 L1, all agree, 16 Lean seconds); two residual queries and one
L2 by `--only` (`d9-15-3`, `d9-51-3`, `s-128`; all agree, 286 s); C3's own path on shard 1 of 60
with `--limit 2` (agree); the merge of a C3 and a C5 shard file fails. The workflow itself runs
only on GitHub Actions. `idcStarM` is slower in Lean than `idcStarA` (B14.5: 8 to 232 s on the
known suspects, 4 timeouts at 1 200 s), so expect more timeouts than C3's 122, and reruns.

**Inputs** (the same as C3's):
* a short test: `parts` 3, `part` 0, `shards` 2, `limit` 5, `timeout` 600, `budget` 240, `rerun`
  empty. It should report C5 OK, 10 queries, no disagreement or error;
* the corpus: three runs, `parts` 3, `part` 0, 1 and 2, `shards` 20, `limit` 0, `timeout` 600,
  `budget` 240, `rerun` empty;
* then the timeouts and skips: `rerun` = the three run ids (spaces between), `shards` 20,
  `rerun_timeout` 3600, `rerun_budget` 330; since v4.435 the reruns that follow start
  themselves (check C6, B14.10).

### B14.9 Conjecture R_M (v4.434)

**Conjecture R_M** (`idcStarM` is complete). For every latent DAG with roots `U` and every
query with `(γ ++ δ).Observed U`: if `idcStarM G U γ δ = false`, then `P(γ | δ)` is not
identifiable for some sets of values (`∃ β, ¬ CtfIdentifiableCond G U β γ δ`).

By `idcStarM_exact` (B14.8) R_M is equivalent to two statements about the line-5 pair after M:
* **(R_M.1)** every NO whose line-5 pair is residual is not identifiable for some sets of values
  (R with `idcStarM` in place of `idcStarA`);
* **(R_M.2)** no NO has an L2 line-5 pair with a `zeroQ` joint, since such a query is
  identifiable.

R itself (for `idcStarA`) is false (B11, B15); R_M is the statement that the merges are all it
was missing.

**What the searches support** [checked, or reported by the owner where marked]:
* **Four observed vertices, labels in {0, 1}, at most two subscript vertices** (B10's units):
  - every query of two or three events, on the whole corpus: 12 031 508 queries, 398 438 in
    case D, **no residual query left unseparated** (run #6, owner);
  - every query of four events with γ one event, on 5 370 of the 16 056 units: 27 155 380
    queries, none left (run #6, owner); these are the first units of run #3's order, where
    `idcStarA` had B11's suspects;
  - 9 814 400 random queries of four and five events (236 062 with five): none left (run #6,
    owner); six queries the run could not search for lack of memory are each not identifiable,
    by a verified witness (v4.433 and B10, "Run #6").
* **D12's corpus**, 38 817 queries on small latent DAGs (B1): `idcStarM`'s class equals
  `idcStarA`'s on every query and every NO there is exact, so R_M holds on D12 [checked]; and no
  NO has a `zeroQ` joint at line 5 (R_M.2 on D12, B14.8) [checked].
* **Every known counterexample to R** gets YES from `idcStarM`: B11's query, B10's test-run
  suspects, B15's suspect (B14.5) [checked]; the 9 308 R rows of runs #3 and #4 (the
  owner's run of `b14-recheck.yml`, recorded in B10, "Run #5").
* A witness of non-identifiability with binary values is enough for R_M (it asks for one set of
  values), so binary labels in the models are no limit; the limit is in the queries searched.

**What they do not support**:
* **Anything beyond four observed vertices.** Graphs with five observed vertices, or with
  latents that are not of the form `↔`, were not searched with `idcStarM` (D12 has small
  latent DAGs, but D12 found nothing even for `idcStarA`, whose failures need B10's sizes).
* **Labels beyond {0, 1} in the events**, subscripts on three or more vertices, and four-event
  queries with γ of two events, or more than five events: not searched.
* **Part A4 is a sample** (5 370 of 16 056 units, in a fixed seeded order) and **part B is
  random**: no statement about every four- or five-event query.
* **R_M.2 on B10's corpus**: the search looks only at residual queries; it reads L1 and L2 NOs
  as exact, so an L2 NO with a `zeroQ` joint after M would not have been noticed there. It was
  checked on D12 only.
* **No proof.** R_M.1 has the same gap as R (B5, B7, B8: case D, conjecture R′); the merges
  remove B11's and B15's counterexamples, not the gap in the proof.
* **The searches use the port.** That Lean's `idcStarM` agrees with it is checked on all of D12
  (C5, complete since v4.445, C10.5), but not on B10's four-vertex queries, apart from the known
  suspects of B14.5; and on D12 never in a second round.

### B14.10 Check C6: the chained reruns (v4.435; retired at v4.445)

**Retired.** The chain stopped at run #14 with 13 752 queries left; C10 replaced it and settled
them (C10.5). Do not start it again. What to do with the workflows: C10.6. The text below is the
record of v4.435.

**C5's first three runs** (started by the owner on 15 December, ended 16 December, all jobs
green; report artifacts `lean-cross-m-report` kept until 15 March 2027):

| run | id | covers |
|---|---|---|
| #1 | 49592011556 | the short test (2 shards) |
| #2 | 49594782039 | part 0 (shards 0 to 19) |
| #3 | 49595033405 | part 1 (shards 20 to 39) |
| #4 | 49595107877 | part 2 (shards 40 to 59) |

Part 2 alone has 5 627 agree, 0 disagree, 1 068 timeouts and 6 242 skipped (owner's figures).
`idcStarM` is about twice as slow in Lean as `idcStarA`, so the timeouts and skips need several
reruns at growing timeouts. C4 needed one rerun started by hand per round; C6 makes the reruns
start one another.

**The chain** (`lean-cross-m.yml`, job `chain`, after the merge):
* A run that ends with queries still timed out or skipped starts the next rerun of the same
  workflow (`workflow_dispatch` through the REST API, with the run's own `GITHUB_TOKEN` and
  `actions: write` in that job only), on the same branch. It passes every earlier run id and
  its own as `rerun`, and the same `shards`, `limit` and `rerun_budget`.
* The per-query timeout goes one step up the ladder 3 600, 7 200, 9 000 s each round, and
  stays at the cap 9 000 s (a first run at 600 s is followed by 3 600 s).
* Input `rounds` (default 8): the most reruns in the chain from here, this one included if it
  is a rerun; each round passes one less. 0 starts no chain.
* The chain stops when nothing is left, when a rerun settles nothing new, when no round is
  left, or on any disagreement, error, failed job or missing shard (the merge's exit status
  and its new outputs `left`, `settled`, `bad`).
* One chain at a time: every rerun, and every first run with `parts` 1, is in the concurrency
  group `lean-cross-m-chain` (not cancelled in progress), so a started round waits for the
  one before it. A run started by hand into the group while a chain runs waits too, and
  replaces a round that is waiting (GitHub keeps one waiting run per group).
* Never from elsewhere: the job runs only for event `workflow_dispatch`, attempt 1 (a
  "Re-run jobs" starts no round), and checks that the workflow file is `lean-cross-m.yml`. A
  first run starts a chain only if it covers the whole corpus (`parts` 1); runs of one part of
  several leave that to one rerun of all parts. Each earlier id is checked to be a finished run
  of `lean-cross-m.yml` before its report is downloaded (now by `gh run download`, so up to 40
  ids; C4's limit was 5).
* Each merge reports the totals over the whole chain (all earlier runs and this one), as C3's
  reruns did, and the job `chain` writes its decision as an annotation ("C6 chain").

The decision is `next_round` in `verification/phase4b_cross_full.py` (command `next`); the
merge's `--state` writes `left`, `settled` and `bad`.

**Tests.** Here [checked]: `next_round` on every way of stopping and on the ladder; a made-up
chain of a first run and two rounds through `pending` and `merge --state` (totals over the
three, `left` 1, `settled` 1), and with one disagreement (`bad` 1, exit 1).
On GitHub [checked], on a branch `c6-test` with a temporary starter workflow (not in `main`),
16 December, each step read from the runs' annotations:
* chain A, a first run with `parts` 1, `shards` 2, `limit` 2, `budget` 0, `rounds` 2: run
  49833663845 skipped its 4 queries and started 49834824419 (rerun of its id, 3 600 s, rounds 2),
  which settled all 4 (agree) and stopped: "nothing is left: the chain is complete";
* chain B, a rerun of 49833663845 with `shards` 1, `limit` 1, `rounds` 2: 49836469089 settled 1
  of 4 and started 49837414282 (rerun of both ids, 7 200 s, rounds 1), which settled 1 more,
  reported the totals over the chain (2 agree, 2 skipped) and stopped: "2 queries are left,
  but no round is left". Each round waited for the one before it (concurrency group).

**Starting the chain for C5** (the owner): Actions, "Lean cross-check of idcStarM, full
corpus", "Run workflow" on `main`, with `rerun` = `49594782039 49595033405 49595107877`,
`shards` 20, `limit` 0, `rerun_timeout` 3600, `rerun_budget` 330, `rounds` 8 (`parts`,
`part`, `timeout`, `budget` are not used by a rerun). Each round takes up to about 6 hours.
The last round's merge holds the totals over all runs. If 8 rounds end with queries left, start
one more rerun with every id of the chain: the last round's `rerun` input and its own id.

## C7: cfid on the IDC\* findings

Asked by the owner (v4.436): run an independent implementation of ID\* and IDC\*, the R package
cfid (Tikka; CRAN), on B11's query, B10's two test-run suspects, B15's query and a sample of
B10's R suspects; prove in Lean that `idcStarA` says NO on B15's query and on the two suspects.
After the first answers (below), the owner's decision: cfid's NO on the two suspects is not a
disagreement with Lean's results but **evidence that IDC\* as cfid implements it is
incomplete**; record it as a finding under verification, trace its cause in cfid's code, and
revisit what we said about the printed IDC\*. Marks as in B11.

**Estimate, made before the work**: Lean about 250 to 300 lines (one lemma for the path to a
NO, four instances, RCounter's `test4_false`); the cfid workflow about 350 lines. Actual: Lean
419 lines (`Examples/IdcStarANo`; the walks became four general lemmas, since a walk built on
a concrete graph makes Lean compute the twin graph while elaborating); Python 340, R 70 and 60,
the workflow 100.

### C7.1 cfid and the translation

* **cfid 0.2.0** (CRAN, 26 November 2026; pure R, no dependencies), the source tarball with
  sha256 `661a2f15037393abcb997580637ed53fd16c409c5ed4df95958c5d86dd6e64fc`. Its NEWS for
  0.2.0 lists fixes to ID\* and IDC\* "that could result in non-identifiable conditional
  counterfactual queries being reported as identifiable and vice versa", and a new line 4.
  `identifiable(g, gamma, delta, data = "interventions")`: identification from P\*, as ours.
* **The translation** (`verification/phase4b_cfid.py`, `graph_str`, `cf_str`): vertex `i` is the
  variable `Vi`; an edge `p → v` is `Vp -> Vv`, a bidirected edge `Va <-> Vb`, a vertex without
  edges is named alone. The event `(v, sub, x)`, `V{v}` under `do(sub)` equal to the label `x`,
  is `cf("Vv", x, c(Vw = l, …))`. cfid's values are levels: two variables with the same name and
  level have the same value, as our labels do. In the binary models of the checks a label is
  its value.
* **Here** [checked]: cfid installed from that tarball in Docker's `r-base` image (R 4.6.2). On
  GitHub: `cfid.yml` (C7.6).

### C7.2 What cfid answers on the six named queries [checked]

`verification/phase4b_cfid_output.txt` (`prepare`, `phase4b_cfid.R`, `evaluate`, here). A formula
is evaluated exactly in random binary models (`phase4_checks.SCM`), its summation variables
bound by cfid's levels, against `P(γ | δ)` computed directly in the model.

| query | cfid 0.2.0 | its formula, against `P(γ \| δ)` | Lean |
|---|---|---|---|
| B11, `chain` | identifiable | `P_{v2}(v3')`: equal in 7 of 7 models | identifiable (`RCounter`) |
| B11, `chain03` | identifiable | `P_{v2}(v3')`: equal in 10 of 10 | identifiable (`RCounter`) |
| B10 test run, suspect 1 | **not identifiable** | | identifiable (`MergeRewrite.identifiable_s1`) |
| B10 test run, suspect 2 | **not identifiable** | | identifiable (`MergeRewrite.identifiable_s2`) |
| B15, `(a, b) = (0, 1)` | identifiable | `P_{v1}(v0 \| v2)`: equal in 18 of 18 | identifiable (`DeltaSplit.identifiable_01`) |
| B15, `(a, b) = (1, 0)` | identifiable | `P_{v1}(v0' \| v2)`: equal in 19 of 19 | identifiable (`DeltaSplit.identifiable_10`) |

**Finding under verification: cfid 0.2.0 says NO on two identifiable queries.** Suspect 1,
`P(V0 = 1, V3 = 1 | V2_{v0=1} = 0, V2_{v1=0} = 1)` on `chain03`, and suspect 2,
`P(V1_{v0=0} = 1, V3_{v0=0} = 1 | V2_{v0=0,v1=1} = 1, V2_{v1=0} = 0)` on `med3`. Lean proves
both identifiable, for every set of values. What was ruled out [checked]: the vertex names
(the same answers with `A` to `D`), the order of γ and of δ, and `data = "both"`. Given Lean's
rewritten γ′ (`V3_{v2=0}`, `V3_{v2=1}`), cfid says YES, with `P_{c}(a', d')` and
`P_{a}(b') P_{c'}(d')`, Lean's values; and these equal `P(γ | δ)` exactly in 20 of 20 and 25 of 25
random models where δ is possible. It becomes a finding only when the owner says so; it is a
statement about cfid's implementation of IDC\*, not about the printed algorithm (C7.4).

These are the two queries that needed "B11 with gamma" (B10): γ's own event is what forces the
merge.

### C7.3 Where cfid accepts and rejects [checked, in cfid's own code]

`verification/phase4b_cfid_trace.R` (output `phase4b_cfid_trace_output.txt`) prints, with R's
`trace()` at the exit of cfid's internal functions `idc_star`, `id_star`, `make_cg` and `dsep`,
what each received and returned; nothing of cfid is copied or changed. cfid's `idc_star`
(`R/algorithms.R`), as the trace shows it:
1. **The denominator** is ID\* on the **original** δ.
2. **Line 4** reads a graph **merged given δ only**: make-cg on γ's variables *without their
   values* and δ, with `union_parents = TRUE` (a merged vertex keeps the parents of all its
   copies). The test for an event of δ is d-separation from γ's vertices, given the fixed
   vertices and the rest of δ, without the edges out of the event's vertex (G4's conditioning).
   A move adds the subscript to the descendants of the event's vertex, in γ and in δ (G4's
   subscripts), on the original events. The source's comment: "Line 4 uses a counterfactual
   graph where vertices are merged based on the values in delta only. Otherwise the graph
   could imply independencies that hold only for the specific values of gamma."
3. **Line 5**: if no event moves, ID\* on γ′ ∧ δ′, merged given **γ and δ**, as the numerator;
   the answer is YES only if numerator and denominator are both identified.
4. **No cancellation**: no step drops a part of δ that is independent of γ (B15's split).

On the queries:
* **B11** (both graphs): given δ, `V2_{v0=0}` is merged with `V2_{v1=0}` (B11's merge), so in
  line 4's graph `V1_{v0=0}` is separated from `V3_{v1=0}` by the merged `V2`, which δ observes:
  it moves; then `V2_{v1=0}`, then `V2_{v0=1}`; ID\* on `V3_{v1=0,v2=0} = 1` gives `P_{v2}(v3')`.
  So **cfid merges given δ** in line 4, which our T1 does not; that is B11's mechanism.
* **B15**: line 4's graph, merged given δ, moves `V1_{v0=a}` (separated from `V0` given the rest
  of δ and the fixed vertices), then `V3_{v0=b,v1=0}`; `V2_{v0=a,v1=0}` stays, and line 5 gives
  `P_{v1}(v0, v2) / P_{v1}(v2)`. The moves remove the part of δ that B15's split cancels.
* **Suspect 1**: the merge that matters, `V1` with `V1_{v0=1}` and so `V2` with `V2_{v0=1}`, needs
  γ's `V0 = 1`; line 4's graph, merged given δ only, does not have it, and neither event of δ is
  separated from `V0, V3`. Line 5: the numerator (merged given γ and δ) has the c-component
  `{V2, V2_{v1=0}}`, whose copies need `V1` at two values, so ID\* fails; the denominator
  `P(V2_{v0=1} = 0, V2_{v1=0} = 1)` is the joint response of `V2` and fails too. **cfid does
  not merge given γ in line 4, by design, and has no step that cancels δ**; `idcStarM` does both
  (its M rewrites γ given δ and the rest of γ, then splits δ).
* **Suspect 2**: the same, with γ's `V1_{v0=0} = 1`.

### C7.4 Our claims about the printed IDC\*, revisited

`verification/phase4b_cfid.py readings` (output `phase4b_cfid_readings_output.txt`) runs our port
of Fig. 12 (B11.3's machinery; line 4 on make-cg of **γ ∧ δ**, as printed) under the sixteen
readings, every order, on the six queries [checked]. "all YES" means every order says YES with
the right value; "kY/mF" counts the orders.

| const | cond | subst | keep | B11 (both graphs) | suspect 1 | suspect 2 | B15 (both versions) |
|---|---|---|---|---|---|---|---|
| 0 | 0 | 0 | fixed | 2Y/1F | all YES | all FAIL | all FAIL |
| 0 | 0 | 0 | random | 2Y/1F | all FAIL | all FAIL | all FAIL |
| 0 | 0 | 1 | fixed | 2Y/1F | all YES | all FAIL | all FAIL |
| 0 | 0 | 1 | random | all YES | all FAIL | all FAIL | all FAIL |
| 0 | 1 | 0 | fixed | 3Y/2F | all YES | all FAIL | all FAIL |
| 0 | 1 | 0 | random | 3Y/2F | all FAIL | all FAIL | all FAIL |
| 0 | 1 | 1 | fixed | 3Y/2F | all YES | all FAIL | all FAIL |
| 0 | 1 | 1 | random | all YES | all FAIL | all FAIL | all FAIL |
| 1 | 0 | 0 | fixed | 2Y/1F | all YES | all YES | all FAIL |
| 1 | 0 | 0 | random | 2Y/1F | all FAIL | all FAIL | all FAIL |
| 1 | 0 | 1 | fixed | 2Y/1F | all YES | all YES | all FAIL |
| 1 | 0 | 1 | random | all YES | all FAIL | all FAIL | all FAIL |
| 1 | 1 | 0 | fixed | 3Y/2F | all YES | all YES | 1 FAIL, 1 WRONG |
| 1 | 1 | 0 | random | 3Y/2F | all FAIL | all FAIL | all FAIL |
| 1 | 1 | 1 | fixed | 3Y/2F | all YES | all YES | 1Y/1F |
| 1 | 1 | 1 | random | all YES | all FAIL | all FAIL | all FAIL |
| cfid 0.2.0 | | | | YES | NO | NO | YES |

**What still stands:**
* **B11.3** in full [checked again]: under every reading some run says YES on B11's query, and
  none returns a wrong value. cfid says YES on it too.
* **B15.4.1 to B15.4.3** as statements about our port [checked again]: make-cg merges
  `V2_{v0=b,v1=0}` with `V2_{v0=a}`; under each of B11.3's eight readings (`const` 0) every run
  FAILS on B15's query; with fixed nodes as constants one run (G4's repair, fixed parent kept,
  V3's event first) says YES and the half repair returns wrong values.
* **G4 and D6b**: the half repair (conditioning without subscripts) returns wrong values on B15's
  query (the row `1 1 0 fixed`), as before.

**What is withdrawn:**
* **B15.4's conclusion**, "if our port reads Fig. 12 right, the published IDC\* is incomplete on
  this query", and B15's "it says FAIL on a query that is identifiable, under every reading of
  B11.3". Two readings accept B15's query: ours with fixed nodes as constants (one order, as
  B15.4.3 already said), and cfid's line 4 on a graph merged given δ only, with the parents of
  all merged copies (a reading we had not tried; SP08's line 4 reads make-cg of γ ∧ δ). Read as
  "some choice of `y_x` succeeds", the printed algorithm accepts B15's query under the first.
  What stands is narrower: **under each of B11.3's eight readings, every run fails on B15's
  query.**
* **No query of ours shows the printed IDC\* incomplete under every reading.** The reading
  `const 1, cond 1, subst 1, keep fixed` has a run with the right value on all six queries
  [checked]. Each of the six is rejected under some readings, and cfid rejects suspects 1 and 2.

**What is new:** cfid 0.2.0, an independent implementation of IDC\*, says NO on two identifiable
queries (C7.2), for a cause found in its code (C7.3). The printed algorithm, under our port's
readings with the fixed parent kept, says YES on suspect 1 (8 readings) and suspect 2 (4
readings), which cfid's line 4 cannot see because it merges given δ only. Whether cfid's reading
or the printed one is the intended IDC\* is not decided here.

### C7.5 `idcStarA` says NO on the three queries [proved in Lean]

`Examples/IdcStarANo` (419 lines). All four (suspect 1, suspect 2, B15 in both label versions)
take the same path (`idcStarA_false_of_stuck`, `residual_of_stuck`): S2 keeps γ
(`dropImplied_one`, `dropImplied_two`), lines 1 and 3 do not apply, line 4 moves no event, and
the check fails on δ and on `γ ∧ δ`. Each event of δ stays by an open walk in the twin graph,
from a general lemma: a fork at a response node (`test4_fork`; both suspects, all events),
a fork at a latent (`test4_lat`; B15's `V2_{v0=a}`), a latent and a copy edge
(`test4_lat_copy`; `V3_{v0=b,v1=0}`), and the walk through the collider `V3_{v0=b,v1=0}`, which δ
observes (`test4_collider`; `V1_{v0=a}`). The facts about copies and the checks are computed by
`decide +kernel` (`facts1`, `facts2`, `facts15_01`, `facts15_10`). Results: `idcStarA_s1`,
`residual_s1`, `idcStarA_s2`, `residual_s2`, `idcStarA_01`, `idcStarA_10`, `residual_01`,
`residual_10`; standard axioms only. So, with `MergeRewrite` and `DeltaSplit`, each is a
counterexample to R proved in Lean, as B11's query is.

### C7.6 The workflow and the sample

`.github/workflows/cfid.yml`, by hand only (no Lean). It downloads the shard files of the given
runs of `four-vertices.yml` (default runs #3 48991661967, #4 49066714807 and #5 49122498087:
5 404 + 3 904 + 4 390 = 13 698 R rows; run #5 repeats much of runs #3 and #4, so the distinct
queries are fewer, and the report gives both counts), installs R (`r-base-core`) and cfid
0.2.0 from CRAN (sha256 checked), and runs:
1. `phase4b_cfid.py prepare`: the six named queries and a sample of 20 distinct R suspects
   (rows "R", "R, B11", "R, B11 with gamma"), drawn with `random.Random(20261216)` from the
   distinct queries sorted; each decided again by the port's `idcStarA` and `idcStarM`. A
   sampled query is claimed identifiable when `idcStarM` says YES (`idcStarM_sound`).
2. `phase4b_cfid.R`: cfid's `identifiable()` on each, every formula written as a tree.
3. `phase4b_cfid_trace.R`: the trace of C7.3, again, on the runner.
4. `phase4b_cfid.py evaluate`: each formula against `P(γ | δ)` in 20 random binary models; the
   run **fails** on a new disagreement (cfid NO where we claim identifiable, on a query other than
   suspects 1 and 2), a wrong value, a formula no model could check, or an error. The report
   (`cfid-report`) lists every query with its translation, cfid's answer and the verdict.

Tested here [checked]: `prepare` with two made-up runs of shard files (the six named queries as
R rows, one row in both runs: 7 rows, 6 distinct), cfid in Docker, `evaluate`: no new
disagreement, the sampled copies of suspects 1 and 2 recognized as known, every formula right.
The workflow itself runs only on GitHub Actions.

**Starting it** (the owner): Actions, "C7, cfid on the IDC\* findings", "Run workflow" on `main`,
with the defaults (`runs` = `48991661967 49066714807 49122498087`, `sample` 20, `seed`
20261216). About 5 to 10 minutes.

### What is not done

The sample's results (the owner's run). No change to `idcStarM`, `decide` or the searches. No
source was searched for cfid's line-4 reading or for these two queries. `lean-cross-m.yml` is
unchanged (C5's chain is running).

## C8: cfid on the two classes of R suspects

Asked by the owner (v4.437): record C7's run, add its new disagreement to the known cases, run
cfid on every distinct "R, B11 with gamma" query of B10's runs #3, #4 and #5 and on a further
sample of 100 "R, B11" queries, check our value exactly where cfid says NO, and find in cfid's
code where the merge that γ forces is missed. Marks as in B11. `lean-cross-m.yml` is not
touched.

**Estimate, made before the work**: Python about 200 lines, the workflow about 100, no Lean.
Actual: Python about 310 (the classes mode, the evaluation, `Sym`), the workflow 105, R 10.

### C8.1 C7's run (the owner's)

`cfid.yml`, run 49901080814 (16 December 2026, on `bba7681`), red as designed. The owner's
report: **18 agree, 3 disagree, all three on "B11 with gamma" queries**; the new one is the
sample's **sample-2**; **all 18 "R, B11" rows of the sample agree with cfid, with exact
values**. (The run's log and artifact need a sign-in; the counts here are the owner's.)

**sample-2**: on the chain `V0 → V1 → V2 → V3` (no latent),
`P(V1_{v0=1} = 0, V3_{v0=1} = 1 | V2_{v1=0} = 0, V2_{v1=1} = 1)`. cfid 0.2.0 says NO.
**By hand (the owner), it is identifiable**: on the event γ ∧ δ, γ's `V1_{v0=1} = 0` and δ's
`V2_{v1=0} = 0` give `V2_{v0=1} = V2_{v1=0} = 0`, so `V3_{v0=1} = V3_{v2=0}`. The event is then
`V1_{v0=1} = 0 ∧ V3_{v2=0} = 1 ∧ δ`, whose three parts read the response functions of `V1`, of
`V3` and of `V2` alone; they are independent, `P(δ)` cancels, and
`P(γ | δ) = P(V1 = 0 | V0 = 1) P(V3 = 1 | V2 = 0)`.
[checked]: the port's `idcStarA` says NO (residual) and `idcStarM` says YES with the line-5 pair
`V1_{v0=1} = 0, V3_{v2=0} = 1` and an empty δ (M's split cancels all of δ), whose product
formula is `P_{v0=1}(V1=0) P_{v2=0}(V3=1)`, the owner's; it equals `P(γ | δ)` in 20 of 20 random
binary models (`phase4b_cfid.py classes`, on test shards, C8.3).

sample-2 is now a known case: in `phase4b_cfid.py` (`EXTRA`, `KNOWN_NO`; `prepare` writes it
with the six named queries, so a rerun of `cfid.yml` reports it as "DISAGREE, known") and in
`phase4b_cfid_trace.R`, with the same query after M's rewrite (C8.4). It is not in
`phase4b_b14.py`'s `KNOWN`, whose recorded output is unchanged.

### C8.2 The check: `cfid-classes.yml`

`.github/workflows/cfid-classes.yml`, by hand only (no Lean). It downloads the shard files of
the given runs of `four-vertices.yml` (default runs #3, #4 and #5, as C7), installs cfid 0.2.0
(sha256 checked) and runs:
1. `phase4b_cfid.py classes`: **every** distinct query of rows "R, B11 with gamma" (the gamma
   class), and a sample of 100 distinct queries of rows "R, B11" (the B11 class), drawn with
   `random.Random(20261217)` from those sorted, C7's sample of 20 (recomputed with C7's seed from
   the same shards) left out. Each is decided again by the port's `idcStarA` and `idcStarM`.
   Each query of the gamma class gets a **companion** (`-rw`): the same query after M's rewrite
   in `idcStarM`'s first round (after lines 1 to 3; δ rewritten by make-cg's merges given the
   rest of δ, then γ given the rewritten δ and the rest of γ; before the split). The two are the
   same event (`Rewrite.holds_iff_of_kept`), so the companion has the same `P(γ | δ)`.
2. `phase4b_cfid.R`: cfid on every query and companion.
3. `phase4b_cfid_trace.R`: C7's trace, with sample-2 and its companion.
4. `phase4b_cfid.py evaluate-classes`, item by item as the owner asked:
   * how many of each class cfid accepts. **The expected pattern: cfid says NO on every query
     of the gamma class and YES on every query of the B11 class.** Each exception is listed
     ("EXCEPTION, cfid YES on a gamma-class query", "EXCEPTION, cfid NO on a B11-class
     query") and the run fails; none is explained away.
   * every formula of cfid is checked exactly (fractions) in 20 random binary models where δ is
     possible, against `P(γ | δ)` of the original query (companions included).
   * for every gamma query cfid rejects, **our value**: `idcStarM`'s YES, its line-5 pair, and
     the product formula from P\* (ID\*, `phase4_checks.ctfid`), printed as text (class `Sym`)
     and checked exactly in the same 20 models against `P(γ | δ)`.
   * for every companion, cfid's answer and the check of its formula.

   The run fails on an exception to the pattern, a wrong value (cfid's or ours), a query that
   `idcStarM` does not decide YES, a formula that no model could check, or an error. The summary
   line reads "C8: gamma class: cfid NO on a of b; B11 class: cfid YES on c of d; …"; the full
   report, query by query, is in the artifact `cfid-classes-report` (`report.txt`).

**Starting it** (the owner): Actions, "C8, cfid on the two classes of R suspects", "Run
workflow" on `main`, with the defaults (`runs` = `48991661967 49066714807 49122498087`,
`sample` 100, `seed` 20261217). About 10 to 20 minutes (about 185 queries of the gamma class and
their companions, 100 of the B11 class).

### C8.3 Tested here [checked]

Made-up shard files of two runs: the six named queries, sample-2, the eight label versions of
sample-2 as gamma rows, and the sixteen label versions of B11's query as B11 rows (31 rows, 29
distinct, 10 in the gamma class). `classes` with `--sample 5` (3 left after C7's sample), cfid
in Docker (`r-base`, R 4.6.2), `evaluate-classes`: cfid NO on 10 of 10 of the gamma class, YES on
3 of 3 of the B11 class; our value right in 20 of 20 models on each of the 10; cfid YES on all
10 companions, each formula equal to the original `P(γ | δ)` in 20 of 20; exit 0. With two
classes swapped by hand in `queries.json`, both exceptions are listed and the exit is 1. The
C7 path (`prepare`, `evaluate`) on the same shards: sample-2 reported as "DISAGREE, known (C7)".
These test shards are not B10's rows: **the counts of item 2 and the checks of item 3 on runs
#3, #4 and #5 come from the owner's run**, which needs the runs' artifacts.

### C8.4 Where cfid misses the merge that γ forces [checked, in cfid's code]

cfid 0.2.0, `R/algorithms.R`, function `idc_star` (lines 233 to 353):
* **Lines 266 to 279**: line 4's graph is `make_cg` on `cfvars(gamma_orig)`, **γ's variables
  without their values**, and δ, with `union_parents = TRUE`. So no merge that needs a value
  of γ is made. The comment above it gives the reason: "Line 4 uses a counterfactual graph where
  vertices are merged based on the values in delta only. Otherwise the graph could imply
  independencies that hold only for the specific values of gamma."
* **Lines 298 and 299**: the d-separation test of line 4 runs on that graph. On sample-2 it says
  FALSE for both events of δ: `V3_{v0=1}` keeps its parent `V2_{v0=1}`, which shares `V2`'s
  response function with `V2_{v1=0}` and `V2_{v1=1}` (the trace: "line 4 d-separation of
  V2_{v1} from V1_{v0'} /\ V3_{v0'} … : FALSE", and the same for `V2_{v1'}`).
* **Lines 320 and 321**: line 5's numerator is ID\* on γ′ ∧ δ′ from `make_cg` given **all** the
  events (line 248), and there the merge is made (the trace: `v2_{v1}` becomes `v2_{v0'}`). But
  δ is still in the query, and its two copies of `V2` need `V1` at two values: ID\* fails.
* **Lines 237 and 327 to 328**: the denominator is ID\* on the original δ, and when it is not
  identified the answer is NO. On sample-2, δ is the joint response of `V2` to `V1 = 0` and
  `V1 = 1`, which is not identified. No step drops a part of δ (C7.3).

So the merge that γ forces is made only at line 5, after line 4 has run on a graph without it,
and line 5 needs δ itself identified. **Given M's rewrite** (`V3_{v0=1}` written `V3_{v2=0}`),
cfid's own line 4 moves both events of δ and returns `P_{v0'}(v1) P_{v2}(v3')`, our value (the
trace's last query). The companions of `cfid-classes.yml` test the same on the whole gamma
class: if cfid says YES on every companion, the missing γ-merge in line 4 is the whole cause on
that class.

What the comment guards against, and why M is sound: a graph merged given γ's values, read for
d-separation, can show independences that hold only on γ's event. `idcStarM` does not read
such a graph; M rewrites the events themselves, each to an event that is the same on γ ∧ δ
(`Rewrite.holds_iff_of_kept`, B13), and line 4 then runs on the rewritten query (`idcStarM_sound`,
B14). Whether cfid could add such a step is not examined here.

### C8.5 The run's result (the owner's run; v4.438)

`cfid-classes.yml`, run **50088606463** (17 December 2026, on `915fe5b`, `v4.437`), **green**.
The counts are the owner's report (the log and the artifact need a sign-in):

| class | queries | cfid 0.2.0 | our value (`idcStarM`) | cfid after M's rewrite |
|---|---|---|---|---|
| "R, B11" (sample) | 100 | YES 100 | not evaluated (cfid says YES) | not run |
| "R, B11 with gamma" (every distinct query of runs #3, #4, #5) | 114 | NO 114 | right 114 | YES 114 |

* The expected pattern of C8.2 holds with no exception.
* By the script, a green run also means that every formula cfid returned, on the B11 class and
  on the rewritten queries, equals `P(γ | δ)` of the original query exactly, in every random
  binary model in which it was checked (up to 20 per query, at least one).
* "Our value right" means the same for the product formula of `idcStarM`'s line-5 pair.

**Reading: cfid 0.2.0 is sound but not complete on the gamma class.** Sound: no formula it
returned in the run is wrong. Not complete: it answers "not identifiable" on 114 queries that are
identifiable (`idcStarM`, the port of the algorithm proved sound in Lean, says YES, and its value
is right on each). Soundness is here an observation on these queries, not a theorem about cfid.

**Where in the code**: cfid 0.2.0, `R/algorithms.R`, function `idc_star`, lines 266 to 279.
Line 4 uses γ's variables without their values when it merges the counterfactual graph, so an
independence that holds only given γ's values is not used (C8.4). This is a stated choice, with
its reason in the code's comment: such a graph could imply independencies that hold only for
those values. The last column supports C8.4's explanation on the whole class: once the merge that
γ forces is written into the query, the same `idc_star` identifies all 114.

### What is not done

No Lean; no proof that sample-2 is identifiable (by hand and by the port only). No change to `idcStarM`,
`decide`, the searches, `cfid.yml` or `lean-cross-m.yml`.

## C9: what C3 already covers of the queries C5 has left

Asked by the owner (v4.443), after two rounds of the chain (C6) lost shards. Files:
`verification/phase4b_c9.py` (the counts; 1 minute, output `phase4b_c9_output.txt`) and the cache
step of `lean-cross-m.yml`. No Lean, no workflow started. Marks: **[proved in Lean]**, **[argued]**,
**[checked]** (by a script, here), **[reported]** (the owner's runs), **[unchecked]**.

*Since v4.445 C5 is complete (C10.5), so nothing is left and the coverage below is history. The
finding on line 4 after M (C9.2) still limits what C5 shows.*

### Verdict

* **C3 alone covers the class of none of the left queries.** C3 ran `idcStarA`, never
  `mergeStep`, and "M changes nothing on this query" is a statement about `mergeStep` that only the
  port has made. It is the code C5 exists to check, so using the port for it is circular.
* **The answer NO is covered for every L1 and L2 query, also where M changes something**: C3's
  answer and two Lean theorems force `idcStarM` to say NO there (C9.3, (b)). About 6 330 of the
  13 752.
* **M changes something on about 1 942 of the 13 752** (14 %), on 457 of them with answer YES. Those
  457 are the queries whose answer nothing covers.
* **The slowness of C5 is not in the algorithm.** With the subscripts kept in tables, M takes under
  a second on most queries, and the whole of `idcStarM` ran 16 to 61 times as fast on four queries (C9.4). So a
  targeted run takes one round, and all 13 752 may fit in one or two.
* **C5 on D12 never runs the second round of `idcStarM`**, even if it is completed: after M, line 4
  moves no event on any of the 38 817 queries [checked, port] (C9.2).

### C9.1 The state of C5, and the retry

[reported; the public annotations of the runs agree] Three first runs (one per part)
and six reruns so far. The reruns settled 2 466, 1 908, 2 016, 706 (#12, shard 0's runner lost), 500 and
364 queries (#14, shards 5 and 17 lost), about 6 hours each. Total: 25 065 agree, 0 disagree, 93
timeouts, 13 659 skipped, 0 error; 13 752 left. A lost shard stops the chain, as designed, so **no
round is waiting**. At 364 a round the rest would take 38 rounds or more, some ten days, and the
larger graphs are still to come.

**The retry.** The step "Download the Mathlib cache" now tries `lake exe cache get` three times,
60 s apart, and fails only after the third. Nothing else in the workflow is changed. Lake (its
source, `Lake/Load/Materialize.lean`) updates a package that a failed try left behind, or deletes it
and clones again, so the step does not clean up itself. Tested here with a stand-in for `lake` that
fails 0, 1, 2 and 3 times [checked]; not run on GitHub [unchecked]. Two failures of 6 minutes, as
in #14, and the pauses add about 14 minutes: with `rerun_budget` 330 the job still ends inside its
355 minutes, with about 5 minutes to spare.

### C9.2 The counts [checked, port]

**What is counted.** For each query, over every round: M is *not reached* (lines 1 to 3 answer
first), M runs and gives back the same lists (*unchanged*), or M rewrites or drops an event
(*changed*; then `idcStarM`'s path differs from `idcStarA`'s).

**Raw lists.** The port keeps subscripts minimized; Lean does not, and M minimizes what it rewrites.
So Lean's M can change a list on which the port's does not. The script therefore also runs the port
on the raw lists, as Lean's definitions read: 249 queries of the corpus are changed only there. All
three (`idcStarA`, `idcStarM`, `idcStarM` on raw lists) give one class on all 38 817 queries. The
tables below are for raw lists; the output has both.

**Which queries are left is reconstructed.** The list is in the runs' artifacts, which need a
sign-in. Every shard takes the smallest graphs first, then corpus order, so the 13 752 left are taken
to be the last in that order: all 5 209 with six or more Lean vertices, and 8 543 of the 14 357 with
five. Shards that ran ahead or were lost, and the 93 timeouts, blur the edge. **The exact counts**:
unpack `lean-cross-m-previous` and `lean-cross-m-report` of run #14 under one directory and run
`python3 -I verification/phase4b_c9.py . --reports DIR` (tested here on made-up reports).

| left, by port class | queries | M not reached | M unchanged | M changed | changed, port as it is |
|---|---|---|---|---|---|
| YES | 3 890 | 3 052 | 381 | 457 | 406 |
| L1 | 6 276 | 0 | 5 061 | 1 215 | 1 184 |
| L2 | 54 | 0 | 49 | 5 | 3 |
| residual | 3 532 | 0 | 3 267 | 265 | 234 |
| all | 13 752 | 3 052 | 8 758 | **1 942** | 1 827 |

So M changes nothing on 11 810 of them. Bounds that use only the order of the sizes: changed between
824 and 2 908, changed with answer YES between 249 and 814. On the whole corpus: 9 855 not reached,
21 604 unchanged, 7 358 changed (2 606, 4 229, 7 and 516 by class).

**Line 4 after M.** `idcStarA` moves an event at line 4 on 3 620 queries of the corpus (269 of the
left); `idcStarM` on none: M rewrites and drops first what line 4 would have moved. So D12 tests
`test4` in `idcStarM` only where it fails, and never the branch `some e` of `idcStarMN`. Whether B10's
corpus has queries that reach it was not looked at [unchecked].

### C9.3 The argument

Write `A` and `M*` for Lean's `idcStarA` and `idcStarM`, and "class" for what C3 and C5 compare: YES, or
for a NO the class of `line5Pair`, respectively `line5PairM`.

**The premises.**
* (P1) Lean's class of `A` is the port's, on all 38 817 queries (C3) [reported].
* (P2) The ports of `A` and `M*` give one class on all 38 817 [checked].
* (P3) In the graphs that Lean gets, no edge enters a latent, and every event and subscript is on
  observed vertices: the hypotheses `hroot` and `Observed U` of the theorems [checked, every query].

**(a) Where M gives back its input, `M*` is `A`** [argued]. Let `q` be a query on which, in every
round of Lean's `A` that passes lines 1 to 3, `mergeStep G U γ′ δ = (γ′, δ)`; call this **H(q)**. Then
`M*` and `A` have the same answer, and for a NO the same line-5 pair. By induction on the fuel:
`idcStarMN` is `idcStarAN` with `mergeStep G U γ′ δ` in place of `(γ′, δ)` in line 4's test, in `step4` and
in line 5. With H(q) the two rounds are the same expression, and so are the arguments of the next
round. The same holds for `line5PairMN` and `line5PairN`. With P1 and P2, Lean's class of `M*` is then
the port's: what C5 would have found.
* If lines 1 to 3 answer in round one, H(q) holds with nothing to check.
* **H(q) is about Lean's `mergeStep` [unchecked]** on the left queries. C3 says nothing about it; C3
  compared classes, not steps, so it does not even say that a YES came from lines 1 to 3. The
  evidence for H is the port, and the 25 065 queries settled in C5, where Lean and the port agree
  in class.

**(b) L1 and L2: the answer is NO, with no premise on M** [proved in Lean, from P1 and P3]. By P1
Lean's `A` says NO and `line5Pair` is not residual. `idcStarA_exact` gives sets of values for which
`P(γ | δ)` is not identifiable. If `M*` said YES, `idcStarM_sound` would make it identifiable for every
set of values. So `M*` says NO. This uses C3's evaluations as facts (Lean's `#eval`, not the kernel). It
does not give the class of `line5PairM`.

**(c) Residual: the answer is NO, by D12's witnesses** [checked, not proved]. `idcStarA_exact` does
not apply. D12 has a witness of non-identifiability for each of the 8 219 residual queries, verified
exactly in Python; with `idcStarM_sound`, `M*` says NO. The step from a Python witness to Lean's
`¬ CtfIdentifiableCond` is not proved. For case J Lean has `not_idcCond_of_caseJ`, but B6 evaluated
`caseJ` on the port's line-5 pair, and on Lean's own pair only for a sample.

**(d) YES: nothing but H(q)** [argued]. By P1 and `idcStarA_sound` the query is identifiable. If `M*`
said NO, then by `idcStarM_exact` its line-5 pair would be residual or have a `zeroQ` joint. No theorem
rules that out: that is conjecture R_M. So a wrong NO is the one error in the answer that is possible
here, and only (a) speaks against it.

**What is covered**, for the 13 752 (reconstructed counts):

| left queries | number | the answer (YES or NO) | the class |
|---|---|---|---|
| L1, L2, M unchanged | 5 110 | covered, (b) | covered if H(q) |
| L1, L2, M changed | 1 220 | covered, (b) | **not covered** |
| residual, M unchanged | 3 267 | covered by D12's witnesses, (c) | covered if H(q) |
| residual, M changed | 265 | covered by D12's witnesses, (c) | **not covered** |
| YES, M not reached | 3 052 | covered if H(q) | the same |
| YES, M unchanged | 381 | covered if H(q) | the same |
| YES, M changed | 457 | **not covered** | **not covered** |

In short: with H(q) C3 covers 11 810 queries in full and leaves 1 942. Without it C3 covers the
answer of 6 330 (b), with D12 that of 9 862 (c), and the class of none.

### C9.4 A targeted run, proposed (not built)

**Why C5 is slow** [checked on 4 queries; the cause argued]. A subscript is a function
`V → Option ℕ`. M returns closures, and each lookup of a rewritten subscript runs the merges again,
inside `test4`'s search. A scratch harness (not committed) that copies each subscript into an array
before and after M, and then calls the library's own `mergeStep`, `test4` and `ctfCheck`:

| query (Lean vertices, class, M) | with tables | the library's `idcStarM` |
|---|---|---|
| s-33001 (5, L1, changed) | 0.9 s | 14 s |
| s-34385 (5, YES, changed) | 0.9 s | 55 s |
| s-16751 (5, YES, unchanged) | 0.8 s | 18 s |
| s-17091 (5, L1, unchanged) | 3.4 s | 73 s |

The answers agreed. On 47 of the left queries on this server, one at a time, with the port's
answer wherever the run finished (32; the others were stopped at 30 or 100 s, after M except one):
* lines 1 to 3: under 0.3 s each;
* M: 0.03 to 1.5 s with five or six Lean vertices, 0.3 to 16 s with seven to nine, over 30 s on the
  one with ten; on each of the 46 where it finished, changed or unchanged as the port says;
* `test4`: nearly all the rest. Five vertices: up to 59 s where M changes something, 1 to 141 s where
  not. Six: 3 to 68 s, and three over 100 s. Seven and more: 6 to 18 s, and eleven over 30 s.

**The harness must prove that it is `idcStarM`.** A table of a subscript is the subscript
(`funext`, one `simp`), so the loop with tables equals `idcStarM` by a short theorem. It belongs in the
generated test file, before the `#eval`s, not in the library. [unchecked: not written]

**The run.** One run of 20 shards with four Lean processes each, in this order:
1. **H(q) on all 13 752**: Lean's lines 1 to 3 and, where they do not answer, `mergeStep` on round
   one; its output compared with the raw port's event by event, not only "changed" or not. About
   2 processor-hours with the loading.
2. **The 1 942 changed queries and the 381 YES with M unchanged, in full**, with tables. From the
   sample: about 9 hours for five and six vertices without the 113 residual ones with six; those at
   5 to 10 minutes each, 9 to 19 hours; the 131 with seven or more at 10 minutes each, 22 hours. So
   **30 to 50 processor-hours**.

With 80 processes and 5 minutes of setup that is **about 1 to 2 hours**, if GitHub's processors are
like this server's; the longest single queries decide the end. Timeout 3 600 s, with a rerun at 9 000 s
for what is left (C3 had 3 queries over 3 600 s in the whole corpus).

**What it leaves** [argued]: the 8 377 NOs with M unchanged. Their answer is covered by (b) and (c), and
step 1 checks H(q) in round one. Their class then needs that Lean, like the port, moves no event at
line 4, which step 1 does not test.

**Recommended: the same run, then the rest of the queries in full while the budget lasts.** The
8 377 cost perhaps 100 to 250 processor-hours with tables, and one run has up to 440. That would finish C5
as it was meant, with no premise left. This estimate is weak: it rests on 1 111 residual queries with
six vertices, of which the one timed was stopped at 100 s. As an upper check, C3 took about 430 hours
for the whole corpus, most of it the same `test4`.

**Not recommended**: starting the present chain again.

### What is not done

No Lean and no harness in the repository; no workflow started; no exact list of the left queries.

## C10: the tabled `idcStarM`, for the queries C5 has left

Asked by the owner (v4.444) after C9. Files: `Ctf/IdcTable` (Lean), `--tabled` and `--targets` in
`verification/phase4b_cross_full.py`, and the workflow `lean-cross-m-tabled.yml`. **Run by the owner
on 19 December 2026: all 13 752 agree, and C5 is complete (C10.5).** C10.1 to C10.4 are as written
before the run. Marks as in C9.

### Verdict

* **The tabled function is `idcStarM`** [proved in Lean], on every input, so a run with it is C5.
* **All 13 752 queries left should fit in one run**: an estimate of 2 to 3 processor-hours, not the
  100 to 250 that C9.4 gave for the untargeted ones. C9 put the events in tables, but not the nodes of
  line 4's twin graph, and that is where its time went.

### C10.1 The theorem

`idcRunM G U γ δ`, on the vertices `Fin n`, is `idcStarM` with every subscript copied into a vector when
it is made: the events at the start of each round and after S2, M and line 4, each event that M
rewrites, and the copies that are the nodes of the twin graph (`varsT`, once a round). It returns
the answer and the pair at line 5, so that a NO is computed once.

* `idcStarMT_eq`: `idcStarMT G U γ δ = idcStarM G U γ δ`, for every `n`, `G`, `U`, `γ`, `δ`; no
  hypothesis, also none on latents or on observed events.
* `idcRunM_pair`: if `idcStarM G U γ δ = false`, the pair is `line5PairM G U γ δ`.

The proof is that the table of a subscript is the subscript (`tabGet_ofFn`), so every step is the library's
own step; nothing about the algorithm is used. `#print axioms` gives `propext`, `Classical.choice`
and `Quot.sound` for both.

**The harness's own function.** A shard evaluates `answerT`, text in and class out. The file that Lean
gets also holds C5's `answer` and the theorem `answerT_eq`: the two are equal on every input.
Before anything else a shard lets Lean check that file, with both equalities stated again, and
reads the axioms. Unless Lean prints exactly the two axiom lines with the three standard axioms, the
shard fails, runs nothing and writes no file.

**What the theorem does not cover**: that Lean's evaluator computes what the definitions say. C5 relies
on that as well.

### C10.2 The run

* **Which queries**: those that the runs given in `rerun` left timed out or skipped, read from
  their reports (`lean-cross-m-report`), so the list is exact, not C9's reconstruction.
* **Order**: `phase4b_c9.py --reports` finds, among them, the queries on which the port's M (on raw
  lists) changes something and the YES queries on which M runs and changes nothing: 1 942 and 381
  in C9's reconstruction. They are shared evenly among the shards and run first, smallest graphs first;
  then the rest. After a timeout the rest of a batch keeps its place.
* **The shard files** have C5's format and decider (`m`), with `tabled` in the first line and `first`
  on the targeted queries. The merge reads them with the earlier reports, as in a rerun of C5:
  an answer already there must be equal, or the merge stops. The report has C5's table over all the
  runs, and one line on the targeted queries.
* `lean-cross-m.yml` is unchanged, and the harness does for its inputs what it did [checked, C10.3].
  It does not take the ids of runs of the new workflow; the new workflow takes both.
* The new workflow starts no other run. The cache download has C9's three tries.

### C10.3 Tested here [checked]

One Lean process at a time, `MemoryMax=2500M`, `nice -n 19`, `LEAN_NUM_THREADS=1`.

* **66 of the left queries**, at random, two of each size, class and kind of M (one where there is only
  one): all with the port's answer; 3 ms to 9.5 s in Lean. The slowest are residual with eight
  vertices; the three with ten took 0.03, 0.1 and 3.5 s. Weighted by the numbers in each group, 1.8 processor-hours for all 13 752
  and 0.5 for the targeted ones, without loading. The estimate rests on two queries a group.
* **The short test's two shards of five queries**, on made-up reports of the first runs (every query C9
  takes as settled agrees, the others skipped): 10 agree, all targeted; after the merge 25 075 agree
  and 13 742 are left; a plan that also gets this run finds 13 742; a missing shard fails the merge.
* **The gate on the theorem** refuses, and writes no file, when `answerT` gives another class for L1,
  and when the proof is `sorry`.
* **Existing inputs**: for `--decider a`, `--decider m` and a rerun, the old and the new harness give
  the same Lean files, in the same order, also after timeouts, and the same records; the merge of
  the made-up reports prints the same text. Lean was replaced by a stand-in here.
* **Not tested**: the workflow on GitHub, and the owner's real reports [unchecked].

### C10.4 The inputs

`rerun`, for both runs (the three first runs and the six reruns of C5):
`49594782039 49595033405 49595107877 49846585065 49925283781 49976933738 50028594933 50364307715 50422153529`

| input | short test | the run |
|---|---|---|
| rerun | the nine ids | the nine ids, and the id of the short test |
| shards | 2 | 20 |
| limit | 5 | 0 |
| timeout | 600 | 3600 |
| budget | 30 | 300 |

The short test should end green with "C5 OK (incomplete ...)", 25 075 agree and 13 742 skipped or timed
out, if C9's numbers are right.

### C10.5 The result: C5 is complete (the owner's run; v4.445)

Two runs of `lean-cross-m-tabled.yml`, both on `v4.444` (`49d7fad`), 19 December 2026. The figures
are the owner's [reported]; the runs' public annotations give the same totals [checked], but
not the split by class nor the targeted queries.

| run | id | inputs | result |
|---|---|---|---|
| #1 | 50540527553 | the short test of C10.4 | 10 settled, all agree; 25 075 agree in all, 13 742 left |
| #2 | 50541979145 | shards 20, limit 0, timeout 3600, budget 300, `rerun` = the nine ids and #1's | 13 742 agree, 0 disagree, 0 timeout, 0 skipped, 0 error |

**C5 over the whole corpus**, all the runs merged: "C5 OK (complete, the whole corpus)".

| port's class | queries | agree | disagree | timeout | skipped | error |
|---|---|---|---|---|---|---|
| YES | 13 656 | 13 656 | 0 | 0 | 0 | 0 |
| L1 | 16 779 | 16 779 | 0 | 0 | 0 | 0 |
| L2 | 163 | 163 | 0 | 0 | 0 | 0 |
| residual | 8 219 | 8 219 | 0 | 0 | 0 | 0 |
| all | 38 817 | 38 817 | 0 | 0 | 0 | 0 |

* **How they were evaluated**: 25 065 by the library's `idcStarM` itself (`lean-cross-m.yml`), and 13 752
  with tables (22 shard files: 2 of the short test, 20 of the run), which is `idcStarM` by
  `idcStarMT_eq`.
* **The targeted queries** (C10.2): 2 392 among the 13 752, all agree. That is the exact count, from
  the runs' reports; C9's reconstruction gave 1 942 + 381 = 2 323.
* Run #2 took 13 minutes from start to end, set-up included.

**What it shows.** On every query of D12, Lean's `idcStarM` gives the port's class: YES, or for a NO
the class of `line5PairM`. So what D12 says of the port's classes holds for Lean's `idcStarM`. C9's
premise H(q) is no longer needed for any class, and the 457 YES queries that nothing covered (C9.3)
are covered.

**What it does not show.**
* **The second round of `idcStarM` is never exercised.** On D12, line 4 moves no event after M, on any
  of the 38 817 queries [checked, port] (C9.2): M rewrites and drops first what line 4 would have
  moved. So every query ends in round one. `test4` is tested after M only where it fails, and
  the branch `some e` of `idcStarMN` and `line5PairMN` (`step4` after M, then a new round) not at all.
  C5 is no evidence that Lean and the port agree there. The soundness of that branch does not rest
  on C5: `idcStarM_sound` is proved for every input. C3 does use `test4` and `step4`, in `idcStarA`,
  which moves an event at line 4 on 3 620 queries.
* **C5 compares classes, not steps.** That Lean moves no event after M is the port's finding; C5
  did not look at it in Lean.
* **Nothing about conjecture R_M, and nothing beyond D12.** C5 compares two programs. B10's searches on
  four vertices use the port, on queries outside D12.
* It relies on Lean's evaluator (`#eval`), not on the kernel, as C3 does.

### C10.6 The C6 chain is retired; the two workflows (v4.445)

**The chain (C6, B14.10) is retired**, replaced by C10: nothing is left for it to run. Nothing has
been removed; the owner decides. The recommendations:

* **`lean-cross-m.yml`: keep.** It is the only way to run C5 from the beginning:
  `lean-cross-m-tabled.yml` needs the report of an earlier run, and takes only what that run left.
  It also evaluates the library's `idcStarM` with no table. If it is started again, give
  `rounds` 0: the default is 8, so a rerun, or a first run with `parts` 1, would still start the
  chain. If the owner wants the chain gone from the code, the job `chain`, the input `rounds` and the
  command `next` of `phase4b_cross_full.py` can go in one step of their own.
* **"C6 test starter (temporary)" (`c6-test.yml`): remove.** The file is already gone: it is in no
  branch on GitHub [checked], so nothing can start it and there is nothing to delete in the repository.
  GitHub still lists the workflow because its two runs exist (49833621490 and 49836421863, 16 December);
  deleting those two under Actions should take it off the list [unchecked]. The four test runs that
  B14.10 cites (#5 to #8 of `lean-cross-m.yml`) are other runs, and should stay.

The artifacts of run #2 (`lean-cross-m-report`, and the earlier reports in `lean-cross-m-previous`)
are kept until 19 March 2027.

## D2: freeze proposal for the reviewers' guide's statements

**Done at v4.448.** The owner approved the list with all its definitions, and added the four `_exo` forms of
question 3: 12 statements, 76 definitions, 769 lines. The owner wrote the reference. The rest of this
section is the proposal as it stood at v4.447.

Asked by the owner after D1 (v4.447). **A proposal only**: no gate file is changed, and no reference
is written. To be frozen are the eight statements of [reviewers-guide.md](reviewers-guide.md) that no
gate compares yet:

| item | Lean name (`PearlDoCalculus.Ctf.`) | file |
|---|---|---|
| P9 | `idcStarA_sound` | `Ctf/IdcAmended.lean` |
| P10 | `idcStarA_exact` | `Ctf/IdcAmended.lean` |
| P12 | `idcStarM_sound` | `Ctf/IdcMerged.lean` |
| P13 | `idcStarM_exact` | `Ctf/IdcMerged.lean` |
| P14 | `Merged.eval_eq` | `Ctf/Merge.lean` |
| P15 | `idcAll_of_rewrite_check` | `Ctf/Merge.lean` |
| P16 | `idcAll_of_split_check` | `Ctf/MergeDelta.lean` |
| P17 | `lemmaJ` | `Ctf/LemmaJ.lean` |

**The way.** As for phases 1 to 4: a Lean file that prints the definitions, statements and axioms, a
reference output, and one new line in `verification/phases.txt`:

```
guide    v4.448     verification/StatementsGuide.lean    verification/statements_guide.txt
```

* **The gate that fails is `scripts/check_phases.sh`**, with `PHASES FAILED`, not `scripts/check.sh`.
  `check.sh` compares its own files with `v4.85`, so a statement cannot be added there without
  changing that script too.
* The name is `guide`, not `phase4b`: section 11 keeps `phase4b` for the end of the phase, and the
  manifest is append-only.

**The definitions printed** were found by a dependency search in Lean, from the eight statements
through every definition of the library that they use. A statement's text can stay the same while a
definition under it changes, so these are printed too:
* 50 definitions that phase 4b uses, 23 of them for Lemma J;
* 26 **core definitions that no earlier frozen file prints**, among them `DAG`, `DAG.CausalModel`,
  `DAG.CausalModel.marginal`, `DoCalculus.doModel`, `IdAlgo.ancIn`, `IdAlgo.ccIn` and `Computable.dsepB`.
  The statements frozen earlier rest on them too, so this closes an old gap as well.

Left out: decidability, finiteness and equality instances, which cannot change what a statement says;
structure fields, which are printed with their structure; and the compiler's auxiliary definitions.

**The run.** The file below was run twice with `lake env lean` at v4.446: no errors, 733 lines, the
same output both times, and all eight `#print axioms` lines standard.

**For the owner to decide:**
1. Freeze this list as it is?
2. Keep the 26 core definitions? Recommended: without them, a changed `doModel` would change what the
   eight statements mean, and the gates would not see it.
3. Add the four forms for every latent DAG, `idcStarA_sound_exo`, `idcStarA_exact_exo`,
   `idcStarM_sound_exo` and `idcStarM_exact_exo`? They are not in the owner's list, so they are not in
   the file. They need no further definition: `exo` is frozen in phase 3b.

**The commands**, after the owner's go-ahead. The assistant first writes the file below and the manifest
line, on a branch. Then the owner, from the root of the repository on that branch:
1. `scripts/check_phases.sh --baseline guide`, which must end in `PHASES OK` and writes
   `verification/statements_guide.txt` (733 lines for the file below);
2. `git status --short`, which must show that file as new, and no other file under `verification/` than
   `StatementsGuide.lean` and `phases.txt`;
3. `scripts/check_phases.sh`, which must end in `PHASES OK`.

The assistant then runs both gates, commits, tags `v4.448`, pushes, and runs `check_phases.sh` again,
since it compares the frozen files with the tag only once the tag exists.

The file itself is now [StatementsGuide.lean](../verification/StatementsGuide.lean); the draft without the
`_exo` forms is in this note at tag `v4.447`.

## F1: the search on five vertices, designed and piloted (v5.2)

Asked by the owner (unit F1): design the search on five observed vertices for conjecture R_M (B14.9),
with decider m; count, estimate, propose, pilot locally on at most 200 graphs, write the design with
the workflow inputs, and stop. **Design and pilot only: no run on GitHub was started.** Scripts
`verification/phase4b_f1_count.py` (the counts), `verification/phase4b_f1_calibrate.py` (the speed of
this server against GitHub's), `verification/phase4b_five.py` (the search and the pilot), each with its
recorded output; the workflow `five-vertices.yml` is on the branch `f1-five-vertices-workflow`, not merged
(F1.5).

### Verdict

* **A full search does not fit, by far.** Five vertices give 256 190 graphs; part A has 11.2 billion
  queries, part A4 140 billion, and the four- and five-event queries part B samples from 3.4 trillion.
  At the pilot's speed, part A alone is about 25 500 processor-hours on GitHub, 64 rounds; part A4 about
  3.7 million. Ten six-hour rounds give about 4 000.
* **Proposed instead**: a stratified, seeded, uniform sample of the queries that are new on five
  vertices, weighted towards the forms and the graphs where B11, B15 and "B11 with gamma" were found,
  plus one exhaustive stratum on the chain; eight rounds, with two in reserve.
* **What it could show**: a counterexample to R_M, if one is common enough; for each stratum, that
  suspects are rarer than about 3 in the number of draws (2 to 6 in 100 million in the main strata). A
  mechanism as rare as B15 was on four vertices would be found with probability about one half.
  **What it could not show**: that R_M holds on five vertices; anything about rarer mechanisms, other
  forms, more than two subscript vertices or other labels.
* **The pilot** (192 sampled graphs, 2 chain graphs; 18 184 queries): **no R suspect of any kind, no
  clash, no error, nothing out of memory**; peak 840 MiB in one process. The rate is about 8 queries a
  second in forms of four events with γ one event, 50 in forms with δ of two, and 1 in five-event queries.

### F1.1 The counts [checked]

Counted exactly by `phase4b_f1_count.py` (1.5 minutes), with B10's limits: labels 0 and 1, at most two
vertices in a subscript, subscripts minimized, queries up to swapping the labels at vertices, one per
orbit as `phase4b_four.least` keeps them.

* **Method.** A graph is a DAG class (the least relabelling that keeps `0..n-1` a topological order)
  with one bidirected edge set per orbit of that DAG's automorphisms; this gives the very representatives
  of `phase4b_four.graphs` (checked on four vertices, all 1 567). An event's minimized subscript keeps
  `X ∩ An_{G_X̄}(v)`, which depends on the directed edges only, so all counts are counts per DAG. The
  queries are counted by Burnside's lemma over the 2^n label flips: a flip fixes an event iff it flips
  none of the event's vertices, and a pair (γ, δ) iff both are unions of its orbits.
* **Checks** [checked]: four vertices give 1 567 graphs, 16 056 units and **12 031 508 part-A
  queries, B10's numbers** (runs #3 and #6 searched exactly that many); on 12 four-vertex graphs the
  counts of parts A and A4 equal those of `phase4b_four`'s own loops with `least`, and on all 1 567 the
  events and units equal `phase4b_four.events`; the graph counts agree with an independent Burnside count
  over all relabellings (543 and 29 281 labelled DAGs, the known numbers).

| | four vertices | five vertices |
|---|---|---|
| DAG classes | 31 | 302 |
| graphs (ADMG classes) | 1 567 | 256 190 |
| units (graph and all-zero first event of γ) | 16 056 | 4 653 110 |
| events per graph: min, median, max | 8, 44, 64 | 10, 86, 130 |
| part A, (1, 1) | 344 588 | 180 840 790 |
| part A, (1, 2) | 5 843 460 | 5 502 027 036 |
| part A, (2, 1) | 5 843 460 | 5 502 027 036 |
| **part A, all** | **12 031 508** | **11 184 894 862** |
| part A per graph: median, max | 7 204, 20 532 | 38 593, 114 345 |
| **part A4, (1, 3)** | **80 324 436** | **139 876 064 132** |
| part A4 per graph: median, max | 40 686, 177 590 | 404 052, 1 868 185 |
| part B's population, (1, 3) + (2, 2) + (1, 4) | 1 127 203 356 | 3 427 375 557 842 |
| of it (2, 2) | 119 805 696 | 208 570 553 772 |
| of it (1, 4) | 927 073 224 | 3 078 928 939 938 |

`(a, b)` is `(|γ|, |δ|)`. Part B draws queries of four events ("other": (1, 3) and (2, 2)) and "linked"
ones of three to five events with γ one event, so its population is the forms (1, 3), (2, 2) and (1, 4).
By number of directed edges, the five-vertex graphs are 34, 240, 1 792, 8 480, 27 124, 53 824, 69 400,
56 784, 29 040, 8 448 and 1 024 for 0 to 10 edges; the output file gives the queries per size.

**New queries.** A query whose events leave out a sink of the DAG only involves the ancestors of its
events, a graph on at most four vertices [argued: every vertex is an ancestor of a sink, and a sink of
no other vertex; the response functions of the other vertices are not read]. Call a query
**irreducible** if it has an event at every sink. Counted by inclusion and exclusion over the sinks
left out:

| form | irreducible, all graphs | all, total-order graphs | irreducible, total-order graphs |
|---|---|---|---|
| (1, 2) | 4 117 747 820 | 2 369 228 800 | 1 959 038 976 |
| (1, 3) | 120 286 984 788 | 67 411 595 264 | 61 183 053 824 |
| (2, 2) | 179 355 537 808 | 100 558 905 344 | 91 266 719 744 |
| (1, 4) | 2 849 509 884 254 | 1 624 400 216 064 | 1 546 886 103 040 |

A **total-order graph** has a directed path through its five vertices (64 DAGs with one topological order
each, so 65 536 graphs). Irreducibility removes only 7 to 25 % of a form; what it buys is that nothing
the four-vertex runs could have searched is searched again.

### F1.2 The cost [estimated]

**What run #6's record holds.** B10's "run #6" is GitHub's run number 7 of `four-vertices.yml`
(id 49374675285, 14 December); number 6 (id 49371100804) was the short test, two shards of 5.4 and
9.7 minutes [checked, from the public API]. Its 20 shards ran 300 to 302 minutes. Times per query
and per graph size are only in the shard files, which need a sign-in; the report the owner gave has
the counts. So the times per part come from the budget: with `b_share` 30, parts A and A4 had the first
210 minutes and part B the last 90, on runners with 4 processors (C3) [assumed: the job logs, which print
`nproc`, need a sign-in], so **part B: about 120 processor-hours for 9 814 400 queries, 44.0 ms a query**,
and parts A and A4 about 280 processor-hours together.

**This server against GitHub** [checked here; `phase4b_f1_calibrate.py`]. Sixteen of run #6's own part-B
tasks (seeds `B10|k|j`, `k`, `j` from 0 to 3; 6 400 queries) took 53.5 ms a query here, so **a GitHub
processor takes about 0.82 times the time of this one** (the tasks took 6 to 51 s each, so this is good
to about 15 %). Part A here: 3.09 s a unit on 40 random units, so in run #6 part A took about 11
processor-hours (3.4 ms a query) and part A4 about 269 (35.6 ms a query, 180 s a unit).

**Five vertices, per query, on GitHub** (the pilot's times, F1.4, times 0.82; the pilot's samples are
small and the times have long tails, so these are good to perhaps 30 %, and B14's to 50 %):

| form, stratum | ms a query |
|---|---|
| (1, 1), (2, 1), from 120 queries each on four random graphs (`forms`) | about 1 |
| (1, 2), A12 | 15 |
| (1, 3), T13 / O13 | 97 / 94 |
| (2, 2), T22 / O22 | 17 / 16 |
| (1, 4), B14 | 824 |
| E: chain, no bidirected edge / three | 20 / 68 |

By graph size there is no trend (F1.4); the form, and how often a query reaches case D, decide.

**The full search** (all queries, irreducible or not), in GitHub processor-hours; a **round** is 20
jobs × 300 minutes × 4 processors = **400 processor-hours** of search (the six-hour limit leaves 55
minutes for setup and for tasks that end late):

| part | queries | processor-hours | rounds |
|---|---|---|---|
| A: (1, 1) | 0.18 billion | 45 | 0.1 |
| A: (1, 2) | 5.5 billion | 23 500 | 59 |
| A: (2, 1) | 5.5 billion | 2 000 | 5 |
| **A, all** | 11.2 billion | **25 500** | **64** |
| **A4** | 140 billion | **3.7 million** | **9 260** |
| B's population: (2, 2) | 209 billion | 970 000 | 2 400 |
| B's population: (1, 4) | 3.1 trillion | 705 million | 1.8 million |

Ten rounds are 4 000 processor-hours. **Not even part A fits**; on four vertices it took 11.

### F1.3 The proposed design: strata, sampling rule, what it can show

**Which queries.** Only irreducible ones (F1.1): the rest are four-vertex queries, which B10 searched
as far as it went (part A complete; part A4 on 5 370 of 16 056 units with `idcStarM` and about
12 300 with `idcStarA`; part B by random samples). Forms (1, 1) and (2, 1) are left out: they **cannot be residual**,
since a residual line-5 pair has `|δ′| ≥ 2` (B9.5: `ctfCheck` never fails on one event) [argued, checked
on four vertices by B9.5; none of the 240 such queries of F1.2's `forms` measurement was residual]. So part A keeps only (1, 2).

**Where the four-vertex suspects were** [checked, from `phase4b_b14.KNOWN` and section B10]. Every one
lay on a total-order graph: B11 on the chain and the chain with `V0 ↔ V3`; the test run's two "B11 with
gamma" suspects on the chain with `V0 ↔ V3` and on `V0 → V1`, `V0, V1 → V2`, `V2 → V3`; B15 on
`V0 → V1 → V2`, `V0, V1, V2 → V3`; sample-2 on the chain. B11's and B15's form is (1, 3) (part A4), and
the "B11 with gamma" ones were (2, 2) (part B). Part A, every query of two or three events, had no
suspect at all, even for `idcStarA`. The searches with `idcStarM` (run #6) found none.

**The strata** (all irreducible; sizes from F1.1; time shares as the default cycle gives them):

| stratum | form | graphs | queries | share of time | draws in 8 rounds | part of the stratum | 3 / draws |
|---|---|---|---|---|---|---|---|
| T13 | (1, 3) | total order, 65 536 | 61.2 billion | 44 % | 51 million | 8.4e-4 | 5.9e-8 |
| T22 | (2, 2) | total order | 91.3 billion | 20 % | 131 million | 1.4e-3 | 2.3e-8 |
| O13 | (1, 3) | the other 190 654 | 59.1 billion | 10 % | 12 million | 2.1e-4 | 2.4e-7 |
| O22 | (2, 2) | the other 190 654 | 88.1 billion | 5 % | 35 million | 4.0e-4 | 8.6e-8 |
| A12 | (1, 2) | all | 4.1 billion | 5 % | 37 million | 9.0e-3 | 8.1e-8 |
| B14 | (1, 4) | all | 2.8 trillion | 15 % | 2.0 million | 7.2e-7 | 1.5e-6 |
| **E** | (1, 3), (2, 2) | the chain `0 → 1 → 2 → 3 → 4` with at most two bidirected edges, 56 | 6 314 280 | about 85 processor-hours, in round 1 | **all** | 1 | |

* **The sampling rule** (`phase4b_five.sample_task`). A task of stratum S in shard k of round r uses
  `random.Random('F1|r|S|k|t')`, `t` its number in that shard; it draws 20 graphs and 20 queries on each.
  A graph is drawn by drawing a DAG of S's family with probability proportional to the number of S's
  queries on its graphs (exact, F1.1), then one of its graphs uniformly. A query is drawn by drawing γ and
  δ uniformly as disjoint sets of events of the form's sizes, and keeping it only if it is irreducible
  and the least of its versions under label flips. Each orbit has exactly one least member, so each query
  of S has the same chance per draw: **a uniform sample of S**, in clusters of 20 on a graph. Rounds and
  shards never repeat a seed; round 0 is for tests.
* **The time shares** come from the cycle `T13:25,T22:64,O13:6,O22:17,A12:18,B14:1` (tasks of each
  stratum per cycle), set so that the time goes 44 / 20 / 10 / 5 / 5 / 15 % at the pilot's speeds.
  Reasons: T13 is B11's and B15's form on their graphs; T22 the form of "B11 with gamma"; B14 gets 15 %
  because five-event queries were never searched with `idcStarM` beyond run #6's 236 062 on four
  vertices, and cost 824 ms a query, eight times T13's; O13 and O22 are the control outside total-order graphs; A12 is
  small since part A never had a suspect.
* **Stratum E** is exhaustive: every irreducible query of forms (1, 3) and (2, 2) on the 56 chain
  graphs with at most two bidirected edges (B11 lay on the four-vertex chain with none and with one),
  840 units, run first in round 1 and split over the shards. Allowing three bidirected edges would add
  120 graphs and about 255 processor-hours (the pilot measured 68 ms a query there against 20 with none),
  most of a round; that is left as an option for after round 1, when E's real cost is known.
* **The search itself is B10's** (`phase4b_four.query`: `decide` with `idcStarM`, the separation
  search on case D, both B11 tests), with one change: if the noise step runs out of memory, the caches
  are emptied and D12's witness search runs, as proposed in B10 ("Run #5's 8 queries out of memory"),
  instead of listing the query as out of memory. Every separation is exact, as before.
* **The schedule.** Round 1 with stratum E, rounds 2 to 8 without; about 3 200 processor-hours.
  Rounds 9 and 10 are in reserve: for a round that loses a shard, or for E with three bidirected edges.
  Each round is a run of its own, with its own report; per round about 6.6 million draws of T13, 16.8
  million of T22, 1.6 of O13, 4.5 of O22, 4.7 of A12 and 0.26 of B14.

**What such a search could show** [argued]:
* a counterexample to R_M: an R suspect (residual for `idcStarM`, nothing separates, neither B11 test
  explains it) is listed and fails the run, as in B10; it is a suspect until decided by hand and in Lean;
* for each stratum with no suspect, that suspects make up less than about `3 / draws` of it (95 %, if the
  draws were independent; they come in clusters of 20 on a graph, so for a mechanism tied to few graphs
  the number that matters is the graphs drawn, about 2.6 million in T13, so each of the 65 536
  total-order graphs about 39 times on average);
* that a mechanism as common as B11's was among four-vertex A4 queries under `idcStarA` (5 404 in 40
  million, 1.4e-4) or as "B11 with gamma" was in part B (115 in 16.6 million) is absent from the strata
  where it would fall: such rates would give hundreds or thousands of suspects;
* for a mechanism as rare as B15 was (one query in the some 62 million A4 queries of runs #3 and #4,
  about 1.6e-8), the chance to see it in T13's 51 million draws is about one half (`1 − e^{-0.8}`);
* stratum E: every irreducible query of its forms on its 56 graphs, decided, as part A was on four
  vertices.

**What it could not show**:
* that R_M holds on five vertices, or anywhere: a sample bounds a frequency, it does not exclude a case;
* anything about mechanisms rarer than the bounds, about the 99.9 % of T13 that is not drawn, or about
  the graphs and forms outside the strata;
* anything about queries outside B10's limits (more than two vertices in a subscript, labels other
  than 0 and 1, more than five events);
* anything new about reducible queries: they are four-vertex queries, searched only as far as B10 went;
* by itself, that the port and Lean agree on what is searched: C5 covers D12's corpus only, and a
  suspect must be confirmed with Lean's `idcStarM`.

### F1.4 The pilot [checked]

Run here under the server's rules: one process, `systemd-run --user --scope -p MemoryMax=2500M`,
`nice -n 19`, `LEAN_NUM_THREADS=1`, the script's own cap of 2 400 MiB, each call under ten minutes
(`phase4b_five.py pilot`, resumable). It runs the design's sampling rule with the seeds
`F1|pilot|S|t`: one graph per task, 32 tasks per sampled stratum, 20 queries each; two units of stratum E
on the chain with no bidirected edge; 400 draws of E's forms on one chain with three bidirected edges
(`E3`); and the reduction check. Output: `verification/phase4b_f1_pilot_output.txt`, raw lines
`phase4b_f1_pilot.jsonl`.

| stratum | graphs | queries | residual | case D | ms a query here | slowest | suspects |
|---|---|---|---|---|---|---|---|
| T13 | 32 | 640 | 579 | 55 | 118 | 16.6 s | 0 |
| T22 | 32 | 640 | 513 | 4 | 21 | 0.2 s | 0 |
| O13 | 32 | 640 | 574 | 44 | 114 | 10.2 s | 0 |
| O22 | 32 | 640 | 474 | 3 | 20 | 0.3 s | 0 |
| A12 | 32 | 640 | 518 | 34 | 19 | 1.0 s | 0 |
| B14 | 32 | 640 | 567 | 60 | 1 003 | 78.8 s | 0 |
| E, two units, no bidirected edge | 1 | 13 944 | 5 796 | 1 734 | 25 | 28.1 s | 0 |
| E3, 400 draws, three bidirected edges | 1 | 400 | 231 | 32 | 82 | 16.0 s | 0 |

* **No R suspect** of any kind (none unexplained, none "R, B11", none "R, B11 with gamma"), no R′
  suspect, no clash, no error, fact (a) never failed, **nothing out of memory**. Every case-D query was
  separated by a joint rescue (1 or 2) or by independent noise; none needed correlated noise or D12's
  generators, and the changed noise step never ran out.
* **Memory**: peak 840 MiB for the whole process (tables, caches and the 5-event queries); a worker in
  the tests below peaked at 129 MiB. The cap of 2 500 MiB per worker, four workers, fits a 16 GB runner.
* **Residual queries are common** on five vertices (74 to 90 % of a sampled stratum) but mostly in case J;
  case D, where the time goes, is 0.5 to 12 %.
* **By graph size** (ms a query here, number of queries in brackets), no trend:

  | directed edges | T13 | T22 | O13 | O22 | A12 | B14 |
  |---|---|---|---|---|---|---|
  | 4 | | | 80 (20) | 9 (20) | | |
  | 5 | 85 (20) | 13 (20) | 71 (80) | 23 (120) | 10 (60) | 578 (40) |
  | 6 | 181 (160) | 22 (80) | 123 (220) | 18 (160) | 31 (160) | 1 310 (140) |
  | 7 | 109 (220) | 19 (260) | 126 (220) | 17 (200) | 16 (320) | 1 301 (200) |
  | 8 | 92 (180) | 21 (180) | 113 (80) | 22 (100) | 13 (100) | 519 (180) |
  | 9 | 50 (40) | 25 (100) | 79 (20) | 27 (40) | | 1 293 (60) |
  | 10 | 125 (20) | | | | | 207 (20) |

* **The reduction check** (F1.1's argument, for the port): on the 8 pilot graphs with two or more sinks,
  100 reducible queries of forms (1, 3) and (2, 2), each also decided on the graph without the sinks it
  leaves out (vertices renumbered): the same class every time (YES 9, L1 14, residual 77).
* **The machinery** [checked]: shard 1 of 20 with only its first E unit, under the start methods
  forkserver and spawn (GitHub's Python 3.14 uses forkserver, v4.432): the same 6 880 queries and counts
  in both, equal to the pilot's second E unit, `tasks run with decider m: 1`; the merge passes on it, and
  fails, as it should, on a missing shard, on a made-up unexplained R suspect, on a task with decider a,
  and on stratum E not done. The workflow's input check and shard command were run here with no task.

**Where the pilot went beyond, or fell short of, what was asked.**
* **More than 200 graphs were used.** The pilot's own graphs are 192 + 2, and the `forms` measurement
  of F1.2 used 4 more. But a first version of the reduction check drew its 100 queries on new random
  graphs, about 100 more; it also found the same class on all 100. I replaced it by the check on the
  pilot's own graphs above, and its result is not used.
* **One task did not finish**: a whole E unit on a chain with three bidirected edges ran more than 9.5
  minutes here and was stopped by the call's timeout; the 400 draws on the same graph (`E3`) replace it.
* The sampled tasks and the two E units ran with an earlier state of `phase4b_five.py`; what changed
  later (the default cycle, E's limit, the `E3` task, the reduction check) does not change their queries.

### F1.5 The workflow, and the inputs

`.github/workflows/five-vertices.yml` ("F1, search on five vertices"), **on the branch
`f1-five-vertices-workflow`, not merged**. It is a new file; `four-vertices.yml` and
`phase4b_four.py` are unchanged. It has the shape of `four-vertices.yml`: a job that checks the inputs,
one job per shard (`timeout-minutes` 355, `python3 -I verification/phase4b_five.py verification shard
...`), and a job that merges the shard files and fails on an unexplained R suspect, a clash, an error, a
missing shard, a task with another decider than m, or stratum E not complete. GitHub lists a
`workflow_dispatch` workflow only once its file is on the default branch, so it can be started only
after the merge, which is the owner's.

Inputs (defaults in brackets): `shards` [20], `budget` minutes [300], `round` [0, a test], `exhaustive`
[no], `e_units` [0 = all], `strata` [`T13:25,T22:64,O13:6,O22:17,A12:18,B14:1`], `mem_mb` [2500].

1. **A short test** (minutes): `shards` 2, `budget` 5, `round` 0, `exhaustive` yes, `e_units` 1,
   `strata` as given, `mem_mb` 2500. The merge's last line must read `F1: 2 shards, rounds ['0'], stratum
   E 2 of 2 units: no R suspect that the B11 tests do not explain, no clash`, and the report must show
   `tasks run with decider m` and no other decider.
2. **Round 1**: `shards` 20, `budget` 300, `round` 1, `exhaustive` yes, `e_units` 0, `strata` as given,
   `mem_mb` 2500. Stratum E is 840 units, 42 a shard, about an hour of each shard.
3. **Rounds 2 to 8**, one at a time: `shards` 20, `budget` 300, `round` 2 (then 3, ..., 8),
   `exhaustive` no, `e_units` 0, `strata` as given, `mem_mb` 2500.

Never type a round number twice: the draws would repeat. After each round, the lines I need are the
merge's last line, the lines `X queries`, `X seconds` and `X slowest query` for each stratum, `units of
E`, `noise step out of memory` and `worker peak MiB`, and every listed suspect, clash, error and query
out of memory.

### What was not done

No run on GitHub, no merge of the workflow, no Lean, and nothing in B10's script or workflow changed.
The reducible queries are not searched again; extending E, or the strata, is for after round 1.

### F1.6 Round 1, as it stands (the owner's run 50850036332; unit F2, v5.4)

`five-vertices.yml` reached `main` with commit `eb17d59` (under v5.3). GitHub run number 1
(50842404854, success) was the short test of F1.5; **round 1 is run number 2, id 50850036332**
(21 December, 16:47 to 22:28 UTC), with F1.5's inputs for round 1 (each shard file says round 1,
the default strata, `mem mb` 2500, decider m; start method forkserver in all 20 shards). The report
artifact (`five-vertices-report`, expires 21 March 2027) was fetched here with the server's git
credentials; the merge's output is kept as `verification/phase4b_f1_round1_report.txt` [checked: the
numbers below are its numbers, or the shard files' where said].

**Verdict. The merge failed, for two reasons only: stratum E is incomplete (828 of 840 units) and 9
items ran out of memory. No R suspect** (nothing unexplained, none explained by either B11 test),
**no clash, no error**, fact (a) never failed, the reduction check found nothing, and every task that
ran used decider m (49 122). Round 1 is therefore not complete: E is not "every query decided" until
its 12 units are run, and the 9 items are not searched.

| stratum | queries | residual | case D | ms a query | slowest query | 3 / draws |
|---|---|---|---|---|---|---|
| E (828 of 840 units) | 6 205 524 | 3 286 548 | 470 291 | 105.8 | 517 s | (exhaustive, incomplete) |
| T13 | 3 768 000 | 3 404 783 | 272 828 | 89.2 | 1 001 s | 8.0e-7 |
| T22 | 9 441 200 | 7 520 616 | 50 114 | 15.3 | 18 s | 3.2e-7 |
| O13 | 882 800 | 783 483 | 67 064 | 75.0 | 289 s | 3.4e-6 |
| O22 | 2 474 800 | 1 899 313 | 15 335 | 12.9 | 7 s | 1.2e-6 |
| A12 | 2 608 000 | 2 076 411 | 152 249 | 11.7 | 26 s | 1.2e-6 |
| B14 | 142 800 | 124 407 | 11 947 | 1 167.6 | 5 104 s | 2.1e-5 |

* **How case D was separated** (all strata): by a joint rescue at one vertex 833 262 times and at two
  136 348 times, by independent noise 63 224 times, by correlated noise only **6 913** times (E 6 527,
  T13 280, O13 99, B14 7), and **only by D12's generator W1, 77 times** (B14 70, T13 7): these are
  **R′ suspects** (B8.5), listed whole in `verification/phase4b_f1_round1_rprime.jsonl` (shard, stratum,
  generator, graph, γ, δ, line-5 pair). The stratum of each row is read off its form: B14 is the only
  stratum of form (1, 4), and the report's counts by stratum leave T13 for the seven of form (1, 3).
  **They are not analysed here**; that is a later unit. The noise step ran out of memory 77 times and
  went on to D12's witness search, as designed (F1.3); none of those is lost.
* **The time** [from the report]: about 398 processor-hours on GitHub, as planned for a round. E took
  656 480 s, **about 182 processor-hours, twice F1.3's estimate of 85** (106 ms a query against the
  pilot's 20 to 68, times 0.82). Of the sampled strata's 776 131 s, T13 had 43 %, T22 19 %, O13 9 %, O22
  4 %, A12 4 % and B14 21 %, against the planned 44 / 20 / 10 / 5 / 5 / 15 %. Memory: worker peak 2 476
  MiB (the maximum over the shards) at the cap of 2 500.
* **Bounds.** For the sampled strata the last column is F1.3's bound after one round; they are about
  eight times weaker than F1.3's figures for eight rounds, as expected.

**The 12 units of E not done** [checked, from shard 7's file]. All 12 are in shard 7, whose 42 units
(every 20th of E's 840 from the 8th, `e_units()[7::20]`) took the whole budget: 30 done (73 479 s, 2 450
s a unit; shard 0 did its 42 in 34 036 s), no sampled task started.
* **9 never started, for lack of time**: the budget ran out before they were reached (tasks start in
  order, so these are the last nine, positions 33 to 41 of the shard). In the form (position, E's index,
  bidirected edges of the chain `0 → 1 → 2 → 3 → 4`, first event of γ, written (vertex, subscript,
  value)):
  33, 667, `1↔3, 2↔4`, `(3, ((0, 0),), 0)`; 34, 687, `1↔3, 3↔4`, `(4, ((1, 0),), 0)`;
  35, 707, `1↔4, 2↔3`, `(1, ((0, 0),), 0)`; 36, 727, `1↔4, 2↔4`, `(3, ((0, 0),), 0)`;
  37, 747, `1↔4, 3↔4`, `(4, ((1, 0),), 0)`; 38, 767, `2↔3, 2↔4`, `(1, ((0, 0),), 0)`;
  39, 787, `2↔3, 3↔4`, `(3, ((0, 0),), 0)`; 40, 807, `2↔4`, `(4, ((1, 0),), 0)`;
  41, 827, `3↔4`, `(1, ((0, 0),), 0)`.
* **3 started and given up, for lack of time**: still running 40 minutes after the budget, when the
  shard stops (`tasks given up: 3`). The shard file does not say which. What is known [checked]: they
  are among the first 33 positions, not among the 11 that have a row in the shard's list (those
  finished), and their queries add up to 29 541, the difference between the 33 units' 290 455 queries and
  the shard's 260 914; of the possible mixes of E's unit sizes (7 342, 8 585, 10 478 queries) only one
  gives 29 541: **one unit whose γ starts with `(3, ((0, 0),), 0)` and two whose γ starts with
  `(1, ((0, 0),), 0)`**. That leaves 605 triples. Stage 2 of the rerun (below) settles which, by also
  matching the shard's residual and case-D counts. Together the 12 units have 108 756 queries, exactly
  E's 6 314 280 less the 6 205 524 searched.

**The 9 items out of memory** [checked, from the shard files], all in B14, all at the cap of 2 500 MiB:
* **5 whole tasks** (20 graphs × 20 queries each, 2 000 queries): the MemoryError came outside a query's
  own handler, so the task's counts are lost and none of its queries is counted above; seeds
  `F1|1|B14|1|20`, `F1|1|B14|5|1`, `F1|1|B14|6|20`, `F1|1|B14|8|4`, `F1|1|B14|11|6` (round, stratum,
  shard, task). Where in the task it ran out is not recorded.
* **4 single queries**, γ one event, δ four: each was residual and in case D, and ran out in the
  separation search (B14's case D, 11 947, is 4 more than the sum of its ways of separating):
  * shard 10: pa `[[], [], [0, 1], [0, 1, 2], [0, 1, 2, 3]]`, bi `0↔1, 0↔2, 0↔4, 1↔2, 2↔4`,
    γ `[(1, (), 0)]`, δ `[(4, ((1, 0), (2, 0)), 0), (4, ((1, 0), (2, 1)), 1), (4, ((1, 1), (2, 0)), 0), (4, ((3, 0),), 1)]`;
  * shard 6: pa `[[], [0], [0, 1], [0, 1, 2], [0, 2, 3]]`, bi `0↔1, 0↔2, 0↔3, 0↔4, 1↔2, 2↔4, 3↔4`,
    γ `[(0, (), 0)]`, δ `[(4, ((0, 0),), 0), (4, ((0, 1),), 0), (4, ((0, 1), (1, 0)), 0), (4, ((1, 0),), 0)]`;
  * shard 8: pa `[[], [0], [0, 1], [0, 1], [1, 2, 3]]`, bi `0↔1, 0↔2, 0↔3, 0↔4, 1↔2, 1↔3, 2↔3, 2↔4`,
    γ `[(1, ((0, 0),), 0)]`, δ `[(4, (), 0), (4, ((0, 0), (2, 0)), 1), (4, ((1, 0), (2, 1)), 0), (4, ((1, 1),), 0)]`;
  * shard 8: pa `[[], [0], [0, 1], [0, 1, 2], [1, 2, 3]]`, bi `0↔4, 1↔4, 2↔4, 3↔4`,
    γ `[(1, ((0, 0),), 0)]`, δ `[(4, ((0, 0),), 0), (4, ((1, 0),), 1), (4, ((1, 0), (2, 0)), 1), (4, ((1, 1),), 0)]`.

**The rerun here** (`verification/phase4b_f2.py rerun`, started 22 December 2026, 05:23 UTC, not
finished when v5.4 was tagged). One process under the server's rules, `systemd-run --user --scope
--unit pdc-f2-rerun -p MemoryMax=3200M nice -n 19 env LEAN_NUM_THREADS=1`, each item in a fresh worker
(forkserver) with an address space of 2 900 MiB, one at a time, into `verification/phase4b_f2_rerun.jsonl`
with the log `phase4b_f2_rerun.log`, both uncommitted until done; it resumes where it stopped if
started again. The search is round 1's (`phase4b_five.run`, decider m); a task's seed gives the same
draws as on GitHub. Stages: (1) the 9 memory items; (2) shard 7's 33 started units counted without the
separation search (queries, residual, case D; the search and the B11 tests replaced by a stub, which
does not change these counts), and the triples that match shard 7's counts; (3) the 9 units that
never started, then the given-up ones (the triple, or every unit of every matching triple if there is
more than one). The server has 2 processors and 3.9 GB, and B9.6's count runs beside it; an item that
needs more than 2 900 MiB is listed as out of memory again, and only for such items is a GitHub input
with a higher cap and fewer workers worth proposing. Recording the result is a later unit: F1.8
(unit H1, v5.7).

### F1.7 Rounds 2 to 4, and the stop after four rounds (unit G2, v5.6)

**The owner stops the search after round 4** (of F1.3's eight rounds and two in reserve). Rounds 5
to 10 are not run, and `five-vertices.yml` is not started again in this phase.

**The runs.**
* **Round 2** is GitHub run number 3 (id 50977784212), and **round 3** is run number 4 (id 51070972452).
  G1 fetched their report artifacts and used them for its R′ rows (`docs/design-b9.md`, section 13.1).
  Their counts are recorded here for the first time.
* **Round 4** is run number 5 (id 51151956080), from 22 December, 19:41, to 23 December 2026, 01:08
  UTC. The run succeeded.
  * The owner downloaded its report artifact (id 17614111445) in the browser. It was checked here: all
    20 shard files say round 4, and the merge line reads `F1: 20 shards, rounds ['4']: no R suspect
    that the B11 tests do not explain, no clash; 13 out of memory`.
  * A first download turned out to be round 3's artifact, byte for byte, and was not used.
* All rounds use F1.5's inputs and decider m. Rounds 2 to 4 have no stratum E.

**Round 4's verdict** [checked: the owner's numbers, and the report's]:
* **No R suspect** that the B11 tests do not explain, none that they do, **no clash, no error**, and
  nothing found by the reduction check.
* **122 R′ suspects** (B14 98, T13 21, O13 3), and 647 queries separated only by correlated noise.
* **13 items out of memory**, not searched: 5 whole B14 tasks of 400 queries each and 8 single
  B14 queries.
* Worker peak 2 475 MiB, at the cap of 2 500.

**The four rounds** [checked: `verification/phase4b_g2.py strata`, recorded in
`phase4b_g2_output.txt`; each figure is the sum of the shard files' counts]:

| | round 1 | round 2 | round 3 | round 4 |
|---|---|---|---|---|
| queries of the sampled strata | 19 317 600 | 32 356 800 | 31 885 600 | 30 142 000 |
| of them in case D | 569 537 | 953 298 | 939 563 | 887 394 |
| separated only by correlated noise | 386 | 720 | 642 | 647 |
| **R′ suspects** (W1 only) | 77 | 130 | 123 | 122 |
| **noise step out of memory** | 77 | 130 | 123 | 122 |
| tasks / single queries out of memory | 5 / 4 | 3 / 8 | 5 / 6 | 5 / 8 |
| processor-hours (all strata) | 398 | 395 | 394 | 395 |

* Round 1 also has stratum E: 6 205 524 queries, of which 6 527 were separated only by correlated noise.
  It also has its 12 missing units and its 3 tasks given up (F1.6).
* All 22 single queries out of memory in rounds 2 to 4 are five-event (B14) queries except one of form
  (1, 3) in round 2. All 13 tasks out of memory are B14 tasks.

**The R′ suspects are what the memory cap left behind** [checked].
* In each of the 80 shard files, the count `noise step out of memory` equals the number of R′ rows.
* This follows from F1.3's one change to B10's search: a query whose noise step runs out of memory
  goes on to D12's witness search, which finds W1. So such a query gets the R′ tag although the
  correlated noise was never completed on it.
* Unit G2 (`docs/design-b9.md`, section 14) tested B8.2's correlated noise on all 452 R′ rows of
  rounds 1 to 4. **It separates every one of them.** So none is an R′ suspect in the sense of B8.5.

**Bounds per sampled stratum over rounds 1 to 4.**
* What they bound: no R suspect was found in any stratum. If the draws were independent, the share of
  R suspects in a stratum would then be below 3 / draws, at 95 %. The draws come in clusters of 20
  queries on one graph (F1.3), so the bounds are somewhat optimistic.

| stratum | round 1 | round 2 | round 3 | round 4 | draws in 4 rounds | 3 / draws | F1.3's bound for 8 rounds |
|---|---|---|---|---|---|---|---|
| T13 | 3 768 000 | 6 262 400 | 6 180 000 | 5 838 400 | 22 048 800 | 1.4e-7 | 5.9e-8 |
| T22 | 9 441 200 | 15 817 200 | 15 549 600 | 14 727 600 | 55 535 600 | 5.4e-8 | 2.3e-8 |
| O13 | 882 800 | 1 476 000 | 1 456 800 | 1 375 200 | 5 190 800 | 5.8e-7 | 2.4e-7 |
| O22 | 2 474 800 | 4 158 800 | 4 115 200 | 3 880 800 | 14 629 600 | 2.1e-7 | 8.6e-8 |
| A12 | 2 608 000 | 4 399 200 | 4 345 200 | 4 094 800 | 15 447 200 | 1.9e-7 | 8.1e-8 |
| B14 | 142 800 | 243 200 | 238 800 | 225 200 | 850 000 | 3.5e-6 | 1.5e-6 |

* The bounds are about 2.4 times weaker than F1.3's figures for eight rounds: the four rounds drew
  about 0.43 of the queries planned for eight (round 1 spent half its time on E).
* Stratum E (round 1) is exhaustive. It is complete only once F2's rerun has run its 12 missing units
  and its 9 memory items. [Since H1, F1.8: E is complete, 840 of 840 units. The 9 memory items are all
  B14, not E; 6 of them ran out of memory again.]
* The items out of memory of rounds 2 to 4 are not searched: 13 tasks (5 200 queries) and 22 single
  queries. They are left as they are.

**What the four rounds show, and what they do not.**
* **They show** that on five observed vertices, in these strata and with labels in {0, 1}, no
  counterexample to R_M was found in 113.7 million sampled queries and E's 6.2 million. A counterexample
  in a stratum would have to be rarer there than the bounds above.
* **They do not show** that R_M holds on five vertices, nor anything about the parts of the strata that
  were not drawn, about mechanisms rarer than the bounds, or about the items out of memory.
* Not recorded here: F2's rerun (round 1's E and memory items) and B9.6's count. Both are left to the
  next unit. [Recorded in H1: F1.8, and `docs/design-b9.md`, section 12.]

### F1.8 F2's rerun, finished: stratum E complete (unit H1, v5.7)

The rerun of F1.6 finished on 23 December 2026 at 02:30 UTC, after about 21 hours. Its raw lines are
`verification/phase4b_f2_rerun.jsonl` (54 lines), its log `phase4b_f2_rerun.log`, and the summary
`phase4b_f2.py report` is recorded in `phase4b_f2_output.txt`. The report, as committed at v5.4, could
not name the given-up units: it read the sampling table without loading it (a TypeError). H1 fixes
that with one line; no number changes.

**Verdict** [checked]. **No R suspect** (none unexplained, none explained by either B11 test), **no
clash, no error, no R′ suspect**, fact (a) never failed, and every item ran with decider m. **Stratum E
is complete: 840 of 840 units**, every query decided and every case-D query separated. **6 of the 9
memory items ran out of memory again** at 2 900 MiB and are still not searched.

**Which 3 units were given up** [checked]. Stage 2 counted the 33 started units of shard 7 without the
separation search: 290 455 queries, 154 425 residual, 20 996 in case D. Shard 7's own counts leave
29 541, 16 602 and 2 898 for the given-up units. **Exactly one triple** of the unlisted started units
matches all three: positions 29, 30 and 32 (E's units 587, 607 and 647; chain `0 → 1 → 2 → 3 → 4`
with `1↔2, 2↔4`, `1↔2, 3↔4` and `1↔3, 2↔3`; γ starting `(1, ((0, 0),), 0)`, `(3, ((0, 0),), 0)`,
`(1, ((0, 0),), 0)`, as F1.6's size argument required). When they were run in full in stage 3, each gave
the same three counts as in stage 2 (10 478 / 5 768 / 1 205, 8 585 / 4 864 / 506, 10 478 / 5 970 /
1 187). The identification rests on F1.6's reading of the shard (tasks start in order, so the 33 are
the first positions) and on the match being unique; there is no direct record of which units ran.

**The 12 units of E** (the 9 that never started, positions 33 to 41, and the 3 given up):

| | queries | residual | case D | rescue 1 | rescue 2 | noise | correlated noise only | R / R′ / clash / error |
|---|---|---|---|---|---|---|---|---|
| the 12 units | 108 756 | 59 670 | 8 880 | 5 592 | 1 829 | 1 379 | 80 | 0 / 0 / 0 / 0 |
| E in round 1 (828 units) | 6 205 524 | 3 286 548 | 470 291 | | | | 6 527 | 0 / 0 / 0 / 0 |
| **E, all 840 units** | **6 314 280** | **3 346 218** | **479 171** | | | | **6 607** | **0 / 0 / 0 / 0** |

* The 12 units' queries are exactly the 108 756 that F1.6 said were missing; with round 1's 828 they
  give E's 6 314 280.
* Time here: 65 164 s for the 12 (599 ms a query; the slowest query 1 375 s), the larger units
  5 600 to 10 100 s each. Peak 946 MiB a unit.
* The 80 queries separated only by correlated noise are listed in the recorded output; 40 of them
  are in unit 29.

**The 9 memory items** (B14, each in its own worker at 2 900 MiB, against round 1's 2 500):

| item | result |
|---|---|
| query of shard 10 | **settled**: residual, case D, separated by rescue 1 (765 s, 2 177 MiB) |
| query of shard 6 | **settled**: residual, case D, separated by rescue 1 (705 s, 2 641 MiB) |
| query of shard 8, bi `0↔1, 0↔2, 0↔3, 0↔4, 1↔2, 1↔3, 2↔3, 2↔4` | **out of memory again** in the separation search (residual, case D) |
| query of shard 8, bi `0↔4, 1↔4, 2↔4, 3↔4` | **out of memory again** in the separation search (residual, case D) |
| task `F1|1|B14|1|20` | **done**: 400 queries, 364 residual, 31 case D, all separated by rescue 1 |
| task `F1|1|B14|6|20` | **done except one query**: 400 queries, 351 residual, 41 case D: rescue 1 37, noise 2, rescue 2 1, and 1 out of memory |
| tasks `F1|1|B14|5|1`, `F1|1|B14|8|4`, `F1|1|B14|11|6` | **out of memory again** as whole tasks (1 200 queries, none counted) |

* The query of task `6|20` that ran out of memory was not known before, because round 1 lost the whole
  task: pa `[[], [0], [0, 1], [0, 2], [1, 2, 3]]`, bi `0↔1, 0↔2, 0↔3, 0↔4, 1↔2, 3↔4`, γ `[(1, (), 0)]`,
  δ `[(4, ((0, 0), (3, 0)), 0), (4, ((1, 1), (2, 0)), 0), (4, ((1, 1), (3, 1)), 1), (4, ((2, 1),), 0)]`.
* So round 1 still has 3 whole B14 tasks (1 200 queries) and 3 single B14 queries out of memory. They
  are in the same position as the 13 tasks and 22 queries of rounds 2 to 4 (F1.7): not searched, and
  left as they are. They need more than the 2 900 MiB of address space this server could give one
  worker (3.9 GB in all). The way would be a GitHub run with a higher cap and fewer workers, as F1.6
  said. That is the owner's decision; nothing is proposed or started here.
* The 804 B14 queries searched here leave the bound of F1.7 for B14 at 3.5e-6.

**What follows.** Round 1's stratum E is complete and exhaustive, with no R suspect, clash or error:
on the 56 chain graphs `0 → 1 → 2 → 3 → 4` with at most two bidirected edges, every query of the
stratum (F1.3) is decided, and every residual query in case D is separated. That is a statement about E's
6 314 280 queries, labels in {0, 1}, with the Python ports; it proves nothing in Lean and says nothing
about the sampled strata beyond F1.7's bounds.

## Progress

* `v4.366`: this note, with check D11 (`verification/phase4b_open_split.py` and its
  output). Stopped for the owner's approval.
* `v4.367`: the owner's answers to section 10 recorded. Phase V comes before any 4b code.
* `v4.405`, unit B1: **check D12**, the oracle of section 3.6
  (`verification/phase4b_oracle.py`, output `phase4b_oracle_output.txt`; about 10 minutes).
  Phase V was closed at v4.404.
  * **The corpus:**
    * D9's 1 209 queries;
    * 37 608 queries on three observed vertices: every ADMG, two or three events, at most
      two subscript vertices per event, labels in `{0, 1}`, up to renaming vertices and
      swapping the labels at a vertex.
  * **The verdicts of `decide`** (section 3.5, line 4 as T1) [checked]:

    | corpus | YES: line 5 | value 1 | value 0 | vacuous | NO: L1 | L2 | residual |
    |---|---|---|---|---|---|---|---|
    | D9 | 464 | 144 | 343 | 0 | 165 | 7 | 86 |
    | three vertices | 3 337 | 2 172 | 5 778 | 1 418 | 16 614 | 156 | 8 133 |

  * **No query is open.** Every NO, residual or not, has an explicit pair of models,
    checked in exact arithmetic on the original query: the same P\* (every intervention on
    observed vertices, every value), positive observed laws, δ possible in both, different
    conditionals. So R holds on the corpus, and every verdict of L1 and L2 is confirmed
    by a witness too.
  * **Every YES value is right:** 25 146 comparisons with the direct conditional in random
    binary models, through the final pair (1 215 more where δ has probability 0 in the
    model).
  * **The order of S2 and S4** never changes the verdict (four random orders per query).
    **T3** never moves a set where no single event moves.
  * **The line-4 candidates of section 4** [checked]:
    * T0 (no S2) differs from T1 on one D9 query, where S2 is needed (as E2);
    * T2 (the merged graph, with the conditioning set) says NO on 201 queries where T1
      says YES, and **YES on 4 queries that have a witness**. So T2 is not only unproved
      but unsound. The smallest: the chain `V0 → V1 → V2` without latents,
      `P(V0 = 0 | V1 = 0, V2_{v0=0} = 0)`. On 3 of the 4, D9's own implementation of
      reading m (`phase4_checks.idcstar`) returns a wrong value in some of 20 random
      models;
    * T2′ (without the conditioning set) says YES on 313 queries that have a witness, as
      `g4_witness` predicts.

    This confirms T1 (question 3).
  * **The generators.** The first run, with W1 (value sets one larger than the labels) and
    W3, left 27 residual queries of the three-vertex corpus open. Two additions closed
    them. Both only propose models; every witness is verified exactly.
    * **W1+**, value sets two larger than the labels. δ can force a vertex away from its
      only label, as in D11's (0, 3): `V1 = 0` and `V1_{v0=0} = 1` force `V0 ≠ 0`. With
      `V0` binary that is `V0 = 1`, and the query is identifiable; the witness needs a
      third value.
    * **W4, latent swaps** (`w4_models`). A uniform latent bit `U` on the edge between `v`
      and its parent `w`. `v`'s response at one argument `x` reads `U`, and `w`'s response
      permutes its values other than `x_w` when `U = 1`. The second model swaps `v`'s two
      laws at `x`. P\* is kept: every term of P\* in which `v` reads `x` has `w = x_w` or
      `w` intervened on. 18 residual queries need it, among them the smallest open one,
      `P(V2 = 0 | V0 = 0, V1_{v0=1} = 0)` on `V0 → V1`, `V0 ↔ V1`, `V0 ↔ V2`. Couplings
      at one vertex (W1) cannot reach these, and the chain models (W3) are degenerate on
      them, since γ does not read the chain.

    W2 was not needed.
  * **For M12** [analysis]. The witnesses that W4 finds use a third value of the parent
    and the latent it shares with its child. The chain construction of route 1 (section
    6) has neither, so a proof of R along that route must add both. Section 6's two
    routes stand; W4's pattern is a third candidate to try first on paper.
  * Stopped for the owner's review: D12 has run. B2–B4 (the Lean of lemmas N, T, L1, L2
    and the amended IDC\*) come next.
* `v4.406`: **check D13, the binary question on D12's queries**
  (`verification/phase4b_binary.py`, output `phase4b_binary_output.txt`; about 11 minutes),
  asked by the owner after the review of D12. Every query that needed W1+ (a third value)
  is decided with every value set of size exactly two.
  * **The list.** D12 is replayed with the same random stream, so each NO query gets the
    witness it got in D12's run: 57 queries needed W1+ (4 of D9, 53 of the three-vertex
    corpus).
  * **The certificates for two values** [checked]:
    * *binary YES*, by a case split on at most three variables `S` (actual-world vertices
      or variables of the check). With two values, `P(q)` is the sum over the values `s` of
      `S` of `P(q ∧ S = s)`. Each case is 0 (zeroQ), γ follows from it (S2), or the check
      passes on it; or exactly one case is not zeroQ, and then `P(γ | δ) = P(γ | δ ∧ S = s)`
      in every binary model and `decide` says YES on that case. Both the check and `decide`
      are sound for every set of values, so for two values too. Every YES value, computed
      from P\*, agrees with the direct conditional in random binary models.
    * *binary NO*: W1 with every value set `{0, 1}`, verified as in D12.
  * **The result on the 57:**

    | binary YES | binary NO (witness) | open for two values |
    |---|---|---|
    | 34 | 15 | 8 |

    So 34 queries are identifiable when every value set has two values, and not
    identifiable with three (D12's witness).
  * **Suspected finding on the binary question** [checked; hand].
    * *Revised at v4.411 (check C2, the owner's rule).* Only a query with a **positive,
      identified value** with binary values counts. A query whose conditional is 0 in
      every binary model, because the values are exhausted, is **trivial** and does not
      count. C2 sorts the 34: **31 non-trivial, 3 trivial**. The finding below rests on the
      31.
    * **Claimed problem.** Identifiability for every set of values (the reading of phase
      4's `ctfCheck_iff` and of 4b) and identifiability with binary values differ for
      conditional queries: 31 of D12's queries have a positive value, identified from P\*,
      when every value set has two values, and are not identifiable with three. The
      mechanism is the one of D11's (15, 3): when the labels of a vertex use both of its
      values, a case split over that vertex is exhaustive, and δ can force the vertex to
      the other value. With a third value, neither holds.
    * **Smallest example among the 57**: `V0 → V1`, `V0 ↔ V2`,
      `P(V2 = 0 | V1 = 0, V1_{v0=0} = 1)`, residual in D12. With binary `V0` [hand], δ
      forces `V0 = 1`, so δ is `V0 = 1, V1_{v0=1} = 0, V1_{v0=0} = 1`. `V1`'s response
      function is independent of `(V0, V2)`, so its factor cancels and the query is
      `P(V2 = 0 | V0 = 1)`. With three values δ allows `V0 ∈ {1, 2}`, weighted by the
      response-function probabilities at two arguments, which P\* does not determine; D12
      has the witness.
    * **Smallest example among all NO queries of D12** (part (c)): `V0 → V1`, no latents,
      the query `P(V1 = 0, V1_{v0=0} = 1 | V1_{v0=1} = 1)`. With binary `V0` its
      numerator is 0 in every model [hand]: `V1 = V1_{v0=V0}` is one of the two conditioned
      copies, with the other value. So the conditional is 0. With three values the check
      fails on the numerator `P(V1 = 0, V1_{v0=0} = 1, V1_{v0=1} = 1)`, so by the Lean
      theorem `ctfCheck_complete` that single query is not identifiable for some sets of
      values, while it is 0 with binary values. This does not use conjecture R.
      *By the rule of v4.411 this example is **trivial** (the value is 0 by exhaustion) and
      is not a finding; the earlier claim "already for single queries" rested on it and is
      withdrawn.*
    * **What is checked.** Every YES certificate is a proof from sound steps, and its value
      agrees with the direct conditional in random binary models; every three-value NO has
      D12's exactly verified witness.
    * **Strongest argument that this is not a finding.** The sources state their
      theorems for arbitrary finite domains, so nothing in them is contradicted. That
      restricting the domains changes identifiability is a plausible folklore fact. What
      is new here, if anything, is only how common it is. Part (c) finds a binary-YES
      certificate for 660 of D12's 25 161 NO queries (177 L1, 483 residual, none L2),
      every value confirmed; *these 660 have not been sorted into trivial and non-trivial
      (v4.411), so they are not counted as findings.*
  * **Open for two values:** 8 of the 57 have neither certificate. W3 and W4 need a third
    value, so they do not apply.
  * **W4 in the literature** [source search, not exhaustive]. The non-identifiability
    constructions found are bit-parity models (SP08's hedge proof and the work that cites
    it), changes of the coupling of response functions (Balke–Pearl response functions,
    canonical SCMs, twin networks) and the chain models of CLB21. None has W4's pattern:
    a latent bit shared by a parent and its child, the parent permuting its values other
    than the one the child reads, and the child reading the bit at that one argument. So
    W4's construction was not found in the literature; this does not show that it is new.
  * Nothing here contradicts R: R is about every set of values, and D12's witnesses stand.
    B2 starts next.
* `v4.407`, unit B2: **lemmas N and E in Lean**, `Ctf/NoiseTransfer.lean` (704 lines; the
  name `Ctf/Noise` was taken by phase V's noise models).
  * **Cells.** Under an intervention `x`, the units whose potential responses are the full
    vector `t` have weight `∏ v, fac M x t v` (`cell_eq_prod`); the observed law under `x`
    (`pobs`) sums the cells over the latents. Agreement on P\* is agreement of `pobs`
    under every intervention on observed vertices (`agree_iff_pobs`).
  * **Lemma N** (`noisy U ε hε M`): every observed vertex, with probability `ε`, uses a
    uniformly random response function. A noisy cell is a combination of cells of `M` with
    the noisy vertices intervened on, with weights that do not depend on the model
    (`cell_noisy`, `pobs_noisy`), so agreement passes (`agree_noisy`). For `ε ≠ 0` the
    observed law is positive (`marginal_noisy_ne_zero`), and with root latents an observed
    event that holds on some unit has positive probability (`prob_noisy_ne_zero`).
  * **Continuity**, stated along `ε = 1/(n + 1)` (`noisyN`, `tendsto_prob_noisyN`) rather
    than on `𝓝[>] 0` as section 5.2 wrote, so that the bound `ε ≤ 1` is part of the
    sequence. It follows from M7b's noise bounds. Its use: two different conditionals stay
    different, and their conditions possible, for small noise (`eventually_div_ne`).
  * **Lemma E** (`not_idcCond_enlarge`, as stated in section 5.2): embeddings
    `β v ↪ β' v` lift response functions (`liftResp`); the query keeps its probability
    (`prob_lift_instF`), agreement passes (`agree_lift`), and noise restores positivity.
    It needs no root latents.
  * All standard axioms (`verification/AxiomCheck.lean`).
* `v4.408`, unit B3: **lemmas T, L1 and L2 in Lean**, `Ctf/CondExact.lean` (598 lines).
  * **The named unit** (`nUnit`, `holds_nUnit`): a query that is not `zeroQ` holds on one
    unit whose values are the names of the check, M8's named unit without the chain.
  * **Value sets that keep a witness** (`EnlT`, `enlInterp`, `enlE`): `β ⊕ Fresh`, with an
    interpretation that agrees with the witness on its labels and gives the other labels
    fresh values. The named unit of a part `S` embeds so that `S` holds (`holds_enl`), and
    the witness's models, lifted along `inl`, keep their probabilities (`prob_enl`). This
    is the enlargement that risk 4 expected; it needs no separate use of lemma E.
  * **Lemma T** (`RatioStep`, `idcCond_iff_of_step`), as section 3.3, with root latents and
    δ not `zeroQ`. `RatioStep` names the two pairs (`γ δ γ₁ δ₁`) and asks the conditional
    under every injective interpretation (S2 needs injectivity, through the check's
    soundness). Line 4's step is one (`ratioStep_step4`).
  * **S2** (`impliedB`, `dropImplied`, `ratioStep_dropImplied`): an event of γ is dropped
    when its subscript sets its vertex to its value, or the check of the rest of the query
    gives its variable the constant `e.val`; the events are tested in order, each against
    the current rest. `dropImplied` is defined here rather than in B4, since its lemma is
    here.
  * **L1** (`idcCond_iff_of_check_delta`) and **L2** (`not_idcCond_of_check_joint`), as
    section 5.2; L2's countermodels are the enlarged, noisy ones.
  * **Transfer along `Sim`** (`ctfIdentifiableCond_of_sim`), for the `exo` forms of B4.
  * All standard axioms.
* `v4.409`, unit B4: **the amended IDC\* in Lean**, `Ctf/IdcAmended.lean` (316 lines), the
  witness `Examples/IdcStar153.lean` (303 lines), and the sanity table
  `verification/SanityPhase4b.lean` (output `sanity_phase4b_output.txt`).
  * **The algorithm** (`idcStarAN`, `idcStarA`, fuel `δ.length` as for `idcStar`): line 1
    (δ `zeroQ`: YES), S2 (`dropImplied`), line 3 on the result (`γ′ ∧ δ` `zeroQ`, or
    `γ′ = ∅`: YES), line 4 (`test4`, `step4` on `(γ′, δ)`), line 5 (`line5A`, the check on
    `γ′ ∧ δ` and on δ). Two choices differ from section 3.5's text: `zeroQ` is tested on
    `γ′ ∧ δ` after S2 rather than on `γ ∧ δ` before it (so that L2 gets its hypothesis
    for the pair it is applied to), and when the fuel runs out, line 5 is applied at once.
    Neither theorem uses the fuel being enough.
  * **`line5Pair`** is the pair line 5 receives, and **`Residual γ δ`** says that the check
    fails on δ and on `γ ∧ δ`; the theorems apply it to `line5Pair`.
  * **Soundness** (`idcStarA_sound`): identifiability goes back along every step
    (`RatioStep.idcCond_back`), and the answers of lines 1 and 3 are sound
    (`idcCond_of_zeroQ_delta`, `idcCond_of_zeroQ_joint`, `idcCond_nil`).
  * **Exactness outside the residual** (`idcStarA_exact`): if `idcStarA` says NO and
    `line5Pair` is not residual, `P(γ | δ)` is not identifiable for some sets of values.
    Lemma T carries this back along every step; L1 and L2 decide line 5
    (`not_idcAll_line5`).
  * **Every latent DAG** (`idcStarA_sound_exo`, `idcStarA_exact_exo`), run on `exo G U`,
    through `ctfIdentifiableCond_of_sim` with A8\* and A4\*.
  * **A tool for witnesses** (`not_idcCond_of_models`): two models that agree on P\*, give
    δ a positive probability and the conditional two values witness non-identifiability,
    with no positive observed law (noise supplies one, lemma N).
  * **The (15, 3) witness** (`Examples.IdcStar153.not_idc153`): D11's residual query is not
    identifiable with every value set `Fin 3`. The models are simpler than D11 (b)'s:
    `V0 = 0` and `V1 = 2` are fixed, and one fair coin picks `V2`'s response function (A:
    the constant `0` or `1`; B: as A at `V1 ∈ {0, 1}` and the other value at `V1 = 2`).
    They have the same kernels, δ has probability `1/2` in both, and the conditional is
    `1` against `0`. A positive observed law is not needed, by `not_idcCond_of_models`.
    Every probability is a count over three coins (`prob_coins`). This is the first
    residual query with a Lean witness, so the first Lean instance of conjecture R.
  * **The sanity table** (section 5.3), by `#guard` [checked]:

    | query | `idcStarA` | `idcStar` | as expected |
    |---|---|---|---|
    | E2 | true (S2 leaves γ′ empty) | false | yes |
    | (198, 2) | true | true | yes |
    | (15, 3) | false, and `line5Pair` is residual | | yes; not identifiable by `not_idc153` |
    | E1 | true | true | yes |
    | D6a | true; line 5 gets the query unchanged (`z` not moved) | true | yes |
    | (4, 1), D11's first column | false; check passes on δ′, fails on the joint; not residual | | yes; not identifiable by `idcStarA_exact` (L1) |

    (4, 1) is one of D9's *open* failures, `P(V1 = 0 | V1_{v0=1, v2=1} = 1)` on
    `V0 → V1`, `V0 → V2`; L1 now decides it. E1's refinement under reading (D) belongs to
    the optional unit B7 and is not checked here.
  * **Size.** B2–B4 have 1 921 lines of Lean (704 + 598 + 316 + 303), above section 7's
    guess of 900 to 1 400, and under twice it.
  * **Not checked:** that Lean's `idcStarA` and D12's oracle give the same verdicts and the
    same residual on D12's corpus. The two differ in small ways (S2 in one pass, in list
    order, against the oracle's loop to a fixed point; `zeroQ` tested after S2). A
    cross-check, as phase 4's `cross_check.py` does for `idcStar`, would settle it.
  * All standard axioms. Nothing here contradicts R. Stopped for the owner's review after
    B4, as asked.
* `v4.410`, **check C1: Lean's `idcStarA` against D12's oracle** (asked by the owner after
  the review of B4; `verification/phase4b_cross.py`, output `phase4b_cross_output.txt`,
  Lean answers `phase4b_cross_lean.txt`).
  * **Lean cannot run the whole corpus.** `#eval` of `idcStarA` takes about 15 s per query
    on average (12 queries of the small corpus: from 1 ms to 100 s), almost all of it in
    `test4`, d-separation on the twin graph (`dsepSetB` recomputes the ball for every pair,
    and every edge test minimizes a subscript), so D12's 38 817 queries would take about
    150 CPU hours; this machine has two cores. Graphs of 7 to 10 Lean vertices often take
    minutes per query. So the check has three parts [checked]:
    1. **A port.** `idcStarA` written line by line in Python on the oracle's primitives
       (the port of `ctfCheck`, cross-checked against Lean in phase V; the frozen line-4
       test of D9 and D11), with Lean's four differences as switches: lists in the order
       given (`order`), S2 in one pass (`s2`), `zeroQ` every round and after S2 (`zero`),
       the fuel `δ.length` (`fuel`). With no switch it gives the oracle's own answer on
       every query (asserted).
    2. **The whole corpus, port against oracle.** Answers compared: YES, or NO with its
       class at line 5 (L1, L2, residual). **0 differences** on 38 817 queries
       (13 656 YES, 16 779 L1, 163 L2, 8 219 residual in both), in 35 seconds. So the four
       differences never change an answer on this corpus, and Lean's residual is D12's
       residual. A difference would have been explained by the first switch that
       produces it; a YES of one against an L1 or L2 NO of the other would have been a
       contradiction (a YES is sound, such a NO exact) and a stop.
    3. **Lean against the port**, on a sample stratified by corpus (D9, small) and class,
       64 queries of at most 5 Lean vertices (D9's earlier Lean sample used at most 6):
       **63 agree, 0 disagree**, 1 timeout (D9's (108, 0), residual in the port, over
       200 s). Lean: 18 YES, 18 L1, 11 L2, 16 residual.
  * **What this does not show.** Lean was run on 64 queries, not 38 817. The port is the
    bridge for the rest; its agreement with Lean on the sample, in every class, is the
    evidence that it is faithful.
  * **CI.** `cross-check.yml` (every tag) runs the check with a Lean sample of 8 queries and
    a budget of 480 s: about 1 minute of Python and at most about 11 minutes of Lean on
    this machine (not yet timed on GitHub's runners). The 64-query sample takes about
    65 minutes and is not in CI.
  * Nothing here contradicts R.
* `v4.411`, **check C2: D13's 34 binary-YES queries, sorted** (asked by the owner;
  `verification/phase4b_binary_sort.py`, output `phase4b_binary_sort_output.txt`, about two
  seconds). The 34 are read from D13's recorded output; each certificate is rebuilt and its
  value read off, then computed from P\* in 40 random binary models and compared with the
  direct conditional, exactly [checked].

  | value with binary values | how the certificate shows it | queries |
  |---|---|---|
  | 0 in every binary model: **trivial** | every case of the split is `zeroQ` on γ ∧ δ | 3 |
  | 1 in every binary model | | 0 |
  | a formula that depends on the model: **non-trivial** | one case of the split is possible; line 5 passes on it | 31 |

  * **The 3 trivial ones** are all L1 queries of the small corpus on `V0 → V2 ← V1` (with
    or without `V0 → V1`, `V0 ↔ V1`). Each is 0 in all of 31–36 binary models tried.
  * **The 31 non-trivial ones** are all residual in D12 (28 small, 3 of D9). In each, δ
    forces one vertex to one value with binary values, and on that case line 5's check
    passes on both parts. The value is strictly between 0 and 1 in most models tried; it
    is 0 or 1 in some, as random models allow. The smallest is the one already recorded:
    `V0 → V1`, `V0 ↔ V2`, `P(V2 = 0 | V1 = 0, V1_{v0=0} = 1)`, which is `P(V2 = 0 | V0 = 1)`
    with binary `V0`.
  * **The record of v4.406 is revised** (above): the suspected finding on the binary
    question rests on the 31 non-trivial queries only. Its smallest single-query example
    (`P(V1 = 0, V1_{v0=0} = 1, V1_{v0=1} = 1)`) is trivial, so the claim that the two
    notions differ "already for single queries" is withdrawn. Part (c)'s 660 are not
    sorted, and not counted.
  * Nothing here contradicts R: the 31 are not identifiable with three values (D12's
    witnesses), as R says of residual queries.
* `v4.412`, **W4-A, lemma W4 on paper** (asked by the owner; section "W4-A" above). Lemma
  W4 is stated, with hypotheses (H1)–(H4):
  * an edge `w → v`;
  * a uniform latent bit `ℓ` whose children are `v` and `w`;
  * an argument `x` of `v`;
  * `w` with at least two values other than `x_w`.

  It is proved that the two W4 models agree on P\*, for every noise level, and that with
  noise both have a positive observed law. The proof uses an involution of `ℓ`, chosen for
  each term of P\* (the flip when `v` is read at `x`, else the identity), which keeps the
  law of the latents and maps one model's integrand to the other's.
  * Every step is [proved], except the truncated factorization, which is [proved in
    Lean: `doModel_fullJoint`].
  * Proved too: (H4) is necessary for the swap to change any counterfactual.
  * [Argued] only: that with (H4) the swap does change one. D12's 18 W4 witnesses show
    it exactly for them.
  * No Lean. Stopped for the owner's adversarial review, as asked.
* `v4.413`, **unit W4-B: lemma W4 in Lean** (asked by the owner after the review of W4-A,
  which GPT and Gemini passed with no mathematical errors).
  1. **Text fixes in section W4-A**, as asked:
     * locality of the SCM, so that "no other kernel reads `b`" follows from (H2);
     * the P\* proof uses only `ch(ℓ) ⊆ {v, w}`;
     * the (H4) remark concerns this construction only, and not (H4) means `|dom(w)| ≤ 2`,
       which forces `σ_w = id`;
     * the separation holds for a suitable choice of base laws, not for every choice, and
       is still [argued];
     * the value sets are finite and nonempty.
  2. **`Ctf/W4.lean`** (372 lines; estimated about 350 before writing; the limit was 600).
     It defines `W4.Data`, `W4.Data.model` (a `NoiseSCM`: the base model with `w`'s and
     `v`'s equations replaced by `Function.update`) and `W4.Hyp`, and proves:
     * `fac_toSCM`, the factor of a vertex in a cell of a noise model;
     * **`w4_pstar_eq`**, that the two models agree on P\*;
     * `w4_pstar_eq_noisy`, the same with noise.

     The proof follows section W4-A on cells (`agree_iff_pobs`, `pobs_eq_sum`,
     `cell_eq_prod`), with the involution `W4.flipIf` on full vectors of values. No
     `sorry`, no new axiom, no new `Derives` constructor; the axioms are the standard
     three.
  3. **`Examples/W4Smallest.lean`** (339 lines): D12's smallest W4 case, `V0 → V1`,
     `V0 ↔ V1`, `V0 ↔ V2`, `P(V2 = 0 | V0 = 0, V1_{v0=1} = 0)`, with every value set
     `Fin 4`.
     * The base model has a fair coin at each vertex and deterministic equations. `σ`
       swaps `V0`'s values `0 ↔ 2` and fixes `x_w = 1`.
     * P\* agreement is `w4_pstar_eq`, with `W4.Hyp` checked for the instance (`hyp`).
     * In the two models δ has positive probability, and the conditional is `1` and `0`,
       computed exactly with `decide`, `simp` and `rfl` (no `native_decide`).
     * So **`not_idc_w4`**: the query is not identifiable with these value sets
       (`not_idcCond_of_models` adds the noise). The three external kernels check it with
       the rest of the library on the tag's workflows.
  4. **`verification/phase4b_w4_lean.py`** (output `phase4b_w4_lean_output.txt`; about a
     second, and 8 minutes more with `--replay`). It covers D12's 18 W4 cases. The list
     comes from a replay of D12's witness search with the same seed: every witness count
     equals D12's recorded output, and `--replay` checks the list again.
     * For each case, the script reads the base tables that `w4_models` drew. It rebuilds
       the two models from `Ctf/W4.lean`'s definitions, and checks that they equal
       `w4_models`' models pointwise, in every draw.
     * It checks that `W4.Hyp` and (H4) hold for each instance, and that the Lean models
       are a verified witness (`verify_pair`).
     * It recomputes the models of `Examples/W4Smallest.lean`: the same P\*, `P(δ) = 1/4`
       in both, and the conditionals `1` and `0`.
     * Four mutations of the port are each caught: `s` swapped, `σ` the identity, `alt` at
       every argument, and the base equations reading `ℓ` [checked, not recorded].

     All 18 agree.
  * Nothing here contradicts R: the W4 query is residual, and it is not identifiable for
    some value sets, as R says. Stopped for the owner's review after W4-B, as asked.
* `v4.414`, **check C3: the full Lean cross-check, on GitHub Actions** (asked by the owner
  after W4-B). `.github/workflows/lean-cross-full.yml` is started by hand only
  (`workflow_dispatch`, never on a push or a tag), and runs
  `verification/phase4b_cross_full.py`.
  * **Sharding.** Lean's `idcStarA` is run on every query of D12's corpus (38 817) and
    compared with the Python port of C1, which on the whole corpus gives the oracle's
    answers (C1).
    * The corpus is cut into `20 × parts` fixed shards, by query index modulo `20 × parts`.
    * One run covers one part, at most 20 shard jobs in parallel. With the default
      `parts = 3`, the corpus is three runs of about 650 queries a shard.
    * Each shard job uploads its results as an artifact. A last job merges them and
      reports, by the port's class, the counts of agree, disagree, timeout, skipped and
      error. It fails on a disagreement, an error or a missing shard.
  * **The runner.** One Lean process takes a batch of 20 queries, one `#eval` per query.
    * Each `#eval` appends its answer to a file as soon as it is computed. `#eval`
      captures stdout, so the file is how the runner sees progress.
    * A query over the timeout (600 s by default) kills the process group, is recorded as
      a timeout, and the rest of its batch goes back in the queue.
    * Each shard has a wall budget (240 minutes by default, in a 330-minute job). Queries
      not reached are recorded as skipped, smallest graphs first.
    * Lean imports only `Ctf.IdcAmended`, and loading it takes about 4 s.
  * **Tests here, none on the full corpus** [checked].
    * Three shards of 3 to 6 queries each merged correctly, all agreeing.
    * The three failure paths were each forced once:
      * a slow query (D9's (108, 0)) with a 15 s timeout was killed, and its batch went
        back in the queue;
      * a malformed query was recorded as an error;
      * a passed deadline gave skips.
    * A missing shard fails the merge.
    * The first runner killed only `lake`, and left `lean` running; found by the timeout
      test and fixed (a session of its own, killed as a group).
  * **Cost, estimated** [argued, from 17 queries spread over the corpus]. These took about
    50 CPU-seconds each, one of them a timeout at 300 s. So the corpus needs some 500
    CPU-hours. With 4-core runners, a shard of a three-part run should take about 2–3
    hours, and the budget reports any shortfall as skips. The real figures will come from
    the first full run; every result line records Lean's seconds.
  * Run on GitHub by the owner; the result is under v4.419.
* `v4.415`, **unit B5: conjecture R on paper** (asked by the owner after W4-B; section "B5"
  above). **R is not proved.**
  * **Case J is proved.** Lemma J proves every residual query not identifiable when some
    chain model of the joint keeps δ′ possible with `c = false`. Its proof rests on Lean
    theorems (`Chain.agree`, `prob_model0_false`, `prob_model0_true_ge`,
    `not_idcCond_of_models`). Only the glue is new, and so is reduction 1's induction,
    which is that of `idcStarAN_exact`.
  * **Case D is open.** Every chain model of the joint gives δ′ probability `0` with
    `c = false`. The proof lacks a separation lemma: a path from the line-4 hypothesis,
    and faithfulness of the chosen models.
  * **The corpus** (`verification/phase4b_r_cases.py`, output
    `phase4b_r_cases_output.txt`, about a minute) [checked]. Of D12's 8 219 residual
    queries:
    * 7 138 are in case J;
    * 942 are D-chain: the noisy chain models are an exact witness;
    * 139 are D-open: witnessed by W1 (111), W1+ (10) or W4 (18, all of D12's W4 cases).

    On all 14 713 chains built, Lean's two facts held: the joint is `0` with `c = false`,
    positive with `c = true`. Nothing contradicts R.
  * The port's chain bits are XORs where Lean's are equalities. The script therefore
    orients each chain by the joint's zero, and says so.
  * Stopped for the owner's adversarial review.
* `v4.416`, **unit B6: lemma J in Lean**, `Ctf/LemmaJ.lean` (512 lines; asked by the owner
  after the review of B5). The whole chain, from lemma J to the original query, is in Lean.
  * **Reduction 1** (`line5PairN_spec`, `not_idcCond_of_line5`): the induction of
    `idcStarAN_exact`, with "the pair of line 5 is not identifiable" as its last step.
    * *Hypotheses:* `(γ, δ)` observed, and `idcStarA` says NO. They give that the pair is
      observed, that its joint is not `zeroQ`, and that `IdcAll` passes from the query to
      the pair.
    * The residual condition is not needed.
  * **Lemma J** (`lemmaJ`), from `Chain.agree`, `prob_model0_false`, `prob_model0_true_ge`
    and `not_idcCond_of_models`. The step "`γ′ ∧ δ′` implies δ′" is
    `prob_instF_append_le`, on the instantiated events.
  * **The hypothesis, made concrete** (`prob_delta_ne_zero`): a chain element that no
    variable of δ′ reads at its parent names keeps δ′ possible with `c = false`. The proof
    uses the seeds `cutSeed` (edge bits `1` below `i`, `0` from `i` on), and
    `named_of_unread`, `holds_of_unread` (the all-success evaluation of phase 4, with one
    success bit `0`).
  * **The case test** `caseJ`, computable, with its soundness `exists_chain_unread`. It
    asks for a failed Definition 6 pair of `γ′ ∧ δ′` whose end δ′ does not read, or
    (ends on different vertices) a middle vertex sharing latents with both ends, with a
    variable δ′ does not read. The chain is built by `chain_of_path` (a path chosen by the
    caller, as in `exists_chain`).
  * **The final theorems.** `not_idcCond_of_caseJ` (root latents) and
    `not_idcCond_of_caseJ_exo` (every latent DAG): if `idcStarA` says NO and `caseJ`
    holds for the line-5 pair, `P(γ | δ)` is not identifiable for some value sets.
    `not_idcCond_of_chain` is the same with any chain that keeps δ′ possible. Standard
    axioms only (`AxiomCheck`, section B6).
  * **The cross-check** (`verification/phase4b_lemmaJ_cross.py`, output
    `phase4b_lemmaJ_cross_output.txt`; on 2 CPUs, in parts) [checked]:
    * **Pair mode, every residual query.** `caseJ` is evaluated on the pair that
      `phase4b_r_cases.py` classifies, all 8 219 of them, at about 0.3 s each. Lean says
      J on **all 7 138** of Python's case J.
    * **Python's case D (1 081).** Lean says D on 1 061 and J on 20. The 20 are not a
      disagreement. `--why` shows that each has the middle-vertex form, with the two ends
      linked directly by a latent. The port's shortest chain then has no middle element;
      Lean's test uses a two-link chain through a third vertex. So the 20 are proved not
      identifiable too, and Lean proves 7 158 of the 8 219.
    * **Full mode, a sample.** For 24 residual queries with at most 4 Lean vertices, Lean
      computed `idcStarA` (NO), its own `line5Pair`, and `caseJ` on it. It said J on
      Python's 21 case-J queries and D on the 3 case-D ones. This ties Lean's line-5 pair to
      the one the script uses, on the sample. Full mode costs about 45 s a query.
  * The first long full-mode run went past a call's ten minutes and was stopped, and its
    Lean processes were killed; the sample was then run in parts. Nothing contradicts R.
* `v4.417`, **unit B7: case D-chain on paper** (asked by the owner after the review of B5;
  section "B7" above; no Lean). **Not proved structurally.**
  * **B7.1** [proved]: the noisy chain models separate a query for all small noise
    exactly when a polynomial `Δ` of degree at most `2n` is not identically zero. No
    limit is taken, and D12's certificate at `ε = 1/1000` is such a nonzero point.
  * **B7.2–B7.4** [proved, given fact (a), argued]: in case D, `Δ = N_A R_B − N_B R_A`.
    When `ord R_B ≠ ord N_B + ord R_A`, `Δ ≢ 0` with a combinatorial certificate (three
    minimal numbers of noisy vertices). Otherwise the leading terms can cancel.
  * **The corpus** (`verification/phase4b_dchain.py`, output `phase4b_dchain_output.txt`)
    [checked]. Of the 942 D-chain queries:
    * 907 are decided by the orders, 461 of them at first order;
    * 34 by equal orders with different leading terms;
    * 1 by a later coefficient.

    All 139 D-open queries have `Δ ≡ 0` on every chain: a true cancellation, with
    conditionals equal but not 1. The split agrees with D12's on all 1 081 case-D queries.
  * **The gap**: no theorem says which case-D queries satisfy the order condition, and the
    nonzero point is obtained per query, never in general. Non-uniform noise (rates and
    laws per vertex) might separate the D-open queries; untested.
  * Stopped for the owner's adversarial review.
* `v4.419`, **unit C4: C3's full run, and a rerun of its timeouts** (asked by the owner).
  * **C3's result.** The owner ran the three parts on GitHub on 9 and 10 December 2026, with
    600 s a query:

    | part | run | agree | disagree | timeout |
    |---|---|---|---|---|
    | 0 | #2, `48371806768` | 12 905 | 0 | 35 |
    | 1 | #3, `48610347711` | 12 900 | 0 | 40 |
    | 2 | #4, `48610957483` | 12 890 | 0 | 47 |
    | all | | 38 695 | 0 | 122 |

    No query failed or was skipped. Lean's `idcStarA` agrees with the port of C1 on every
    query it finished: 38 695 of 38 817. On the 122 timeouts nothing is known yet.
    * *Cost:* about 1 508 000 Lean seconds (some 420 hours), near the estimate of 500 CPU-hours.
      A shard took 1.3 to 2.9 hours, after about 5 minutes of setup.
    * Run #1 was the owner's quick test. No file that `Ctf.IdcAmended` imports has changed
      since these runs.
  * **The rerun.** `lean-cross-full.yml`, still by hand only, has three more inputs.
    * `rerun`: the ids of at most five earlier runs. Their report artifacts are downloaded,
      and only the queries that timed out (or were skipped) are run, spread over `shards`
      shards. An empty `rerun` gives the ordinary run, unchanged.
    * `rerun_timeout` (3 600 s) and `rerun_budget` (330 minutes; a job may now take 355).
    * *One query per Lean process.* In a batch of 20, a shard's queries would run one after
      another. With 20 shards a shard has 6 or 7 queries on 4 processors, so at most two
      rounds: some 2 hours at worst.
    * The last job merges the new answers into the earlier ones, names the queries still not
      decided, and reports on the whole corpus. Two different answers to one query fail it.
  * **Tests here** [checked]. Four corpus queries with a 3 s timeout gave two real timeouts;
    the rerun in two shards decided both, and all four agree. On made-up results with C3's
    counts, the 122 were found and spread, and the merge covered 38 817; a disagreement, a
    missing shard, a run given twice and an empty list each failed as they should. The
    download from another run can only be tested on GitHub.
  * Run by the owner on 11 December 2026; the result is under v4.420.
* `v4.420`, **C4's result** (reported by the owner). The rerun at 3 600 s (run #5,
  `48726855723`, 81 minutes) settled 119 of the 122 timeouts, and all 119 agree.
  * **In total: 38 814 of 38 817 agree, 0 disagree, 0 error.**
  * **Three queries are undecided**: `d9-48-3`, `d9-263-0` and `d9-163-0`, all of D9. They
    are being run again at 9 000 s (run #7, `48823635591`; run #6 stopped at the check of
    its inputs and ran no query).
  * Settled by run #7: see v4.423.
* `v4.421`, **unit B8: case D-open** (asked by the owner; section "B8" above; no Lean).
  * **Independent noise separates none of the 139**, whatever the rates and laws [proved
    by lemma B8.1, given `idcStarA`'s YES on the chain's graph; checked on all 311 chains].
    The reason is that the chain models leave some latents of `G` unused, and the query is
    identifiable on the graph without them.
  * **Noise correlated through the latents separates all 139** [checked, exact witnesses].
  * **Lemma B8.4**, the joint rescue [proved, given fact (a) of B7.2]: a combinatorial
    condition for a case-D query to be not identifiable. It holds on all 139 D-open
    queries and on 926 of the 942 D-chain ones [checked].
  * **Nothing contradicts R**, and W1, W1+ and W4 are no longer needed on the corpus. The gap
    is now conjecture R′ (B8.5): no theorem gives the rescue condition in general.
  * One bug was found and fixed while writing the script. The models' junk value is Python's
    `None`, and a rescue to junk was read as no rescue. A comparison with the prototype
    showed it.
  * Stopped for the owner's adversarial review.
* `v4.422`, **unit B11: a suspected counterexample to R, under verification** (asked by the owner;
  section "B11" above).
  * **`Examples/RCounter.lean`**: on a chain of four vertices, a query that `idcStarA` rejects and
    that is identifiable [both proved in Lean], without latents and with `V0 ↔ V3`.
  * **The published IDC\*** can say YES on it [checked, `verification/phase4b_rcounter.py`]. The
    gap is in our test T1, which does not merge copies.
  * **The literature**: the cause (d-separation on unmerged graphs) is well known; nothing found
    on IDC\* failing for it.
  * B10's script `verification/phase4b_four.py` is committed as it was; B10 has no workflow, and
    B9 is not started.
  * No repair is proposed. Stopped for the owner.
* `v4.423`, **check C3 is complete** (reported by the owner). The rerun at 9 000 s (run #7,
  `48823635591`) settled the last three queries, `d9-48-3`, `d9-263-0` and `d9-163-0`.
  * **Lean's `idcStarA` agrees with the C1 port on all 38 817 queries of D12**: 0 disagree,
    0 timeout, 0 error, 0 skipped.
  * *Cost* over runs #2 to #7: about 1 550 000 Lean seconds (some 430 hours).
  * What it shows: the Lean definition `idcStarA` and the Python port of C1 compute the same
    answer on every query of D12's corpus, so D12's results about the port (exact on the
    corpus, the residual of 8 219 queries) hold for Lean's `idcStarA` as well.
* `v4.424`, **unit B10: the search on four vertices, ready to run** (asked by the owner;
  section "B10" above).
  * `.github/workflows/four-vertices.yml`, by hand only: at most 20 shards, each under 6 hours.
    Part A, every query of two or three events, is the **whole** corpus; part A4, four events
    with gamma one event, is a **uniform sample** of units, as large as fits; part B samples.
  * **B11's test** on every case-D query; R suspects it does not explain, and clashes, are
    listed apart and fail the run.
  * Tested here on a tiny shard and on D12; the full run is the owner's. Stopped for the owner.
* `v4.425`, **B10's test extended: B11 with gamma** (asked by the owner after the test run of
  v4.424; section "B10" above).
  * The owner's run of 2 shards of 2 units: no error, no clash, 5 R suspects explained by B11,
    2 not. Both are explained by hand when δ and gamma's own events force the value.
  * `b11_gamma`: one event of gamma is rewritten with the merges given δ and the rest of gamma,
    which is kept. Listed as "R, B11 with gamma".
  * D12's 8 219 residual queries: no YES from either test. The full run is the owner's.
* `v4.426`, **B10's full run** (reported by the owner; section "B10" above, "The full run").
  * Part A, the whole corpus: 16 056 units, 12 031 508 queries, 398 438 in case D, **no R
    suspect**.
  * Part A4, a uniform sample: 7 897 of 16 056 units, 40 060 485 queries, 5 404 R suspects, all
    explained by B11 (merges given δ), 0 by B11 with gamma, 0 unexplained.
  * 0 clashes, 0 errors. Part B was not reached.
* `v4.427`, **unit B13: the general lemma behind B11, in Lean** (asked by the owner; section
  "B13" above).
  * `Ctf/Merge`: (a) the merges `Merged` and the rewrite `Rewrite`, with the evidence δ and the
    events of γ that γ′ keeps; (b) merged copies are equal where the evidence holds, so
    `γ ∧ δ = γ′ ∧ δ`; (c) γ′ and δ reading disjoint response functions gives
    `P(γ | δ) = P(γ′)`; (d) identifiability of `P(γ′ | δ)`, or of `P(γ′)` with (c), gives that
    of `P(γ | δ)`.
  * `Examples/MergeRewrite`: B11's query (on any graph of its shape) and B10's two suspects are
    identifiable, for every set of values, as corollaries.
  * 530 lines in all (estimate about 450, limit 800). No repair of IDC\* is designed. Stopped
    for the owner.
* `v4.428`, **B10: inputs for a second run** (asked by the owner; section "B10" above, "Inputs
  for a second run"). `part_a`, `a4_order`, `b_share` and `previous` in `four-vertices.yml`,
  with defaults that keep the first run's behaviour; the last job checks that part A4 is
  disjoint from the first run's, shard by shard. Tested on a tiny shard.
* `v4.429`, **B10's second run** (reported by the owner; section "B10" above, "The second run").
  * Part A skipped; part A4 in reverse order, 4 458 units, 21.8 M queries; part B 16.6 M
    queries, 398 296 of five events.
  * R suspects explained by B11: 3 787; by B11 with gamma: 115; clashes 0; errors 0.
    **Two not explained**, one query up to swapping `V0`'s labels; unit B15 decides it.
  * Shard 7's runner was lost (354 minutes, no shard file), so the disjointness check has no
    line for it. Shards 15 and 19 overlap with the first run in exactly `a + b − units` units,
    searched twice with the same result: no task was given up in either run.
* `v4.430`, **unit B15: the suspect of B10's second run, decided** (asked by the owner;
  section "B15" above). **Case (a): identifiable**, by a second mechanism.
  * The merges given δ rewrite δ (not γ); the rewritten δ splits into `δa = V2_{v1=0} = 0`
    and a part that reads no response function of `γ ∧ δa`, which cancels:
    `P(γ | δ) = P(V0 = a | V2_{v1=0} = 0)`.
  * `Ctf/MergeDelta`: the rewrite of δ (`Rewrite.holds_iff_of_kept`), the split
    (`cond_eq_of_split`) and identifiability (`idcAll_of_split_check`).
    `Examples/DeltaSplit`: both label versions identifiable, for every set of values
    (`identifiable_01`, `identifiable_10`). 338 lines.
  * `decide` says YES once V3's event of δ is rewritten. Our port of the published IDC\* FAILS
    under all eight readings of B11.3; only with fixed nodes read as constants, G4's repair
    and the fixed parent kept does one order succeed.
  * Step (b) not taken; no new test, no repair. Stopped for the owner.
* `v4.431`, **unit B14: the repair, `idcStarM`** (asked by the owner; section "B14" above).
  * **The algorithm**: `idcStarA` with a step M before line 4 in every round: δ rewritten by
    make-cg's merges given δ, γ by the merges given the rewritten δ and γ, and δ cut to the
    events linked to γ by shared response functions. T1 and line 5 unchanged.
  * **`Ctf/IdcMerged`** (491 lines; estimate about 400, limit 800): the merges (`mergedN`, sound
    into B13's `Merged`), the rewrite, the split, M as a `RatioStep`, and `idcStarM_sound`,
    `idcStarM_sound_exo`. No `sorry`, no new axiom.
  * **`verification/phase4b_b14.py`**: D12's 38 817 queries keep their class (0 YES lost,
    0 new YES, 0 clash); the six known suspects get YES with the right value; Lean's `#eval`
    agrees with the port. B10's suspect lists: `b14-recheck.yml`, for the owner to start.
  * **`phase4b_four.py`, `four-vertices.yml`**: `decider` (a or m) and `mem_mb` (a memory cap
    per worker, default 2 500 MiB). Tested on tiny shards. Stopped for the owner.
* `v4.432`, **B10: run #5 searched with `idcStarA`** (asked by the owner; section "B10" above,
  "Run #5").
  * `ubuntu-latest` is Ubuntu 26.04 with Python 3.14; its pool workers start by forkserver and
    did not see the decider `shard()` set in the parent. Every query and both B11 tests of run #5
    were decided by `idcStarA`; the memory cap did reach the workers.
  * Fix: the pool's initializer sets the decider in each worker; each task counts its decider,
    and the merge fails on another decider or a shard file without the count. Tested under
    forkserver, spawn and fork.
  * Run #5 stands as an `idcStarA` run that repeats runs #3 and #4 (shard 7's part B apart).
    Inputs for a run with `idcStarM` in section "B10". The 8 queries out of memory: next.
* `v4.433`, **B10: run #5's 8 queries out of memory, decided** (asked by the owner; section
  "B10" above, "Run #5's 8 queries out of memory"; `verification/phase4b_run5_memory.py`).
  * All eight: `idcStarM` NO (residual, case D), as `idcStarA`; both B11 tests no; a verified
    W1 witness each, so **none is identifiable** and none is a suspect for R.
  * The memory went to the noise step: alone at 2 500 MiB it runs out on seven, and separates
    query 6 just under the cap. Query 1 also by hand, checked exactly.
* `v4.434`, **B10's run #6, exactness of `idcStarM`, conjecture R_M, check C5** (asked by the
  owner; sections "B10", "Run #6", and B14.8, B14.9).
  * Run #6 (owner): the first search with `idcStarM`, 49 M queries, 0 R suspects, 0 clash,
    0 error; of 6 queries out of memory, the new one (query 9) is not identifiable (witness).
  * `idcStarM_exact`, `idcStarM_exact_exo` (`Ctf/IdcMerged`, 90 lines): exact outside the
    residual, given that the joint at line 5 is not `zeroQ` (line 3 is not run after M). The
    case left out does not occur on D12.
  * Conjecture R_M stated, with what the searches support and what they do not.
  * Check C5, `lean-cross-m.yml` (by hand only, not run): tested on tiny shards here.
* `v4.435`, **check C6: C5's reruns chain themselves** (asked by the owner; section B14.10).
  * C5's first runs recorded: #2 49594782039 (part 0), #3 49595033405 (part 1), #4 49595107877
    (part 2); #1 49592011556 was the short test.
  * `lean-cross-m.yml`: job `chain` starts the next rerun (timeout ladder 3 600, 7 200,
    9 000 s; input `rounds`, default 8; stops on nothing left, nothing settled, no round left,
    or any failure; one chain at a time). Up to 40 earlier ids, each checked to be a finished
    run of the workflow.
  * Tested here, and on GitHub on branch `c6-test` (two tiny chains, see B14.10). The owner
    starts the C5 chain.
* `v4.436`, **check C7: cfid on the IDC\* findings** (asked by the owner; section C7).
  * cfid 0.2.0 says NO on B10's test-run suspects 1 and 2, which Lean proves identifiable: a
    finding under verification; YES on B11's query and on B15's, with values checked exactly.
  * The cause, traced in cfid's code: line 4 merges given δ only, and nothing cancels δ.
  * B15.4's conclusion (the printed IDC\* incomplete on B15's query) withdrawn; what stands is
    listed in C7.4.
  * `Examples/IdcStarANo`: `idcStarA` says NO, and the query is residual, on both suspects and
    on B15's query in both label versions.
  * `cfid.yml` (by hand only): the six queries and a sample of 20 of the 13 698 R rows of runs
    #3, #4 and #5. The owner starts it.
* `v4.437`, **check C8: cfid on the two classes of R suspects** (asked by the owner; section C8).
  * C7's run (owner, 49901080814): 18 agree, 3 disagree, all three "B11 with gamma"; the new one,
    sample-2, identifiable by hand, now a known case (`phase4b_cfid.py`, the trace).
  * `cfid-classes.yml` (by hand only): every distinct gamma-class query, each also after M's
    rewrite, and 100 more B11-class queries; the expected pattern (cfid NO on the gamma class,
    YES on the B11 class) checked, every exception listed; cfid's formulas and our value checked
    exactly. Tested here on made-up shards. The owner starts it.
  * Where cfid misses the merge: `R/algorithms.R` lines 266 to 279 (line 4's graph merged
    without γ's values), then 298 and 299, 320 and 321, 237 and 327 to 328 (C8.4).
* `v4.438`, **check C8's result recorded** (owner's run 50088606463, green; section C8.5).
  * B11 class: cfid YES on 100 of 100. Gamma class: 114 distinct queries, cfid NO on 114, our
    value right on 114, and cfid YES on 114 after M's rewrite.
  * Reading: cfid 0.2.0 is sound but not complete on the gamma class; line 4 of `idc_star` uses
    γ's variables without their values (`R/algorithms.R`, lines 266 to 279). Documents only.
* `v4.443`, **check C9: what C3 covers of C5's left queries** (asked by the owner; section C9).
  * `lean-cross-m.yml`: the Mathlib cache download is tried three times, a minute apart.
  * `phase4b_c9.py`: of the 13 752 left (reconstructed; the list needs a sign-in), M changes
    something on 1 942 (YES 457, L1 1 215, L2 5, residual 265) and nothing on 11 810.
  * C3 covers the answer NO of every L1 and L2 query, by `idcStarA_exact` and `idcStarM_sound`; the
    rest needs that Lean's `mergeStep` changes nothing where the port's does not, which is unchecked.
  * C5 is slow because M returns subscripts as closures; with tables 16 to 61 times as fast on four
    queries. A targeted run is proposed, about 1 to 2 hours; not built. No Lean.
* `v4.444`, **check C10: the tabled `idcStarM`** (asked by the owner; section C10).
  * `Ctf/IdcTable`: `idcStarMT_eq`, `idcRunM_pair`: equal to `idcStarM` on every input, and the
    line-5 pair for a NO; standard axioms only.
  * `phase4b_cross_full.py --tabled 1 --targets F`: the shard checks the theorem in Lean first, then runs
    the targeted queries, then the rest; C5's file format, merged with the earlier reports.
  * `lean-cross-m-tabled.yml` (by hand only, not run): the queries the given runs left.
    `lean-cross-m.yml` unchanged. Estimate for all 13 752: 2 to 3 processor-hours.
* `v4.445`, unit C11: **check C5 is complete** (the owner's run 50541979145; section C10.5).
  * Lean's `idcStarM` agrees with its port on all 38 817 queries of D12: YES 13 656, L1 16 779, L2 163,
    residual 8 219; 0 disagree, 0 timeout, 0 skipped, 0 error. 13 752 of them were evaluated with
    tables, 2 392 of those targeted.
  * Scope: on D12 line 4 moves no event after M, so C5 never exercises `idcStarM`'s second round.
  * The C6 chain is retired. Recommended: keep `lean-cross-m.yml`, remove the rest of the temporary
    "C6 test starter" (C10.6). Nothing removed. Documents only.
* `v4.447`, unit D2, part 1: **the freeze of the guide's eight statements proposed** (section D2), and
  "consistency" in the guide and `terminology.md`, after MSR19's Proposition 1. No gate file is changed
  and no reference is written; the owner decides. Documents only.
* `v4.448`, unit D2, part 2: **the freeze** as `guide` (section D2), as the owner approved: the eight
  statements, the four `_exo` forms, 76 definitions and the axioms, 769 lines; the owner wrote the
  reference. No Lean in the library.
* `v4.449`, unit D3: **the rest of the guide's theorems frozen** as `guide2`: P2, P3's own form,
  `idcStarMT_eq`, the 25 theorems of the guide's section 5, and the four that show B11's diagrams satisfy
  the hypotheses; 54 definitions and the axioms, 515 lines; the owner wrote the reference. No Lean in the
  library.
* `v5.2`, unit F1: **the search on five vertices, designed and piloted** (asked by the owner; section F1).
  * Counts [checked]: 256 190 graphs, 4 653 110 units; part A 11 184 894 862 queries, part A4
    139 876 064 132, part B's population 3 427 375 557 842; on four vertices the method gives B10's
    12 031 508 (`phase4b_f1_count.py`).
  * Cost [estimated, from run #6 and 16 of its part-B tasks rerun here]: part A about 25 500 GitHub
    processor-hours (64 rounds of 400), part A4 about 3.7 million: no full search fits in ten rounds.
  * Proposed: irreducible queries only; strata T13, T22, O13, O22, A12, B14 sampled uniformly with stated
    seeds, and stratum E exhaustive on 56 chain graphs; eight rounds. What it can and cannot show is in F1.3.
  * Pilot here on 192 + 2 graphs (18 184 queries; and about 100 more graphs by a discarded first reduction
    check): no suspect, no clash, no error, nothing out of memory, peak 840 MiB (`phase4b_five.py`).
  * `five-vertices.yml` on the branch `f1-five-vertices-workflow`, not merged; no run started. No Lean.
* `v5.4`, unit F2: **round 1 of `five-vertices.yml` recorded as it stands** (the owner's run 50850036332;
  section F1.6). No R suspect, no clash, no error; the merge failed only because stratum E has 828 of 840
  units (12 in shard 7: 9 never started, 3 given up, both for lack of time) and 9 B14 items ran out of
  memory at 2 500 MiB (5 whole tasks, 4 queries in the separation search). 77 R′ suspects (W1 only; B14 70,
  T13 7) listed in `phase4b_f1_round1_rprime.jsonl`, not analysed; 6 913 separated only by correlated
  noise. The 12 units and the 9 items run on the server (`phase4b_f2.py rerun`, scope `pdc-f2-rerun`),
  uncommitted until done. No Lean.
* `v5.7`, unit H1: **F2's rerun and B9.6's count recorded**, both finished on the server (section F1.8;
  `docs/design-b9.md`, section 12). F2: no R suspect, no clash, no error, no R′ suspect; the given-up
  units of shard 7 are positions 29, 30 and 32 (the only matching triple), and **stratum E is complete,
  840 of 840 units** (6 314 280 queries). 3 of the 9 B14 memory items were settled (2 queries, 1 task),
  one task was done but for one query, and 3 tasks and 2 queries ran out of memory again at 2 900 MiB.
  B9.6: 50 760 D-open queries on all 1 567 four-vertex classes; the 1 401 without a D12 witness are all
  `idcStarM` NO, residual, and separated by rescue 2; no candidate. No Lean.
