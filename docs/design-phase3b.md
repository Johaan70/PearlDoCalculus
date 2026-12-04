# Design note: phase 3b, the general theory of nested Markov models

*3 December 2026, after the phase-3 freeze at v4.331. Phase 3b of `docs/roadmap.md`. The
note has four items, as the owner asked:*

1. *the general invariance theorem `thm:invariant`, for every law that is nested Markov
   with respect to the graph;*
2. *the equivalence of the global nested Markov property and the nested factorization,
   so that `NestedFactorizes` can be frozen;*
3. *A8, `exo_represent`, the forward projection lemma, so that the law statements of
   phase 3 cover every model on `G`;*
4. *the link from `KIndep` with `W = ∅` to `CausalModel.CondIndep`.*

*Each item gives definitions, target theorems as Lean statements, sanity theorems, units
with sizes, and risks, largest first. Then come what is essential and in which order,
whether moral (augmented) graphs are needed, all units in one table, the questions for
the owner, and the freeze plan. No Lean has been written for this note.*

Sizes: S is up to about 150 lines of Lean, M is 150 to 400, and L is more than 400.

## 0. Sources, marking and checks

**The primary source** is T. S. Richardson, R. J. Evans, J. M. Robins and I. Shpitser,
"Nested Markov properties for acyclic directed mixed graphs", *Annals of Statistics* 51(1),
2023; arXiv 1701.06686. I read its LaTeX source, `main.tex` and the supplement
`supp.tex`. I used the copy of the e-print that phase 3 downloaded on the same day, not a
fresh download. Its SHA-256 sums begin `f7298f38` (`main.tex`) and `2890ba3a`
(`supp.tex`). Results are cited by their LaTeX labels, as in the phase-3 note.

The supplement cites T. Richardson, "Markov properties for acyclic directed mixed
graphs", *Scand. J. Statist.* 30 (2003), for its augmented-graph arguments. I did not read
that paper; what this note says about it comes from the supplement.

**Marks**, as in phase 3.
* **[source]** means read in the source, with the label. Text in quotation marks is
  verbatim, with LaTeX macros written out.
* **[checked]** means tested numerically by a scratch script for this note (below).
* **[analysis]** means my own argument, given in the note but not checked by Lean.
* **[guess]** means an estimate or an expectation, with no argument.

All Lean in this note is a sketch: it has not been compiled, and the names are proposals.

### The checks behind [checked]

Scratch scripts, run on 3 December 2026, reuse the ADMG and kernel code of
`verification/nested_checks.py`. Unit 1 (v4.333) merged them into
`verification/nested3b_checks.py` and committed them with their output,
`verification/nested3b_checks_output.txt` (about two minutes). A CADMG is written `(A.fixG W, W)`, which is the form
phase 3 uses; every CADMG has this form. m-separation is decided by a ball over the
states (vertex, entered with an arrowhead), as `ADMG.msep_iff_ball` does.

The graph checks were run on every ADMG with at most 4 vertices and every fixed set `W`
(66 064 CADMGs), and on 600 random CADMGs with 5 vertices.

* **C1.** The ordered local m-separation (item 1, step B). Let `S` be an ancestral set
  with `W ⊆ S`, and let `t ∈ S` be random and childless in `S`. Then
  `t ⊥ S ∖ (mb(t, S) ∪ {t}) | mb(t, S)` in `G^{|W}`, where `mb(t, S)` is the Markov
  blanket of `t` in `G_S`. 239 714 cases, no failure.
* **C1'.** The same for a fixable `t` with all its non-descendants:
  * `mb(t) ⊆ nd(t)`;
  * `t ∉ pa(dis(t))`;
  * `t ⊥ nd(t) ∖ (mb(t) ∪ {t}) | mb(t)`.

  106 606 cases, no failure.
* **C2.** The adjacent swap (item 1, step C). Let `S` be ancestral with `W ⊆ S`, and let
  `u ≠ v` be random, both childless in `S`, and in different districts of `G`. Then
  `u ⊥ v | S ∖ {u, v}`. 21 992 cases, no failure.
  * It also holds in the 3 995 cases where `u` and `v` share a district of `G` but not of
    `G_S`.
  * Dropping the district condition gives 111 m-connected pairs on 3 vertices, so the
    condition is needed.
* **C3.** The separator (item 2). Take disjoint `X`, `Y`, `Z` with `X` and `Y` nonempty,
  and let `A = an(X ∪ Y ∪ Z)`. Close `X` under the hyperedges `D ∪ pa(D)`, where `D`
  ranges over the districts of `(G_A)^{|W ∩ A}`, passing only through vertices outside
  `Z`. Then m-separation in `G^{|W}` holds exactly when this closure misses `Y`.
  * Runs: exhaustive on 3 vertices, 3 000 random CADMGs with 4 vertices, and the 600
    with 5 (340 624 queries); then exhaustive on 4 vertices (3 604 480 queries, 829 320
    of them separated). No failure.
  * Dropping the parents from the hyperedges gives 1 011 mismatches on 3 vertices, so the
    check can fail.
* **C4.** The set facts that `lem:permute` uses (item 1, step E), for fixable `r ≠ s`.
  105 946 cases, no failure.
  * In the same district:
    * `{s} ∪ (mb(s) ∖ {r}) = mb(r)`;
    * `mb_{φ_r G}(s) ⊆ mb(s) ∖ {r} ⊆ nd_{φ_r G}(s)`;
    * `s` is fixable in `φ_r G`.
  * In different districts: the district and the Markov blanket of `s` are the same in
    `φ_r G` as in `G`.
* **C5.** A8 for finite types (item 3). Take a random DAG with 3 to 5 vertices and a
  latent that has a parent, with binary values. The model on `G` and its response-function
  representation on `exo G U` have the same observed law and the same law under `do(X)`,
  in exact rational arithmetic.
  * `X` ranges over the empty set, each observed vertex, and one pair: 395 comparisons.
  * Each observed vertex reads only its parents in `exo G U`.
  * No failure.

Kernel checks:

* **C6.** The PR box on the Bell ADMG `a → x ↔ y ← b`, with noise `1/10`, so that the law
  is positive.
  * Nested Markov: on all 65 valid sequences, every one of the 1 334 m-separations gives
    a `KIndep`.
  * The fixed kernels are order-invariant.
  * The CHSH value is `3.6 > 2`.
* **C7.** Canonical district factors and fixing (item 1, steps C and D). The kernels are
  those of every valid sequence, for random latent-DAG laws on every ADMG with 3
  vertices and on 300 random ADMGs with 4 vertices (9 956 pairs of an order and a
  kernel), and for the law of C8.
  * Chain-rule factors are taken along every topological order.
  * The district product `F_D = ∏_{v ∈ D} q(x_v | x_pre(v), x_W)` does not depend on the
    order.
  * `F_D` depends only on `D ∪ pa(D)`.
  * The product of all `F_D` is the kernel.
  * Fixing a fixable `t` multiplies the chain-rule factors in an order where every
    non-descendant of `t` comes before `t`, with the factor of `t` dropped (9 694
    fixings). The kept factors are those of the fixed kernel.
  * No failure. On generic positive laws, which are not Markov, all four checks fail, so
    the check can fail.
* **C8.** A PR box on the Verma ADMG `a → b → c → d`, `b ↔ d` (the projection of
  `Verma.vG`). The law is `p = ½ · p(c | b) · q(b, d | a, c)`, with `q` a noisy PR box
  whose inputs are `a` and `c`.
  * It is positive and nested Markov: 44 valid sequences, 576 m-separations.
  * Its fixed kernels are order-invariant.
  * It violates the inequality of the source's `ex:chsh` (value `−2/5`, outside
    `[0, 1]`), so it is not the law of any latent-DAG model.
  * C7 passes on it.

  The source places this Bell structure in exactly this graph [source, `ex:chsh`]: the
  kernel `q_{24}`, after fixing 1 and 3, is a box with inputs `x_1`, `x_3`.

---

## 1. The general invariance theorem

### What the source says [source]

* Theorem `thm:invariant`: "Let p(x_V) be a distribution that is nested Markov with
  respect to an ADMG G (in either the sense of Definitions [global] or [factorization]).
  Let u,w be different valid fixing sequences for the same set W ⊂ V. Then
  φ_u(G) = φ_w(G) and φ_u(p(x_V);G) = φ_w(p(x_V);G)."
* Lemma `lem:permute`: "Let G(V,W) be a CADMG with r,s ∈ F(G) and let q_V be a kernel
  Markov w.r.t. G. Then φ_⟨r,s⟩(G) = φ_⟨s,r⟩(G) and φ_⟨r,s⟩(q_V; G) = φ_⟨s,r⟩(q_V; G)."
  The proof (supplement) shows that the product of the two divisors is symmetric in `r`
  and `s`, in two cases.
  * **(i) The same district.** The second divisor is
    `φ_r(q)(x_s | x_{mb_{G̃}(s)})`, with `G̃ = φ_r(G)`. An m-separation in `G^{|W}` and
    Proposition `prop:ind-preserve-1` (Ordering) turn it into
    `q(x_s | x_{mb(s) ∖ {r}})`. The product of the two divisors is
    `q(x_r, x_s | x_{mb(r) ∖ {s}})`, which is symmetric.
  * **(ii) Different districts.** By `prop:fix-dist-marg`, fixing `r` "is solely to
    marginalize the variable X_r from the density q_{D^r}", so the second divisor is
    `q_{D^s}(x_s | x_{mb(s)})`, the same as when `s` is fixed first.
* `prop:fix-dist-marg` rests on two things:
  * the district factorization `q_V = ∏_D q_D` of a Markov kernel, with `q_D` defined
    by Lemma 15 (`lem:markovfact`, eq. `district-factor-ident`);
  * Theorem `cadmg-equiv`, "P^c_f(G) = P^c_l(G,≺) = P^c_m(G) = P^c_a(G)".
* The theorem: take the first position where `u` and `w` differ, and bubble that vertex
  forward in `w` with `lem:permute`. It stays fixable along the way, by
  `lem:no-backtracking`. Then repeat.
* The proof of `cadmg-equiv` (supplement, § "Equivalence of CADMG Markov properties and
  factorization") goes through four inclusions:
  * `P^c_m ⊆ P^c_a` and `P^c_a ⊆ P^c_m` go through augmented graphs, following Richardson
    (2003);
  * `P^c_l ⊆ P^c_a` goes by induction with Lemma `lem:clique`;
  * `P^c_l = P^c_f` goes by the chain rule and an induction.

### Three points in the source

1. **The set `T` of Lemma 15** [source]. The main text defines
   `T^{(d,D)} ≡ mb_G(d, an_G(D) ∩ (pre_{G,≺}(d) ∪ {d}))`, with the `∪ {d}` in blue (a
   correction). The supplement's copy of the lemma, and the proof of
   `prop:fix-dist-marg`, write `mb_G(d, an_G(D) ∩ pre_{G,≺}(d))`. That is ill-formed,
   since `mb_G(t, A)` needs `t ∈ A`. We follow the main text. The route below does not use
   `T` at all.
2. **Lemma 15's induction** [analysis]. The proof identifies the factors `f^A_D` of an
   ancestral set `A` with those of `A ∖ {t}` ("by the induction hypothesis, all of the
   corresponding densities f^A_D … obey (district-factor-ident)"). That step needs the
   factorization to be unique, and the source does not show this at that point. The
   statement itself holds (C7). The route below defines the factors by the chain rule, so
   no identification is needed.
3. **Case (i) of `lem:permute`** [analysis]. Ordering needs every set of the independence
   to lie in `mb(r) ∪ W`, so `r ∉ mb_{G̃}(s)` is needed. This holds: a fixable `r` has no
   child in its own district, so it is no parent of the district of `s` in `G̃`, which lies
   inside `D ∖ {r}` (C4: `mb_{φ_r G}(s) ⊆ mb(s) ∖ {r}`). The source does not say so.

### Which direction of `cadmg-equiv` invariance needs [source, analysis]

The proof of `lem:permute` uses a Markov kernel in two ways.
* Case (i) uses m-separations, `P^c_m`.
* Case (ii) uses the district factorization and the local property, `P^c_f` and `P^c_l`.

Our hypothesis is the global property, `NestedMarkov`, which gives `P^c_m` for every
reachable kernel. So invariance needs `P^c_m ⊆ P^c_l ⊆ P^c_f`, the direction from
m-separation to factorization, and Lemma 15's order-independence of the factors.

* `P^c_m ⊆ P^c_l` is one family of m-separations, the ordered local ones (C1). The ball
  proves them; no augmented graph is needed.
* `P^c_l ⊆ P^c_f` is the chain rule.
* The inclusions through `P^c_a` are not needed for invariance.

### What phase 3 gives

* `NestedMarkov p` asks `KGlobalMarkov` of the kernel of **every** valid sequence. So when
  `r` and `s` are fixable after a valid `w`, the kernels of `w`, `w ++ [r]` and
  `w ++ [s]` are all globally Markov for their graphs.
  * The source's `lem:permute` assumes only that `q` is Markov. We may assume more, and
    this shortens case (i): the independence is read in `φ_r(q)` directly.
  * Phase 3's K2 checked that `lem:permute` holds for a law that is Markov but not nested
    (the phase-2 law `M'`, the orders ⟨a,c⟩ and ⟨c,a⟩ under the mb definition), as the
    source says.
* The graph half of invariance is free: `fixG` depends only on the set.
* Phase 3 already has the graph facts the bubble needs:
  * `fixable_mono`, which is `lem:no-backtracking` and `prop:sub`;
  * `exists_fixable`;
  * `augW_split`, the hub lemma, which is the source's `lem:add-w`.

### The route [analysis]

Throughout, `q` is a kernel after fixing `W`, positive, with `margK W ∅ q = 1`. In
`q(x_A | x_B)` the fixed vertices are always conditioned on as well, as `margK` does.

* **A. Kernel calculus.** We need the following facts.
  * Fixing keeps a kernel normalized (`lem:fixing-yields-kernel`).
  * The conditional `condK`.
  * From `KIndep` to equal conditionals. If `t ⊥ B | M` and `M ⊆ S ⊆ M ∪ B`, then
    `q(x_t | x_S) = q(x_t | x_M)`.
    * Case (a) of `KIndep` gives this directly.
    * Case (b) gives it when `B` contains every fixed vertex outside `M`, which holds
      wherever we use it.
  * The chain rule along a list.
  * Eqs. `invariance-two`, `invariance-marg` and `invariance-cond` for `fixK`. The
    margins of `φ_r(q)` on subsets of `mb(r) ∪ W` are those of `q`. More generally,
    writing `φ_r(q) = q(x_T) · q(x_R | x_r, x_T)`, the conditionals of `R` given `{r} ∪ T`
    are unchanged.
* **B. Local separation.** These are graph lemmas.
  * The ordered local m-separation (C1), and its form for a fixable vertex (C1').
  * Topological orders as lists.
  * For a fixable `t`, a *`t`-friendly* order: the non-descendants of `t`, then `t`, then
    its descendants.
* **C. Canonical district factors.** For a topological list `o` of the random vertices,
  let `c_v = q(x_v | x_{pre_o(v)})` and `F^o_D = ∏_{v ∈ D} c_v`.
  1. `q = ∏_D F^o_D`, by the chain rule.
  2. `c_v` depends only on `{v} ∪ mb(v, pre_o(v) ∪ {v} ∪ W)`, by C1 and A. That set lies in
     `D_v ∪ pa(D_v)`, with `D_v` the district of `v`. So `F^o_D` depends only on
     `D ∪ pa(D)`.
  3. `F^o_D` does not depend on `o` (Lemma 15's content). Let `x` be the last vertex of
     `o`. It has no random child, so it can be moved to the end of `o'` by adjacent swaps.
     Each swap exchanges `x` with a vertex `y` that is childless in
     `pre(x) ∪ {x, y} ∪ W`.
     * If `x` and `y` are in different districts, C2 and A make both factors unchanged.
     * If they share a district, the chain rule exchanges `c_x c_y` for `c'_y c'_x`
       inside one product.

     Then induct on the rest of the list.
* **D. Fixing drops one factor.** This is `prop:fix-dist-marg` in chain form. For a
  fixable `t` and a `t`-friendly order `o`:
  1. The divisor `q(x_t | x_{mb(t)})` equals `c^o_t`, by C1'. This is
     `prop:fix-with-mb`, the nd form.
  2. So `φ_t(q) = ∏_{v ≠ t} c^o_v`.
  3. The chain-rule factors of `φ_t(q)` along `o` without `t` are the `c^o_v`, by A's
     margins and conditionals. So every district factor of a district not containing `t`
     is kept.
* **E. `lem:permute`.** Let `δ_t(K) = K(x_t | x_{mb(t)})`, the divisor.
  * **(i) The same district `D`.**
    1. `δ_s(φ_r q) = φ_r(q)(x_s | x_{mb(s) ∖ {r}})`. This holds by C1' in `φ_r G` and A,
       since `mb_{φ_r G}(s) ⊆ mb(s) ∖ {r} ⊆ nd_{φ_r G}(s)` (C4).
    2. That equals `q(x_s | x_{mb(s) ∖ {r}})`, by A's margins, since
       `{s} ∪ (mb(s) ∖ {r}) = mb(r)` (C4).
    3. With `M = (D ∪ pa(D)) ∖ {r, s}`, the product of the divisors is
       `q(x_r | x_s, x_M) · q(x_s | x_M) = q(x_r, x_s | x_M)`, which is symmetric.
  * **(ii) Different districts.** `D^s` is a district of both `G` and `φ_r G`.
    1. For `K` Markov and `s` fixable, `δ_s(K) = F_{D^s} / Σ_{x_s} F_{D^s}`. Use an
       `s`-friendly order: `s` comes last in `D^s`, `c_s` is normalized in `x_s`, and the
       other factors of `D^s` do not read `x_s`.
    2. By D, `F^{φ_r q}_{D^s} = F^q_{D^s}`.
    3. By C, both are independent of the order.

    So `δ_s(φ_r q) = δ_s(q)`. Symmetrically `δ_r(φ_s q) = δ_r(q)`, and both products of
    divisors are `δ_r(q) δ_s(q)`.
* **F. The theorem.** By the bubble argument above, with `fixable_mono`.

**Why C is needed: the crossed graph.** Take `cross`: `r ↔ d`, `s ↔ e`, `s → d`, `r → e`.
* `r` and `s` are fixable, in different districts, and neither is a descendant of the
  other.
* `mb(r) = {d, s}` and `mb(s) = {e, r}`.
* An order with `mb(r)` before `r` and `mb(s)` before `s` would need
  `r < e < s < d < r`, a cycle.

So no single order serves both divisors, and the two must be compared through
order-independent factors. Case (ii) in the source hides this in "q_{D^s} unchanged". A
direct m-separation argument with one conditioning set does not work. In the graph
`r → e ← t`, `e → f ↔ s`, the obvious choice needs `e ⊥ t | r, s`, which is false.

**Consequences.**
* `fixSet R p` is the kernel of any valid sequence for `Rᶜ`. So `fixSet` is well defined
  under `NestedMarkov`, and can be frozen.
* The simplified nested factorization (`thm:global-reachable-factorization`) holds for
  every nested Markov law, not only for latent-DAG laws (`fixSet_factor_lat`). After `R`,
  fix the other districts' vertices in reverse topological order. By D they leave the
  factor of `D` untouched, so `φ_{V∖D}(p) = F^{φ_{V∖R}(p)}_D`, and C gives the product.

### Definitions (`Nested/KernelCalc`, `Nested/LocalSep`, `Nested/DistFactor`)

```lean
variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*} (A : ADMG O)

/-- A kernel after fixing `W`: finite, and summing to one over the random vertices
(`lem:fixing-yields-kernel` keeps this). -/
def IsKern (W : Finset O) (q : Kern α) : Prop :=
  (∀ x, q x ≠ ⊤) ∧ ∀ x, margK W ∅ q x = 1
/-- The conditional `q(x_X | x_Z)`, the fixed vertices always conditioned on. -/
noncomputable def condK (W X Z : Finset O) (q : Kern α) : Kern α :=
  fun x => margK W (X ∪ Z) q x / margK W Z q x

def IsAncestral (S : Finset O) : Prop := ∀ a b, A.dir a b → b ∈ S → a ∈ S
/-- The Markov blanket of `t` in the induced graph on `S` (eq. `mb-in-A`). -/
def mbIn (S : Finset O) (t : O) : Finset O
/-- A topological list of a set of vertices: no edge from a later to an earlier one. -/
def IsTopo (o : List O) : Prop := o.Nodup ∧ ∀ i j (hi : i < o.length) (hj : j < o.length),
  i < j → ¬ A.dir o[j] o[i]

/-- The chain-rule factor of `v` along `o`: `q(x_v | x_pre(v))`. -/
noncomputable def chainK (W : Finset O) (q : Kern α) (o : List O) (v : O) : Kern α :=
  condK W {v} (o.takeWhile (· ≠ v)).toFinset q
/-- The district factor: the product of the chain-rule factors of its members. -/
noncomputable def distK (W : Finset O) (q : Kern α) (o : List O) (D : Finset O) : Kern α :=
  fun x => ∏ v ∈ D, chainK W q o v x
```

### Target theorems

```lean
theorem fixK_isKern (hq : IsKern W q) (hpos : ∀ x, q x ≠ 0) (hr : r ∉ W) :
    IsKern (insert r W) (A.fixK W r q)

/-- The ordered local m-separation (C1). -/
theorem local_msep (hS : (A.fixG W).IsAncestral S) (hWS : W ⊆ S) (ht : t ∈ S) (htW : t ∉ W)
    (hch : ∀ c ∈ S, ¬ (A.fixG W).dir t c) :
    ((A.fixG W).augW W).MSepSet ((A.fixG W).mbIn S t) {t}
      (S \ insert t ((A.fixG W).mbIn S t))
/-- The adjacent swap (C2). -/
theorem swap_msep (hS : …) (hWS : W ⊆ S) (hu : …) (hv : …) (huv : v ∉ (A.fixG W).dis u) :
    ((A.fixG W).augW W).MSepSet (S \ {u, v}) {u} {v}

/-- **District factorization** of a Markov kernel (`P^c_m ⊆ P^c_f`, top level). -/
theorem prod_distK (hM : A.KGlobalMarkov W q) (hq : IsKern W q) (hpos) (ho : (A.fixG W).IsTopo o)
    (hset : o.toFinset = Wᶜ) (x) :
    q x = ∏ D ∈ A.districtsIn Wᶜ, A.distK W q o D x
theorem distK_dependsOn (hM) (hq) (hpos) (ho) (hset) (hD : D ∈ A.districtsIn Wᶜ) :
    DependsOn (A.distK W q o D) (D ∪ (A.fixG W).paSet D)
/-- **Lemma 15's content**: the district factors do not depend on the order. -/
theorem distK_order (hM) (hq) (hpos) (ho : …) (ho' : …) (hset : …) (hset' : …)
    (hD : D ∈ A.districtsIn Wᶜ) : A.distK W q o D = A.distK W q o' D

/-- `prop:fix-with-mb`: under the Markov property the divisor is the non-descendant one. -/
theorem fixK_eq_nd (hM) (hq) (hpos) (hr : A.Fixable W r) :
    A.fixK W r q = fun x => q x / condK W {r} ((A.fixG W).desc r)ᶜ.erase r q x
/-- **`lem:permute`**, with the three kernels Markov for their graphs. -/
theorem fixK_comm (hq : IsKern W q) (hpos : ∀ x, q x ≠ 0)
    (hM : A.KGlobalMarkov W q) (hMr : A.KGlobalMarkov (insert r W) (A.fixK W r q))
    (hMs : A.KGlobalMarkov (insert s W) (A.fixK W s q))
    (hr : A.Fixable W r) (hs : A.Fixable W s) (hrs : r ≠ s) :
    A.fixSeqK W [r, s] q = A.fixSeqK W [s, r] q

/-- **`thm:invariant`**: for a nested Markov law, two valid sequences for the same set give
the same kernel. -/
theorem fixSeqK_invariant (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) (hP : A.NestedMarkov ⇑P) {l l' : List O}
    (hl : A.ValidSeq ∅ l) (hl' : A.ValidSeq ∅ l') (h : l.toFinset = l'.toFinset) :
    A.fixSeqK ∅ l ⇑P = A.fixSeqK ∅ l' ⇑P
/-- `fixSet` is the kernel of every valid sequence. -/
theorem fixSet_eq (P) (hpos) (hP) {R : Finset O} {l : List O} (hl : A.ValidSeq ∅ l)
    (h : l.toFinset = Rᶜ) : A.fixSet R ⇑P = A.fixSeqK ∅ l ⇑P
/-- **`thm:global-reachable-factorization`**, for every nested Markov law. -/
theorem fixSet_factor (P) (hpos) (hP) {R : Finset O} (hR : A.Reachable R) :
    A.fixSet R ⇑P = fun x => ∏ D ∈ A.districtsIn R, A.fixSet D ⇑P x
```

### Sanity theorems

* **`cross`**, by `decide`:
  * `r` and `s` are fixable, in different districts;
  * among the 24 orders of the four vertices, none is topological with `mb(r)` before `r`
    and `mb(s)` before `s`;
  * `fixK_comm` applies to it.
* **`two_fix`**: the paper's two sequences give the same kernel for **every** nested
  Markov law. This is an instance of `fixSeqK_invariant`; phase 3 has it only for latent
  laws.
* **`fix_order_matters`** stays as the check that the hypothesis is needed. Its law
  violates `a ⊥ c | b`, so it is not Markov, and the two orders differ.
* `local_msep` and `swap_msep` on the Verma ADMG and on `cross`, by `decide`.
* **Optional, unit 11**: the PR box of C8 in Lean. It is a positive law on `vA`, it is
  `NestedMarkov`, and the instance of `fixSeqK_invariant` holds for it. This is the only
  Lean witness that the theorem says more than `fixSeqK_invariant_lat`. That it is no
  latent-DAG law is the source's Bell inequality, which belongs to a later phase.

### Units

| unit | content | size |
|---|---|---|
| 3 | `Nested/KernelCalc`: `IsKern`, `fixK_isKern`, `condK`, the lemmas from `KIndep` to equal conditionals (decomposition, weak union, sub- and superset of the conditioning set), the chain rule along a list, eqs. `invariance-two/marg/cond` for `fixK` | M |
| 4 | `Nested/LocalSep`: `IsAncestral`, `mbIn`, `IsTopo`, existence of topological and `t`-friendly lists, `local_msep` (C1, C1'), `swap_msep` (C2), the set facts of C4; sanity by `decide`, with `cross` | M–L |
| 5 | `Nested/DistFactor`: `chainK`, `distK`, `prod_distK`, `distK_dependsOn`, `distK_order` (item 2's first direction is here too) | L |
| 6 | `Nested/Permute`: `fixK_eq_nd`, fixing drops one factor and keeps the others, `fixK_comm` | L |
| 7 | `Nested/Invariance`: `fixSeqK_invariant`, `fixSet_eq`, `fixSet_factor`; `two_fix` for every nested Markov law | M |

**[guess]** About 1 800 to 2 600 lines for item 1. This is less than the phase-3 note's
2 000 to 4 000, because no augmented graph is needed, and phase 3 already has fixing,
`KIndep` and the hub lemma.

### Risks, largest first

1. **`distK_order` in `ENNReal`.** The induction runs over list permutations by adjacent
   swaps. Each swap needs C2, two `KIndep` steps and the chain rule on a pair, with
   division, positivity and finiteness at every step.
   * Mitigation: carry `IsKern` and positivity as invariants, prove the chain rule and
     the pair exchange once in cross-multiplied form, and divide once.
   * Phase 3's `fixK_Q` and `funOf_lat` had the same shape.
2. **Topological lists.** `ADMG` has a rank, not an order.
   * Lists are needed, sorted by rank with ties broken through `Fintype.equivFin`, and
     `t`-friendly lists are built from them.
   * `List.Perm` reasoning has been slow before (phase 3 listed orders explicitly,
     because `List.permutations` does not reduce).
   * Mitigation: no `decide` over permutations in proofs, only in sanity theorems on four
     vertices.
3. **The source's gaps** (the three points above). We do not follow the source's proofs
   literally there. Every replaced step is checked (C1, C2, C4, C7).
4. **Scope.** Items 1 and 2 share units 3 to 5. If item 1 stalls in unit 6, item 2 can
   still be finished from units 3 to 5 and 8.

---

## 2. The global nested Markov property and the nested factorization

### What the source says [source]

* Def. `dfn:factorization-definition`: "p(x_V) nested Markov factorizes with respect to
  G(V) if, for all valid fixing sequences w in G, there exist kernels
  {f^w_D(x_D | x_{pa_G(D) ∖ D}) : D ∈ D(φ_w(G))} such that
  φ_w(p(x_V);G) = ∏_{D ∈ D(φ_w(G))} f^w_D(x_D | x_{pa_G(D) ∖ D})."
* Prop. `prop:nested_global_factorization`: "a distribution p(x_V) is globally nested
  Markov if and only if it nested Markov factorizes". Proof: "This follows immediately by
  equivalence of the CADMG global property and CADMG factorization."
* `P^c_f(G)` (eq. `tian-factor`) asks for a factorization "for every ancestral set A",
  with "kernels f^A_D".

### Lean's `NestedFactorizes` against the source [analysis]

Phase 3 defined (unit 6, `Nested/TianSeq`):

```lean
def NestedFactorizes (A : ADMG O) (p : Kern α) : Prop :=
  ∀ l, A.ValidSeq ∅ l → ∃ f : Finset O → Kern α,
    (∀ D ∈ A.districtsIn l.toFinsetᶜ, DependsOn (f D) (D ∪ (A.fixG l.toFinset).paSet D)) ∧
    ∀ x, A.fixSeqK ∅ l p x = ∏ D ∈ A.districtsIn l.toFinsetᶜ, f D x
```

It differs from the source in two ways, and from `P^c_f` in a third.

1. **No normalization.** The source asks for kernels `f^w_D`. Lean asks only for
   nonnegative functions that depend on `D ∪ pa(D)`.
2. **Parents in `φ_w(G)`.** The source writes `pa_G(D)`. The two agree, because fixing
   keeps the parents of random vertices (the source's proposition after
   `prop:districts-after-fixing`).
3. **Top level only.** Both definitions ask for the factorization only at the top of each
   reachable graph, while `P^c_f` asks for it on every ancestral set. So the source's
   "immediately" hides a step. An ancestral set `S` of `φ_w(G)` is reached by fixing the
   vertices outside it, childless ones first, and:

   **Fixing a childless vertex of a kernel that factorizes at the top is marginalizing
   it.** If `r` has no child, `r` lies in no `pa(D)`. So `q(x_r | everything else)` is
   `f_{D^r} / Σ_{x_r} f_{D^r}`, a function of `{r} ∪ mb(r)`. Hence the divisor
   `q(x_r | x_{mb(r)})` is that conditional, and `φ_r(q) = Σ_{x_r} q`.

   With the factorization of the extended sequence, every ancestral margin factorizes
   over the districts of `G_S`. This is `P^c_f` without normalization.

**Conclusion [analysis].** For positive laws, Lean's `NestedFactorizes`, the source's
definition with kernels, and `NestedMarkov` are equivalent.
* The direction from Markov to factorization builds normalized factors: chain-rule
  factors are conditionals.
* The direction from factorization to Markov never uses normalization.

So Lean's weaker-looking definition is the right one to freeze. A literal transcription
`NestedFactorizesK`, with kernel factors, can be proved equivalent at little cost, as a
check on the freeze.

**Why every valid sequence is needed.** Take the collider `a → b ← c` and
`q = f_a(a) f_c(c) k(b | a, c) N(a, c)`, with `N` not a product and `q` normalized. It
factorizes at the top, but `a` and `c` are dependent, although m-separated. Fixing `b`
exposes it: `φ_b(q) = f_a f_c N` must split over `{a}` and `{c}`.

### The route [analysis]

* **Markov ⇒ factorizes** (`P^c_m ⊆ P^c_f`, top level). For a valid `l`, take a
  topological list of the random vertices of `A.fixG l.toFinset`. Then:
  * `f D = distK … D`;
  * `prod_distK` gives the product;
  * `distK_dependsOn` gives the dependence.

  This is unit 5 of item 1. Order independence is not needed here.
* **Factorizes ⇒ Markov** (`P^c_f ⊆ P^c_m`). Given `X ⊥ Y | Z` in `G^{|W}`:
  1. `augW_split` (phase 3) separates one side, say `X`, from `Y' = Y ∪ (W ∖ Z)` as well,
     and `X ∩ W = ∅`.
  2. Let `S = an(X ∪ Y' ∪ Z)`. It is ancestral and contains `W`. The margin on `S`
     factorizes over the districts of `G_S`, by the extended sequences and the childless
     step.
  3. **The separator (C3).** The closure `L` of `X` under the hyperedges `D ∪ pa(D)`,
     passing only outside `Z`, misses `Y'`. So every factor has its vertices in `L ∪ Z`
     or in `(S ∖ L) ∪ Z`, and the margin is `F(L, Z) · G(S ∖ L, Z)`.
  4. Summing out `L ∖ X` and `(S ∖ L) ∖ (Y ∪ Z)` gives `F'(X, Z) · G'(Y, Z, W)`. The
     ratio in `FunOf W q X Y Z` is then `F'(X, Z) / Σ_X F'(X, Z)`, which depends only on
     `X ∪ Z`. This is case (a) of `KIndep`.

  This is the kernel form of the library's d-separation soundness:
  * `Lauritzen.moral_sep_of_dsep_lauritzen` corresponds to step 3;
  * `Soundness/Separator` and `product_form_mono` correspond to step 4.

### Definitions (`Nested/Separator`)

```lean
/-- The closure of `X` under the hyperedges `D ∪ pa(D)`, `D` a district of `(A_S)^{|W ∩ S}`,
through vertices outside `Z`: separation in the augmented graph of `A_S`, without the
graph. -/
def famClosure (W S Z X : Finset O) : Finset O      -- by iteration, decidable
/-- The source's definition literally: the factors are kernels. -/
def NestedFactorizesK (p : Kern α) : Prop :=
  ∀ l, A.ValidSeq ∅ l → ∃ f : Finset O → Kern α,
    (∀ D ∈ A.districtsIn l.toFinsetᶜ,
      DependsOn (f D) (D ∪ (A.fixG l.toFinset).paSet D) ∧ ∀ x, sumOut D (f D) x = 1) ∧
    ∀ x, A.fixSeqK ∅ l p x = ∏ D ∈ A.districtsIn l.toFinsetᶜ, f D x
```

### Target theorems

```lean
/-- Fixing a childless vertex of a kernel that factorizes at the top marginalizes it. -/
theorem fixK_childless (hf : top factorization of q after W) (hr : r ∉ W)
    (hch : ∀ c, ¬ (A.fixG W).dir r c) (hpos) : A.fixK W r q = sumOut {r} q
/-- **The separator (C3, the direction used)**: m-separation in `G^{|W}` separates the
closure in `an(X ∪ Y ∪ Z)`. -/
theorem famClosure_disjoint (h : ((A.fixG W).augW W).MSepSet Z X Y) (hXZ) (hYZ) (hXY) :
    Disjoint (A.famClosure W ((A.fixG W).anc (X ∪ Y ∪ Z)) Z X) Y
/-- A product along a separator gives a kernel independence. -/
theorem kIndep_of_product …
theorem nestedFactorizes_of_nestedMarkov (P : PMF (Assignment (α := α) Finset.univ))
    (hpos : ∀ x, P x ≠ 0) (h : A.NestedMarkov ⇑P) : A.NestedFactorizes ⇑P
theorem nestedMarkov_of_nestedFactorizes (P) (hpos) (h : A.NestedFactorizes ⇑P) :
    A.NestedMarkov ⇑P
/-- **`prop:nested_global_factorization`**. -/
theorem nestedMarkov_iff_nestedFactorizes (P) (hpos) :
    A.NestedMarkov ⇑P ↔ A.NestedFactorizes ⇑P
theorem nestedFactorizes_iff_K (P) (hpos) : A.NestedFactorizes ⇑P ↔ A.NestedFactorizesK ⇑P
```

### Sanity theorems

* **C3 both ways on the Verma ADMG**, by `decide +kernel`. For all disjoint triples,
  `famClosure` misses `Y` exactly when `MSepSet` holds. Phase 2 decided a similar sweep
  in about 7 s.
* `nestedFactorizes_lat` (phase 3) now also follows from `nestedMarkov_lat` through the
  equivalence. The two proofs must agree.
* Optional, `top_factor_not_markov`: the collider law above. It factorizes for the empty
  sequence but is not `NestedMarkov`. It uses exact natural-number weights, as
  `fix_order_matters` does.

### Moral (augmented) graphs or walks

* **Item 1 needs no augmented graph.** It uses three families of m-separations (C1, C1',
  C2), each proved with the ball of `ADMG.msep_iff_ball`.
* **Item 2's direction "factorizes ⇒ Markov" needs a separator statement.** It is
  equivalent to separation in the augmented graph `(G_A)^a`: in an ADMG, the augmented
  graph is the union of the cliques `D ∪ pa(D)` [analysis; C3 checks the equivalence].
  * We propose not to define the augmented graph as a graph. `famClosure` is a `Finset`
    closure, computed by iteration like `ccIn`.
  * We prove the one direction we need by the ball, as `Lauritzen.lean` (183 lines) does
    for DAGs. Take a chain of hyperedges avoiding `Z`, and follow it with an m-ball
    through each district. At a collider of `D`, the case split is the one of
    `Lauritzen.up_at_collider`: an ancestor of `Z` bounces, an ancestor of `x` climbs, an
    ancestor of `y` descends.
  * The alternative goes through phase 1's A2 (`msep_iff_dsep`) and the existing
    Lauritzen theorem on the canonical DAG of `G^{|W}`. It needs a translation of
    ancestral sets and moral separation between `canon` and the ADMG. This is not
    obviously shorter, and it pulls the `O ⊕ (O × O)` vertex type into the kernel side.
* **The source's own proof** goes `P^c_f ⊆ P^c_l ⊆ P^c_a ⊆ P^c_m`, through augmented graphs
  and `lem:clique`. Our direct `P^c_f ⊆ P^c_m` skips `P^c_l` and `P^c_a`.

### Units

| unit | content | size |
|---|---|---|
| 5 | (shared with item 1) `nestedFactorizes_of_nestedMarkov`, `NestedFactorizesK` | (in 5) |
| 8 | `Nested/Separator`: `famClosure`, `famClosure_disjoint` (and the converse, as sanity), `kIndep_of_product`, `fixK_childless`, `nestedMarkov_of_nestedFactorizes`, the two equivalences; sanity on `vA` | L |

**[guess]** About 600 to 900 lines beyond units 3 to 5.

### Risks, largest first

1. **`famClosure_disjoint` by the ball.** The m-ball has marks, the hub `W`, and colliders
   inside a district.
   * Mitigation: `Lauritzen.lean` as the template, and phase 3's `hub_connect` and
     `augW_split` for `W`.
   * C3 checked the statement on 3.9 million queries.
2. **Ancestral margins as kernels of extended sequences.** The margin on `S` must be the
   kernel of `l ++ (childless vertices outside S)`, which is a `fixSeqK` along an appended
   list.
   * Mitigation: `fixSeqK_append` (phase 3) and an induction with `fixK_childless`.
3. **Fixed vertices in the product form.** `margK` sums over random vertices only. The
   factor that holds `W ∖ Z` must be the one away from `X`, which `augW_split`
   guarantees.

---

## 3. A8, `exo_represent`: the forward projection lemma

### What phase 1 said [source: `docs/design-admg.md`]

"A8 `exo_represent` (the forward projection lemma, optional): every model on `G` is
represented by a model on `exo G U` with the same laws, the latent `u` becoming its noise
`ε_u` with values in the functions from `u`'s parent values to `u`'s values."

### What it buys

The phase-3 statements about laws assume root latents.
* For the graph statements, A1 and A5 already remove the hypothesis.
* For the law statements, A8 gives, for every model `M` on `G`, a model `M'` on
  `exo G U`, whose latents are roots (`exo_root`), with the same observed and
  interventional laws. Then:
  * **`nestedMarkov_lat` holds for every model on `G`**: `nestedMarkov_lat` on `M'`, then
    `proj_exo`.
  * **`fixSeqK_eq_do` holds for every model on `G`**, through the interventional laws.
  * **Invariance for every latent-DAG law** follows from item 1, or directly from
    `fixSeqK_invariant_lat` on `M'`.
  * **`fixSeqK_eq_Q`** transfers only as a statement about `Q` of `M'`. `Q` of a model
    whose latents have parents is a different object, and this note does not propose to
    restate it.
  * **`idCheck_eq_idCheckF`** without `hroot` needs no A8: A5, then phase 3 on
    `exo G U`, then A1. It is a cheap corollary.

### Finite types are needed, and the library has them [analysis]

**A8 is false for countably infinite value types.** Take `a → u`, `u → b`, `u → c`, with
`u` latent and all values in `ℕ`. Let `a` have full support (on `ℕ ∖ {0}`), let
`u | a` be uniform on `{1, …, a}`, and let `b = c = u`.

`exo G U` has the edges `a → b`, `a → c`, `u → b` and `u → c`. Suppose a model on it,
with a latent law `ν` (a `PMF`, so with countable support), had the same observed law.
1. Given `a`, the law of `(b, c)` is concentrated on the diagonal.
2. So for every `ε` in the support of `ν`, the kernels of `b` and `c` given `(a, ε)` are
   the same point mass `g(a, ε)`.
3. Then `ν{ε : g(a, ε) = j} = 1/a` for `j ≤ a`.
4. Pick `ε₀` with `ν(ε₀) = w > 0` and `a > 1/w`. The value `g(a, ε₀)` carries mass at
   least `w > 1/a`, a contradiction.

The argument works for any DAG with root latents and the same projection, since finitely
many discrete latents have a discrete joint law.

**[guess]** Whether a positive variant can be represented (the example has zeros) is
open. Noise makes the diagonal argument fail.

**For this library this costs nothing.** `CausalModel` has the field
`fin : ∀ v, Fintype (α v)`, so every model has finite value types. With finite types, the
product of the kernels of `u` over the finitely many parent configurations is a `PMF` on
the response functions. The coupling argument then gives equal laws (C5: exact equality
on 395 instances, including interventions).

The counterexample matters for phase 6, where Causalean's laws are measures. There a
response-function representation needs a measurable product, not a discrete one.

### Definitions (`ADMG/Represent`, with `V : Type`, as `ADMG/Embed`)

```lean
/-- The value types of the representation: a latent `u` carries a response function, from
the values of its parents in `G` to a value of `u`; an observed vertex keeps its type, up
to the bijection `wrapR`. -/
def respTypes (G : DAG V) (U : Finset V) (α : V → Type) (v : V) : Type
/-- The law of a latent's response function: independent draws, one for each parent
configuration (`PMF.ofFintype` of the product of the kernel values). -/
noncomputable def respLaw (M : G.CausalModel α) (u : V) : PMF (respTypes G U α u)
/-- The representation on `exo G U`. An observed `c` computes the latents on its paths
through latents from their response functions and its observed parents in `exo G U`, then
draws from `M.kernel c`. -/
noncomputable def represent (M : G.CausalModel α) : (exo G U).CausalModel (respTypes G U α)
```

The definition of `respTypes` is the unit's first choice. One option is
`if v ∈ U then … else α v`, with casts. The other is a uniform
`(∀ w : {w // w ∈ G.parents v ∧ v ∈ U}, α w.1) → α v`, which for an observed `v` is a
function from a one-point type. Either way, observed values are carried by an
equivalence `wrapR`, as A4 does with `wrapS`.

### Target theorems

```lean
/-- **A8**: every model on `G` is represented on `exo G U`, with the same observed and
interventional laws (the mirror of `exo_embed`). -/
theorem exo_represent (M : G.CausalModel α) :
    ∃ M' : (exo G U).CausalModel (respTypes G U α),
      (∀ (S : Finset V) (hS : S ⊆ Uᶜ), M'.marginal S = (M.marginal S).map (wrapR G U hS)) ∧
      ∀ (X : Finset V) (hX : X ⊆ Uᶜ) (x : Assignment (α := α) X) (S : Finset V)
        (hS : S ⊆ Uᶜ), (doModel M' X (wrapR G U hX x)).marginal S =
          ((doModel M X x).marginal S).map (wrapR G U hS)

-- `Nested/General`: relabelling the values of a kernel coordinatewise commutes with
-- `fixSeqK` and preserves `KIndep` and `NestedMarkov`; then
theorem nestedMarkov_general (M : G.CausalModel α) (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) :
    (ADMG.proj G U).NestedMarkov (obsK U M)
theorem fixSeqK_eq_do_general (M) (hpos) (l) (hl) (xv) (a) : …   -- as `fixSeqK_eq_do`, no `hroot`
theorem idCheck_eq_idCheckF_general (X Y : Finset {v // v ∉ U}) (hXY : Disjoint X Y) :
    IdAlgo.idCheck G U (X.map (Function.Embedding.subtype _))
      (Y.map (Function.Embedding.subtype _)) = (ADMG.proj G U).idCheckF X Y
```

### Sanity theorems

* Phase 1's latent chain `chainLat` (`a → u₁ → u₂ → y`, `u₁ → x`, `x → y`), whose latent
  `u₂` has a latent parent: by `decide`, the observed parents in `exo` of `y` are those
  the representation reads; and `nestedMarkov_general` applies to its models.
* `exo_represent` composed with `exo_embed` (A4) on a graph with root latents, where
  `exo G U = G`: both directions give back the observed law.

### Units

| unit | content | size |
|---|---|---|
| 9 | `ADMG/Represent`: `respTypes`, `wrapR`, `respLaw`, `represent`, the joint as a sum over response functions, `exo_represent` with interventions | L |
| 10 | `Nested/General`: relabelling invariance of `fixSeqK`, `KIndep` and `NestedMarkov`; `nestedMarkov_general`, `fixSeqK_eq_do_general`, `idCheck_eq_idCheckF_general`; sanity on `chainLat` | M |

**[guess]** About 700 to 1 100 lines. A4 took 479 lines in one unit, and A8's coupling
argument is of the same kind.

### Risks, largest first

1. **Value-type transport.**
   * `respTypes` on observed vertices is not definitionally `α`, so every observed
     statement goes through `wrapR`, and `NestedMarkov` must be transported along a
     coordinatewise bijection.
   * Phase 2 needed `castE`, and A4 needed `castTo` and `wrapS`.
   * Mitigation: prove one relabelling lemma for `sumOut`, `fixK` and `KIndep`, and use
     it everywhere.
2. **The joint as a sum over response functions.**
   * The observed joint of `represent M` sums the response-function law over all
     functions.
   * Grouping by the latent values they induce gives `M`'s latent kernels, because each
     latent reads one parent configuration.
   * This is the technical core, the counterpart of A4's `fullJoint_embed`, with the same
     rank induction.
3. **No `PMF.pi` in Mathlib** [guess]. The product law over parent configurations is
   built with `PMF.ofFintype` and `Finset.prod_univ_sum`.

---

## 4. `KIndep` with nothing fixed is `CondIndep`

### What the source says [source]

"This definition reduces to ordinary conditional independence in the case W = ∅."
(after Def. `def:ind`).

### What phase 3 has, and what is missing

* `funOf_empty_iff` (unit 4): for a positive `P` on full assignments, case (a) is the
  cross-multiplied form, with `margK`.
* Unit 8 moved the link to `CausalModel.CondIndep` to 3b (`docs/design-phase3.md`,
  progress, v4.328).

Three things are missing:
* case (b), which is the same by symmetry;
* `margK ∅` against `Graphoid.marg`;
* for models, `margK` of `obsK U M` against `M.marginal`, which `margK_toObs` (unit 8)
  nearly gives.

No hypothesis on the latents is needed.

### Target theorems (`Nested/CondIndep`)

```lean
theorem kIndep_empty_iff (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) {X Y Z : Finset O}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    ADMG.KIndep ∅ ⇑P X Y Z ↔ Graphoid.CondIndep P X Y Z
theorem kIndep_obsK_iff (M : G.CausalModel α) (hpos : ∀ b, M.marginal Uᶜ b ≠ 0)
    {X Y Z : Finset {v // v ∉ U}} (hXY) (hXZ) (hYZ) :
    ADMG.KIndep ∅ (obsK U M) X Y Z ↔
      M.CondIndep (X.map (Function.Embedding.subtype _)) (Y.map (Function.Embedding.subtype _))
        (Z.map (Function.Embedding.subtype _))
/-- The ordinary global Markov property is the empty sequence of the nested one. -/
theorem condIndep_of_nestedMarkov (M) (hpos) (h : (ADMG.proj G U).NestedMarkov (obsK U M))
    {X Y Z} (hXY) (hXZ) (hYZ) (hsep : (ADMG.proj G U).MSepSet Z X Y) :
    M.CondIndep (X.map _) (Y.map _) (Z.map _)
```

### Sanity theorems

* With `nestedMarkov_lat`, `condIndep_of_nestedMarkov` gives a second proof that
  m-separation is sound for root-latent models. Phase 1 proved this through A3 and
  `dsep_sound_set`; the two must agree.
* On the Verma model, `a ⊥ c | b` from `verma`'s `NestedMarkov` and the empty sequence,
  against `VermaConverse.implied_pair_iff`.

### Units and risks

Unit 2, `Nested/CondIndep`, size S, about 100 to 200 lines [guess].

Risk: the bookkeeping between `margK` on the subtype's full assignments, `toObs`,
`Graphoid.marg` and `M.marginal`. Phase 3's `margK_toObs` and `map_restrict_eq_tsum`
cover most of it.

---

## Essential, optional, and the order

| part | status |
|---|---|
| (4) `kIndep_empty_iff`, `kIndep_obsK_iff`, `condIndep_of_nestedMarkov` | essential, small: it makes the source's "reduces to ordinary conditional independence" a theorem |
| (2) Markov ⇒ factorizes; `NestedFactorizesK` | essential; it shares units 3 to 5 with item 1 |
| (2) factorizes ⇒ Markov, with the separator | essential: without it `NestedFactorizes` cannot be frozen |
| (1) `fixK_comm`, `fixSeqK_invariant` | essential: the headline of 3b |
| (1) `fixSet_eq`, `fixSet_factor` | essential and cheap: they let `fixSet` be frozen |
| (3) A8, `nestedMarkov_general`, `fixSeqK_eq_do_general`, `idCheck_eq_idCheckF_general` | essential for the stated aim; independent of (1) and (2) |
| unit 11: the PR box of C8 is `NestedMarkov` in Lean | optional (L) |
| `top_factor_not_markov`; the converse of `famClosure_disjoint` | optional sanity (S each) |
| the Bell inequality (the PR law is no latent-DAG law) | a later phase |
| the ordered local nested property (`thm:global_local`), saturation (`cor:complete-saturated`), Tian's constraint algorithm (`thm:tian_equals_nested`) | could wait |
| `fixSeqK_eq_Q` for latents with parents, or A8 for measures | phase 6, with Causalean |

**The order.**
1. **Unit 1**: the checks script, committed.
2. **(4) first.** It is small and independent, and it gives an early check on the
   bookkeeping between kernels and models.
3. **The shared foundation**, units 3 to 5: the kernel calculus, local separation and
   district factors. It ends with item 2's first direction, a complete theorem that tests
   the chain-rule machinery on an easier target than invariance.
4. **(1)**, units 6 and 7: `lem:permute`, then invariance and its consequences.
5. **(2)'s second direction**, unit 8: the separator. It is independent of units 6 and 7,
   and its risk is a graph lemma, so it can run before them if unit 6 stalls.
6. **(3)**, units 9 and 10. It is independent of everything above and comes last, because
   the phase's main purpose is the theory of nested Markov laws, not the reach of the
   latent-DAG bridge.

## Units

| unit | content | size | tag |
|---|---|---|---|
| 1 | `verification/nested3b_checks.py` and its output: C1–C8 of this note, with the mutation tests. No Lean. | S | v4.333 |
| 2 | `Nested/CondIndep`: item 4 | S | v4.334 |
| 3 | `Nested/KernelCalc`: kernel calculus | M | v4.335 |
| 4 | `Nested/LocalSep`: local separation, topological lists, `cross` | M–L | v4.336 |
| 5 | `Nested/DistFactor`: district factors, order independence, `nestedFactorizes_of_nestedMarkov`, `NestedFactorizesK` | L | v4.337 |
| 6 | `Nested/Permute`: `fixK_eq_nd`, dropping a factor, `fixK_comm` | L | v4.338 |
| 7 | `Nested/Invariance`: `fixSeqK_invariant`, `fixSet_eq`, `fixSet_factor`, `two_fix` for all nested Markov laws | M | v4.339 |
| 8 | `Nested/Separator`: `famClosure`, the separator, `nestedMarkov_of_nestedFactorizes`, the equivalences | L | v4.340 |
| 9 | `ADMG/Represent`: A8 | L | v4.341 |
| 10 | `Nested/General`: relabelling, `nestedMarkov_general`, `fixSeqK_eq_do_general`, `idCheck_eq_idCheckF_general` | M | v4.342 |
| 11 | Optional: `Nested/PRBox`, the PR box of C8 as a `NestedMarkov` law on `vA`, and the invariance instance | L | — |
| 12 | Docs (HANDOFF, README, `results.md`, roadmap), axioms in `verification/AxiomCheck.lean`, the freeze proposal; stop | S | v4.343 |

* Each unit is one commit and one tag, after `CHECK OK` and `PHASES OK`.
* As in phase 3, the units run without a stop, unless a check finds a counterexample or
  something needs the owner's decision.
* The phase stops before the freeze.

**[guess]** In total, about 3 000 to 4 500 lines of Lean without unit 11, and 3 500 to
5 500 with it.

## Questions for the owner

1. **Scope and order.** All four items, in the order above? A8 last?
2. **`NestedFactorizes`.** Keep phase 3's definition (top level, no normalization),
   freeze it after the equivalence, and add the literal `NestedFactorizesK` with
   `nestedFactorizes_iff_K` as a check (recommended)?
3. **The separator.** The direct proof by the ball, on the pattern of `Lauritzen.lean`
   (recommended), or the route through the canonical DAG (A2) and the existing Lauritzen
   theorem?
4. **Unit 11.** The PR box as a Lean witness that general invariance says more than the
   latent-DAG case.
   * Recommendation: defer it, together with the Bell inequality that shows the law is no
     latent-DAG law.
   * Without that inequality, unit 11 shows only that a particular law is nested Markov.
5. **A8.** For the library's models, which have finite value types by `CausalModel.fin`,
   with the infinite-type counterexample recorded as a remark only, and no Lean for it
   (recommended)?
6. **Standing hypotheses.** Positive laws, as a `PMF` on full assignments with every value
   nonzero, as in phase 3?

## Freeze plan

At the end of the phase, `verification/phases.txt` gets a line

```
phase3b  v4.3NN     verification/StatementsPhase3b.lean  verification/statements_phase3b.txt
```

where `v4.3NN` is the tag of the freezing commit. `StatementsPhase3b.lean`, with
`set_option pp.fullNames true` and `pp.proofs false` as in phases 2 and 3, prints the
following.

* **Definitions:**
  * the nested factorization, now tested: `ADMG.DependsOn`, `ADMG.NestedFactorizes`,
    `ADMG.NestedFactorizesK`;
  * fixing by sets, now well defined: `ADMG.fixSet`;
  * the factor calculus: `ADMG.IsKern`, `ADMG.condK`, `ADMG.IsAncestral`, `ADMG.mbIn`,
    `ADMG.IsTopo`, `ADMG.chainK`, `ADMG.distK`;
  * the separator: `ADMG.famClosure`;
  * A8: `ADMG.respTypes`, `ADMG.wrapR`, `ADMG.respLaw`, `ADMG.represent`;
  * the helpers they depend on that no earlier phase prints, as in the phase-3
    proposal.
* **Statements:**
  * item 4: `kIndep_empty_iff`, `kIndep_obsK_iff`, `condIndep_of_nestedMarkov`;
  * item 2: `nestedFactorizes_of_nestedMarkov`, `nestedMarkov_of_nestedFactorizes`,
    `nestedMarkov_iff_nestedFactorizes`, `nestedFactorizes_iff_K`, `famClosure_disjoint`;
  * item 1: `local_msep`, `prod_distK`, `distK_order`, `fixK_eq_nd`, `fixK_comm`,
    `fixSeqK_invariant`, `fixSet_eq`, `fixSet_factor`;
  * item 3: `exo_represent`, `nestedMarkov_general`, `fixSeqK_eq_do_general`,
    `idCheck_eq_idCheckF_general`;
  * the sanity theorems on `cross` and `two_fix`.
* **Their axioms.**

**The phase-3 freeze is untouched.**
* Nothing in `StatementsPhase3.lean` changes.
* `NestedFactorizes` and `fixSet` are defined in phase 3's `Nested/TianSeq` but were not
  frozen. They are frozen now, with the theorems that test them.
* If item 2 shows that `NestedFactorizes` must change, that is the owner's decision
  before the freeze, and `nestedFactorizes_lat` changes with it.

**Who writes what**, as `CLAUDE.md` requires.
* `phases.txt` and the phase files are the owner's.
* Unit 12 proposes the content of `StatementsPhase3b.lean` in this note. With the owner's
  go-ahead, it writes the file and the manifest line in one commit.
* The owner runs `scripts/check_phases.sh --baseline phase3b`.
* The freezing commit is tagged, and `check_phases.sh` is run again after the tag.

## Decisions

The owner's answers, 3 December 2026:

1. **Scope and order.** All four items, in the order of the note, A8 last.
2. **`NestedFactorizes`** keeps phase 3's definition (top level, no normalization). The
   literal `NestedFactorizesK`, with kernel factors, is added with
   `nestedFactorizes_iff_K` as a check.
3. **The separator** is proved directly, by the ball, on the pattern of `Lauritzen.lean`.
4. **Unit 11** (the PR box as a Lean witness) is deferred, together with the Bell
   inequality.
5. **A8** is for finite value types. The infinite-type counterexample is recorded as a
   finding in `docs/results.md`, with a note that it matters for phase 6 and Causalean's
   measure-theoretic laws.
6. **Standing hypothesis:** positive laws.

Unit 1 comes first, with the scratch scripts. Units 2 to 10 and 12 then run without a
stop, unless a check finds a counterexample or something needs the owner's decision; the
phase stops before the freeze.

## Progress

* `v4.332`: this note.
* `v4.333`, unit 1: `verification/nested3b_checks.py` and `nested3b_checks_output.txt`, the
  checks C1 to C8 of section 0 and the mutation tests in one script (about two minutes);
  the owner's decisions; the A8 counterexample in `docs/results.md`. All as in the note;
  no counterexample.
* `v4.334`, unit 2: `Nested/CondIndep` and `Examples/Nested3b`, as planned:
  `kIndep_empty_iff` through the cross-multiplied form of both cases and
  `Graphoid.mass = margK ∅` (`mass_eq_margK`); `kIndep_obsK_iff` for the kernel of any
  model, by comparing masses on full assignments of `G` (the latents get arbitrary values);
  `condIndep_of_nestedMarkov`, and with `nestedMarkov_lat` a second proof of the soundness
  of m-separation for root latents (`condIndep_of_msep_lat`). Sanity: `a ⊥ c | b` on the
  Verma graph (`verma_a_c_b`). About 210 lines.
* `v4.335`, unit 3: `Nested/KernelCalc`, as planned, about 590 lines. `PosKern W q` (positive,
  summing to one) carries positivity and finiteness of every marginal. Both cases of
  `KIndep` give the cross-multiplied form (`cross_of_kIndep`); W-dependence is handled by
  `dependsOn_condK_of_kIndep`, which needs every fixed vertex in `X ∪ Y ∪ Z`. The chain rule
  is stated for lists with `preL` (defined by recursion, not `takeWhile`), and the
  telescoping sum `sumOut_prod_suffix` for any factors along a list, so that it serves the
  factors of `φ_r(q)` (all factors of `q` but `r`'s) as well.
* `v4.336`, unit 4: `Nested/LocalSep`, about 540 lines, and the crossed graph in
  `Examples/Nested3b`. The three separations C1, C1', C2 are instances of one invariant of
  the ball (`msep_of_district`): states in the district, members of the conditioning set
  entered by a tail, and vertices outside the ancestral set entered by an arrowhead. The
  Markov blanket in the graph induced on `S` is `A.mb (W ∪ Sᶜ) t`, so no new definition
  `mbIn` was needed. Topological lists are `List.Pairwise`; `cross_no_common_order` is
  proved from `preL` by hand, not by `decide` over permutations.
* `v4.337`, unit 5: `Nested/DistFactor`, about 780 lines. Order independence is proved for
  good lists (distinct, topological, with an ancestral set), not only for full ones, so the
  induction can drop the last vertex: the last vertex of one list is bubbled to the end of
  the other (`bubble`), and the two lists then agree on it. One swap (`prod_swap`) uses
  `swap_msep` when the two vertices are in different districts and the chain rule on the
  pair otherwise. `nestedFactorizes_of_nestedMarkov` needs no order independence, as the
  note said; `NestedFactorizesK` is proved along with it.
* `v4.338`, unit 6: `Nested/Permute`, about 480 lines, as in steps D and E. The divisor of
  a fixable vertex is written two ways: as its chain-rule factor along a friendly list
  (`chainK_friendly`, C1'), and as its district factor over the sum of that factor
  (`divisor_eq_distK`, for any topological list, by `distK_order`). Fixing `r` keeps the
  other chain-rule factors along an `r`-friendly list (`chainK_fixK`), by a telescoping
  sum over a set no outside factor reads (`sumOut_prod_chainK_sub`). `fixK_comm` takes the
  three kernels to be globally Markov, as planned; it needs no hypothesis that `s` stays
  fixable after `r`, since `fixable_mono` gives it.
* `v4.339`, unit 7: `Nested/Invariance`, about 290 lines. The hypothesis is carried as
  `NestedMarkovFrom W q` (every kernel reached after `W` is globally Markov), which passes
  to the kernels reached; `fixSeqK_invariant` is its case `W = ∅`. The bubble moves the
  first vertex of one sequence to the front of the other, so the induction is on the first
  sequence and no position argument is needed. `fixSet_factor` fixes the vertices outside
  a district in decreasing rank (`fixRest`), which is fixable at each step, and uses
  invariance for the sequence that `fixSet` chose; no extension lemma from
  `intrinsic_of_district` was needed. `Examples/Nested3b` has `two_fix` for every nested
  Markov law.
* `v4.340`, unit 8: `Nested/Separator`, about 680 lines. The separator is proved for any
  graph `C` whose edges are edges of `B`, with the hyperedges inside the ancestors; the
  ball invariant is "the ball from some vertex of `X` reaches the vertex"
  (`ballArr_hyper`): a reached vertex with no descendant in `Z` is an ancestor of `X` (so
  the ball restarts there with a tail) or of `Y` (a contradiction). The induced graph is
  `A.fixG (W ∪ Sᶜ)`, so no new graph is defined. The factorization hypothesis is carried
  as `FactorFrom W q`, as `NestedMarkovFrom` in unit 7. **Deviation from the note:**
  `famClosure` is defined by `Relation.ReflTransGen` through a classical filter, not by
  iteration, so it is not decidable, and the sanity check "C3 both ways on the Verma ADMG
  by `decide`" is not in Lean. The direction used is proved for every ADMG; the other
  direction was checked by the scripts (C3 in `verification/nested3b_checks.py`).
* `v4.341`, unit 9: `ADMG/Represent`, about 450 lines, A8 `exo_represent` for the finite
  value types of every `CausalModel`. `respTypes` is the uniform choice of the note,
  `(∀ w : {w // w ∈ G.parents v ∧ v ∈ U}, α w) → α v`, so no casts are needed: one
  recursion (`evalL`) evaluates latents and observed vertices alike, and an observed value
  is a function from a one-point type (`emptyArg`, `wrapV`). Instead of a pushforward of the
  joint of `M` (as in A4), the evaluation `evalAll` pushes the joint of the representation
  to the joint of `M` (`fullJoint_represent`); its fibre factors over the vertices, and
  `Fintype.prod_sum` turns the sum into a product (`map_evalAll_eq`, `sum_respLaw`).
  **Deviation from the note:** `wrapR G U` takes no hypothesis `S ⊆ Uᶜ` (it is defined for
  every set), so the statement of `exo_represent` writes `wrapR G U` where the note wrote
  `wrapR G U hS`. The sanity checks on `chainLat` move to unit 10, which uses the
  representation.
* `v4.342`, unit 10: `Nested/General`, about 230 lines, and the sanity theorems on the
  latent chain in `Examples/Nested3b` (`chainLat_not_root`, `chainLat_exoParents_y`,
  `chainLat_nestedMarkov`). One relabelling chain (`sumOut_relab` to
  `nestedMarkov_of_relab`) carries the phase-3 results from the representation to `M`.
  The value types are in `Type` (as A4 and A8) for `nestedMarkov_general` and
  `fixSeqK_eq_do_general`; `idCheck_eq_idCheckF_general` keeps `V : Type*`. Neither law
  statement needs `[∀ v, Nonempty (α v)]` (`nonempty_of_model`). The sanity check
  "`exo_represent` composed with `exo_embed`" is not in Lean: the two lemmas are proved
  for every model, so the composition adds no check of its own.
* `v4.343`, unit 12: axioms recorded (`verification/AxiomCheck.lean` gets a phase-3b
  section of 39 lines, all standard; output regenerated, 203 lines), the docs (HANDOFF,
  README, `results.md`, roadmap), and the freeze proposal below. Unit 11 stays deferred.
  The phase stops here, before the freeze.

**At the freeze** (the owner's answers, 4 December 2026): phase 3b is frozen as proposed,
including `NestedFactorizes`, `NestedFactorizesK`, `fixSet` and the general theorems, now
that invariance is proved for every nested Markov law; the agent writes
`verification/StatementsPhase3b.lean` and the `phase3b v4.344` line, and the owner runs
the baseline; the lifted proof names are accepted, as in earlier phases.

* `v4.344`: the freeze, as the owner decided: `verification/StatementsPhase3b.lean` (the
  proposal below, unchanged but for its date range; 370 lines of output, 26
  `#print axioms` lines, all standard) and the line `phase3b v4.344` in
  `verification/phases.txt`. The reference `statements_phase3b.txt` is written by the
  owner with `scripts/check_phases.sh --baseline phase3b`.

## Freeze proposal (v4.343)

The proposed `verification/StatementsPhase3b.lean` is below. It was run with
`lake env lean` at v4.343: 370 lines of output, no errors, and all 26 `#print axioms`
lines standard. Compared with the freeze plan above:

* **Renamed or replaced**, as the units found:
  * `IsKern` is `ADMG.PosKern` (positive and summing to one, unit 3).
  * `mbIn` was not needed: the Markov blanket in the graph induced on `S` is
    `A.mb (W ∪ Sᶜ) t`, frozen in phase 3 (unit 4).
  * `fixK_eq_nd` became three lemmas (`chainK_friendly`, `divisor_eq_distK`,
    `chainK_fixK`, unit 6). They are internal steps of `fixK_comm`, so the proposal
    freezes `fixK_comm` and leaves them out.
* **Added definitions**, on which the printed ones depend and which no earlier phase
  prints:
  * `ADMG.preL` (by its defining equation), used by `chainK`;
  * `ADMG.MAdj`, used by `famClosure`;
  * `Graphoid.marg` and `Graphoid.CondIndep`, used by `kIndep_empty_iff`;
  * `ADMG.exo`, which phase 1 did not print;
  * `ADMG.RIn`, `ADMG.wrapV`, `ADMG.PaClosed`, `ADMG.evalL` (by its defining equation)
    and `ADMG.toPa`, used by `respTypes`, `wrapR`, `respLaw` and `represent`;
  * the example graphs `Examples.Nested3b.cross`, `Examples.Nested.twoFix`, `Verma.vG`,
    `Examples.ADMGExamples.chainLatG` and `chainLatU`.
* **Added statements:** the sanity theorems `verma_a_c_b` (item 4) and
  `chainLat_not_root`, `chainLat_exoParents_y`, `chainLat_nestedMarkov` (item 3, unit 10).
* `wrapR G U` takes no hypothesis `S ⊆ Uᶜ` (unit 9), so `exo_represent` is stated with
  `wrapR G U` where the plan wrote `wrapR G U hS`.
* The bodies of `cross`, `twoFix`, `vG` and `chainLatG` print their lifted proofs by name
  (`Examples.Nested3b.cross._proof_1`, …), as `Nested.Verma.va` does in phase 3; no
  statement prints one.

**Decisions for the owner.**

1. **Who writes the files.** With the owner's go-ahead, the next step writes this file to
   `verification/StatementsPhase3b.lean` and appends the line
   `phase3b  v4.344  verification/StatementsPhase3b.lean  verification/statements_phase3b.txt`
   to `verification/phases.txt`, in one commit tagged `v4.344` (or the owner does it). The
   owner then runs `scripts/check_phases.sh --baseline phase3b`, and `check_phases.sh`
   again after the tag.
2. **The helpers of fixing in either order** (`chainK_friendly`, `divisor_eq_distK`,
   `chainK_fixK`) and of the separator (`funOf_of_split`, `fixK_childless`,
   `margin_seq`) are left out, as internal steps; their axioms are in `AxiomCheck.lean`.
   The owner may want some frozen.
3. **`famClosure` is classical** (unit 8): it is defined through
   `Relation.ReflTransGen`, not by iteration, so it is not decidable, and the plan's check
   "C3 both ways on the Verma ADMG by `decide`" is not in Lean. Freezing it as it is
   records that choice.
4. **Unit 11** (the PR box of C8 in Lean) stays deferred with the Bell inequality (the
   owner's decision 4). The freeze does not depend on it.

```lean
/-
The frozen statements of phase 3b (v4.332–v4.343): the general invariance theorem for every
positive nested Markov law, the equivalence of the global nested Markov property with the
nested factorization, the representation of latents with parents (A8), and the law
statements of phase 3 for every latent DAG. `scripts/check_phases.sh` runs this file and
compares its output with `verification/statements_phase3b.txt` (see
`verification/phases.txt`). No later step may change any line of that output; only the
owner changes this file and the reference.

The definitions printed are those the statements depend on and that
`verification/PublicStatements.lean` and `StatementsPhase1.lean` to `StatementsPhase3.lean`
do not already freeze (`preL` and `evalL` by their defining equations, since `#print`
shows their recursion as `brecOn` and `WellFounded.fix`). `NestedFactorizes` and `fixSet`,
defined in phase 3 but not frozen there, are frozen now with the theorems that test them.
The `#print axioms` lines freeze the axioms as well.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Definitions -/

-- the nested factorization
#print PearlDoCalculus.ADMG.DependsOn
#print PearlDoCalculus.ADMG.NestedFactorizes
#print PearlDoCalculus.ADMG.NestedFactorizesK
-- fixing by sets
#print PearlDoCalculus.ADMG.fixSet
-- the factor calculus
#print PearlDoCalculus.ADMG.PosKern
#print PearlDoCalculus.ADMG.condK
#check @PearlDoCalculus.ADMG.preL.eq_def
#print PearlDoCalculus.ADMG.chainK
#print PearlDoCalculus.ADMG.distK
#print PearlDoCalculus.ADMG.IsAncestral
#print PearlDoCalculus.ADMG.IsTopo
-- the separator
#print PearlDoCalculus.ADMG.MAdj
#print PearlDoCalculus.ADMG.famClosure
-- conditional independence of a joint law
#print Graphoid.marg
#print Graphoid.CondIndep
-- A8: response functions on the exogenous form
#print PearlDoCalculus.ADMG.exo
#print PearlDoCalculus.ADMG.RIn
#print PearlDoCalculus.ADMG.respTypes
#print PearlDoCalculus.ADMG.wrapV
#print PearlDoCalculus.ADMG.wrapR
#print PearlDoCalculus.ADMG.PaClosed
#check @PearlDoCalculus.ADMG.evalL.eq_def
#print PearlDoCalculus.ADMG.toPa
#print PearlDoCalculus.ADMG.respLaw
#print PearlDoCalculus.ADMG.represent
-- the example graphs
#print Examples.Nested3b.cross
#print Examples.Nested.twoFix
#print Verma.vG
#print Examples.ADMGExamples.chainLatG
#print Examples.ADMGExamples.chainLatU

/-! ## Statements -/

-- item 4: with nothing fixed, a nested independence is an ordinary one
#check @PearlDoCalculus.ADMG.kIndep_empty_iff
#check @PearlDoCalculus.Nested.kIndep_obsK_iff
#check @PearlDoCalculus.Nested.condIndep_of_nestedMarkov
-- item 1: the general invariance theorem
#check @PearlDoCalculus.ADMG.local_msep
#check @PearlDoCalculus.ADMG.prod_distK
#check @PearlDoCalculus.ADMG.distK_order
#check @PearlDoCalculus.ADMG.fixK_comm
#check @PearlDoCalculus.ADMG.fixSeqK_invariant
#check @PearlDoCalculus.ADMG.fixSet_eq
#check @PearlDoCalculus.ADMG.fixSet_factor
-- item 2: nested Markov iff nested factorization
#check @PearlDoCalculus.ADMG.nestedFactorizes_of_nestedMarkov
#check @PearlDoCalculus.ADMG.famClosure_disjoint
#check @PearlDoCalculus.ADMG.nestedMarkov_of_nestedFactorizes
#check @PearlDoCalculus.ADMG.nestedMarkov_iff_nestedFactorizes
#check @PearlDoCalculus.ADMG.nestedFactorizes_iff_K
-- item 3: A8 and the law statements for every latent DAG
#check @PearlDoCalculus.ADMG.exo_represent
#check @PearlDoCalculus.Nested.nestedMarkov_general
#check @PearlDoCalculus.Nested.fixSeqK_eq_do_general
#check @PearlDoCalculus.Nested.idCheck_eq_idCheckF_general
-- sanity
#check @Examples.Nested3b.verma_a_c_b
#check @Examples.Nested3b.cross_facts
#check @Examples.Nested3b.cross_no_common_order
#check @Examples.Nested3b.twoFix_invariant_nested
#check @Examples.Nested3b.chainLat_not_root
#check @Examples.Nested3b.chainLat_exoParents_y
#check @Examples.Nested3b.chainLat_nestedMarkov

/-! ## Axioms -/

#print axioms PearlDoCalculus.ADMG.kIndep_empty_iff
#print axioms PearlDoCalculus.Nested.kIndep_obsK_iff
#print axioms PearlDoCalculus.Nested.condIndep_of_nestedMarkov
#print axioms PearlDoCalculus.ADMG.local_msep
#print axioms PearlDoCalculus.ADMG.prod_distK
#print axioms PearlDoCalculus.ADMG.distK_order
#print axioms PearlDoCalculus.ADMG.fixK_comm
#print axioms PearlDoCalculus.ADMG.fixSeqK_invariant
#print axioms PearlDoCalculus.ADMG.fixSet_eq
#print axioms PearlDoCalculus.ADMG.fixSet_factor
#print axioms PearlDoCalculus.ADMG.nestedFactorizes_of_nestedMarkov
#print axioms PearlDoCalculus.ADMG.famClosure_disjoint
#print axioms PearlDoCalculus.ADMG.nestedMarkov_of_nestedFactorizes
#print axioms PearlDoCalculus.ADMG.nestedMarkov_iff_nestedFactorizes
#print axioms PearlDoCalculus.ADMG.nestedFactorizes_iff_K
#print axioms PearlDoCalculus.ADMG.exo_represent
#print axioms PearlDoCalculus.Nested.nestedMarkov_general
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_do_general
#print axioms PearlDoCalculus.Nested.idCheck_eq_idCheckF_general
#print axioms Examples.Nested3b.verma_a_c_b
#print axioms Examples.Nested3b.cross_facts
#print axioms Examples.Nested3b.cross_no_common_order
#print axioms Examples.Nested3b.twoFix_invariant_nested
#print axioms Examples.Nested3b.chainLat_not_root
#print axioms Examples.Nested3b.chainLat_exoParents_y
#print axioms Examples.Nested3b.chainLat_nestedMarkov
```
