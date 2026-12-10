/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.NoiseTransfer
public import PearlDoCalculus.Rule3
public import PearlDoCalculus.Computable.Reach

/-!
# The exclusion restriction and the graph (unit X1)

`docs/design-exclusion.md`. The exclusion restriction of instrumental variables is stated in
potential outcomes: `Y(z, a) = Y(z', a)` in every unit. This file proves which condition on
the graph it is: **every directed path from `Z` to `Y` passes through `A`** (`PathThrough`).

* **The path condition** says that `Z` is not an ancestor of `Y` in `G_{Ā}`
  (`pathThrough_iff`), which is computable (`pathThrough_iff_ancSet`).
* **Soundness** (`unitExcl_of_pathThrough`): under the path condition, `Y_{z,a} = Y_{z',a}` in
  every unit, so in every model. The vertices that `Z` does not reach in `G_{Ā}` contain the
  parents of their members that are not intervened on; `Z` is not among them, so the
  potential responses there do not depend on `z` (`eval_local_cut`).
* **Completeness** (`exists_model_of_path`): if a directed path from `Z` to `Y` avoids `A`,
  some model violates exclusion. In the **OR model** (`orSCM`) a vertex takes its value `1`
  if some parent has its value `1`, and `0` otherwise. With `A` held at `0`, `Z = 0` makes
  every vertex `0` (`eval_or_zero`) and `Z = 1` makes every vertex that `Z` reaches in
  `G_{Ā}` equal to `1` (`eval_or_one`). Any value sets with two values at each vertex will
  do. Noise (`noisyN`) makes the observed law positive, and by continuity keeps the violation.
* **The equivalence** (`exclusion_tfae`): the path condition; exclusion in every unit; with
  probability one, in every model and in every model with a positive observed law; and
  `P(y | do(z, a)) = P(y | do(a))`, in every model and in every positive one.
* **Rule 3.** The last statement is rule 3 without `W`, and its side condition is the path
  condition (`dsep_rule3_iff`). So the exactness of rule 3, `Completeness.rule3_iff`, gives part of
  the equivalence again.

The hypotheses are only `Z ∉ A` and, for completeness, two values at each vertex. Nothing is
assumed of the latents, and `Y ∈ A` and `Y = Z` are allowed (both sides hold in the first
case, and fail in the second).

**Main results.** `PathThrough`, `UnitExcl`, `unitExcl_of_pathThrough`, `pr_orSCM_ne`,
`exists_model_of_path`, `exclusion_tfae`, `dsep_rule3_iff`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Filter Topology Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {A : Finset V} {Z Y : V}

/-! ## The path condition -/

/-- **The path condition**: every directed path from `Z` to `Y`, given as the list of its
vertices, contains a vertex of `A`. -/
def PathThrough (G : DAG V) (A : Finset V) (Z Y : V) : Prop :=
  ∀ l : List V, (Z :: l).IsChain G.edge → (Z :: l).getLast (List.cons_ne_nil _ _) = Y →
    ∃ v ∈ Z :: l, v ∈ A

/-- A directed path whose vertices after the first avoid `A` is a path in `G_{Ā}`. -/
theorem reaches_of_isChain (l : List V) : ∀ Z : V, (Z :: l).IsChain G.edge →
    (∀ v ∈ l, v ∉ A) → (Z :: l).getLast (List.cons_ne_nil _ _) = Y →
      (cutIn G A).Reaches Z Y := by
  induction l with
  | nil =>
    rintro Z - - h
    obtain rfl : Z = Y := by simpa using h
    exact Reaches.refl _ _
  | cons b l ih =>
    intro Z hc hA hl
    rw [List.isChain_cons_cons] at hc
    refine Reaches.trans _ (Reaches.of_edge _ ?_)
      (ih b hc.2 (fun v hv => hA v (List.mem_cons_of_mem _ hv)) (by simpa using hl))
    exact ⟨hc.1, hA b List.mem_cons_self⟩

/-- A path in `G_{Ā}` is a directed path whose vertices after the first avoid `A`. -/
theorem exists_isChain_of_reaches (h : (cutIn G A).Reaches Z Y) :
    ∃ l : List V, (Z :: l).IsChain G.edge ∧ (∀ v ∈ l, v ∉ A) ∧
      (Z :: l).getLast (List.cons_ne_nil _ _) = Y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp, by simp⟩
  | @head a b hab _ ih =>
    obtain ⟨l, hc, hA, hl⟩ := ih
    refine ⟨b :: l, List.isChain_cons_cons.mpr ⟨hab.1, hc⟩, fun v hv => ?_, by simpa using hl⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hab.2
    · exact hA v hv

/-- **The path condition says that `Z` is not an ancestor of `Y` in `G_{Ā}`.** -/
theorem pathThrough_iff (hZ : Z ∉ A) : PathThrough G A Z Y ↔ ¬ (cutIn G A).Reaches Z Y := by
  constructor
  · intro h hr
    obtain ⟨l, hc, hA, hl⟩ := exists_isChain_of_reaches hr
    obtain ⟨v, hv, hvA⟩ := h l hc hl
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hZ hvA
    · exact hA v hv hvA
  · intro h l hc hl
    by_contra hn
    push Not at hn
    exact h (reaches_of_isChain l Z hc (fun v hv => hn v (List.mem_cons_of_mem _ hv)) hl)

/-- **The path condition, computed**: `Z` is not in the computed set of ancestors of `Y` in
`G_{Ā}`. On a concrete graph `decide` settles it. -/
theorem pathThrough_iff_ancSet (hZ : Z ∉ A) :
    PathThrough G A Z Y ↔ Z ∉ Computable.ancSet (cutIn G A) {Y} := by
  simp [pathThrough_iff hZ, Computable.mem_ancSet]

/-! ## Exclusion in a unit, and soundness -/

variable {α : V → Type}

/-- The intervention `do(Z = z, A = a)`. -/
def doZA (Z : V) (z : α Z) (a : Assignment (α := α) A) : Interv α :=
  Function.update (ofAssign a) Z (some z)

/-- **Exclusion in the unit `r`**: `Y_{z,a}(r) = Y_{z',a}(r)` for all `z`, `z'`, `a`. -/
def UnitExcl (A : Finset V) (Z Y : V) (r : Profile G α) : Prop :=
  ∀ (z z' : α Z) (a : Assignment (α := α) A), eval r (doZA Z z a) Y = eval r (doZA Z z' a) Y

omit [Fintype V] in
theorem doZA_self (z : α Z) (a : Assignment (α := α) A) : doZA Z z a Z = some z :=
  Function.update_self ..

omit [Fintype V] in
theorem doZA_of_ne (z : α Z) (a : Assignment (α := α) A) {v : V} (h : v ≠ Z) :
    doZA Z z a v = ofAssign a v :=
  Function.update_of_ne h ..

/-- **Soundness**: if every directed path from `Z` to `Y` passes through `A`, exclusion holds
in every unit. -/
theorem unitExcl_of_pathThrough (hZ : Z ∉ A) (h : PathThrough G A Z Y) (r : Profile G α) :
    UnitExcl A Z Y r := by
  intro z z' a
  refine eval_local_cut r (fun u => ¬ (cutIn G A).Reaches Z u) (fun u hu hx p hp hr => hu ?_)
    (fun u hu => ?_) Y ((pathThrough_iff hZ).mp h)
  · -- `u` is not intervened on, so it is not in `A`
    have hne : u ≠ Z := by
      rintro rfl
      exact hu (Reaches.refl _ _)
    rw [doZA_of_ne z a hne] at hx
    have huA : u ∉ A := fun hA => by simp [ofAssign, hA] at hx
    exact Reaches.trans _ hr (Reaches.of_edge _ ⟨mem_parents.mp hp, huA⟩)
  · have hne : u ≠ Z := by
      rintro rfl
      exact hu (Reaches.refl _ _)
    rw [doZA_of_ne z a hne, doZA_of_ne z' a hne]

/-- Exclusion in a unit, with `do(a)` in place of one of the two interventions: by
composition, `Y_a = Y_{z,a}` for the value `z` that `Z` takes under `do(a)`. -/
theorem UnitExcl.eval_eq {r : Profile G α} (h : UnitExcl A Z Y r) (z : α Z)
    (a : Assignment (α := α) A) : eval r (doZA Z z a) Y = eval r (ofAssign a) Y :=
  (h z _ a).trans (congrFun (composition_single r (ofAssign a) rfl) Y)

/-! ## The OR model -/

section Or

variable (o i : ∀ v, α v)

/-- A vertex of the OR model: its value `1` if some parent has its value `1`, else `0`. -/
noncomputable def orUnit : Profile G α := fun v pa =>
  if ∃ u, pa u = i u.1 then i v else o v

/-- **The OR model**: every unit is `orUnit`. -/
noncomputable def orSCM (G : DAG V) : SCM G α := ⟨fun v => PMF.pure (orUnit o i v)⟩

variable {o i}

/-- With `Z` and `A` at `0`, every vertex is `0`. -/
theorem eval_or_zero (hne : ∀ v, o v ≠ i v) (v : V) :
    eval (orUnit (G := G) o i) (doZA Z (o Z) (fun u : {u // u ∈ A} => o u.1)) v = o v := by
  obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hv : v = Z
    · subst hv
      exact eval_of_some _ (doZA_self _ _)
    by_cases hA : v ∈ A
    · exact eval_of_some _ ((doZA_of_ne _ _ hv).trans (by simp [ofAssign, hA]))
    · rw [eval_of_none _ ((doZA_of_ne _ _ hv).trans (by simp [ofAssign, hA]))]
      refine if_neg ?_
      rintro ⟨u, hu⟩
      refine hne u.1 ?_
      rw [← hu]
      exact (ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp u.2)) u.1 rfl).symm

/-- With `Z` at `1` and `A` at `0`, every vertex that `Z` reaches outside `A` is `1`. -/
theorem eval_or_one {v : V} (h : (cutIn G A).Reaches Z v) :
    eval (orUnit (G := G) o i) (doZA Z (i Z) (fun u : {u // u ∈ A} => o u.1)) v = i v := by
  induction h with
  | refl => exact eval_of_some _ (doZA_self _ _)
  | @tail b c _ hbc ih =>
    by_cases hc : c = Z
    · subst hc
      exact eval_of_some _ (doZA_self _ _)
    · rw [eval_of_none _ ((doZA_of_ne _ _ hc).trans (by simp [ofAssign, hbc.2]))]
      exact if_pos ⟨⟨b, mem_parents.mpr hbc.1⟩, ih⟩

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- The probability of an event in the OR model is `1` or `0`. -/
theorem pr_orSCM (E : Profile G α → Prop) :
    pr (orSCM o i G) E = if E (orUnit o i) then 1 else 0 := by
  have hw : ∀ r, weight (orSCM o i G) r = if r = orUnit o i then 1 else 0 := fun r => by
    simp only [weight, orSCM, PMF.pure_apply, Finset.prod_ite_zero, Finset.prod_const_one,
      Finset.mem_univ, true_imp_iff, funext_iff]
  rw [pr_eq_sum, Finset.sum_eq_single (orUnit o i)]
  · simp [hw]
  · intro r _ hr
    simp [hw, hr]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Completeness, without noise**: if some directed path from `Z` to `Y` avoids `A`, then
`Y_{z,a} ≠ Y_{z',a}` with probability one in the OR model, for some `z`, `z'`, `a`. -/
theorem pr_orSCM_ne (hZ : Z ∉ A) (hne : ∀ v, o v ≠ i v) (h : ¬ PathThrough G A Z Y) :
    pr (orSCM o i G) (fun r => eval r (doZA Z (i Z) (fun u : {u // u ∈ A} => o u.1)) Y ≠
      eval r (doZA Z (o Z) (fun u : {u // u ∈ A} => o u.1)) Y) = 1 := by
  rw [pr_orSCM, if_pos]
  rw [eval_or_zero hne, eval_or_one (not_not.mp (fun hr => h ((pathThrough_iff hZ).mpr hr)))]
  exact (hne Y).symm

end Or

/-! ## Laws under `do` -/

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- The probability that `Y_x` takes the value `b`, as an interventional law. -/
theorem pr_eval_eq (M : SCM G α) {X : Finset V} (x : Assignment (α := α) X)
    (y : Assignment (α := α) {Y}) :
    pr M (fun r => eval r (ofAssign x) Y = y ⟨Y, Finset.mem_singleton_self Y⟩) =
      (doModel M.toCM X x).marginal {Y} y := by
  rw [← prob_world, prob_eq_pr]
  refine pr_congr M fun r => ?_
  rw [holds_world_iff, funext_iff, Subtype.forall]
  constructor
  · intro h v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact h
  · exact fun h => h Y (Finset.mem_singleton_self Y)

omit [Fintype V] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- `do(z, a)` as an intervention on the set `{Z} ∪ A`. -/
theorem ofAssign_insert (x : Assignment (α := α) (insert Z A)) :
    ofAssign x = doZA Z (x ⟨Z, Finset.mem_insert_self Z A⟩)
      (x.restrict (Finset.subset_insert Z A)) := by
  funext v
  by_cases hv : v = Z
  · subst hv
    rw [doZA_self]
    simp [ofAssign]
  · rw [doZA_of_ne _ _ hv]
    by_cases hA : v ∈ A
    · simp only [ofAssign, dif_pos hA, dif_pos (Finset.mem_insert_of_mem hA)]
      rfl
    · simp [ofAssign, hv, hA]

omit [Fintype V] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- Every pair `(z, a)` is an assignment of `{Z} ∪ A`. -/
theorem exists_insert (hZ : Z ∉ A) (z : α Z) (a : Assignment (α := α) A) :
    ∃ x : Assignment (α := α) (insert Z A),
      ofAssign x = doZA Z z a ∧ x.restrict (Finset.subset_insert Z A) = a := by
  have hs : ∀ v : {v // v ∈ insert Z A}, (doZA Z z a v.1).isSome := by
    rintro ⟨v, hv⟩
    by_cases h : v = Z
    · subst h
      simp [doZA_self]
    · rw [doZA_of_ne _ _ h]
      simp [ofAssign, (Finset.mem_insert.mp hv).resolve_left h]
  refine ⟨fun v => (doZA Z z a v.1).get (hs v), ?_, ?_⟩
  · funext v
    by_cases hv : v ∈ insert Z A
    · simp [ofAssign, hv]
    · rw [Finset.mem_insert, not_or] at hv
      rw [doZA_of_ne _ _ hv.1]
      simp [ofAssign, hv.1, hv.2]
  · funext v
    refine Option.get_of_eq_some _ ?_
    rw [doZA_of_ne _ _ (ne_of_mem_of_not_mem v.2 hZ)]
    simp [ofAssign, v.2]

theorem pr_true (M : SCM G α) : pr M (fun _ => True) = 1 := by
  rw [pr_eq_sum]
  simpa using sum_weight M

/-- **Exclusion in every unit gives the probability-one version**, in any model. -/
theorem pr_eq_one_of_unitExcl (h : ∀ r : Profile G α, UnitExcl A Z Y r) (M : SCM G α)
    (z z' : α Z) (a : Assignment (α := α) A) :
    pr M (fun r => eval r (doZA Z z a) Y = eval r (doZA Z z' a) Y) = 1 :=
  (pr_congr M fun r => ⟨fun _ => trivial, fun _ => h r z z' a⟩).trans (pr_true M)

/-- **Exclusion in every unit gives the distribution-level version**
`P(y | do(z, a)) = P(y | do(a))`, in any model. -/
theorem do_eq_of_unitExcl (h : ∀ r : Profile G α, UnitExcl A Z Y r) (M : G.CausalModel α)
    (x : Assignment (α := α) (insert Z A)) (y : Assignment (α := α) {Y}) :
    (doModel M (insert Z A) x).marginal {Y} y =
      (doModel M A (x.restrict (Finset.subset_insert Z A))).marginal {Y} y := by
  rw [← toCM_ofCM M, ← pr_eval_eq, ← pr_eval_eq]
  exact pr_congr _ fun r => by rw [ofAssign_insert, (h r).eval_eq]

/-! ## Completeness with a positive law, and the equivalence -/

/-- **Completeness**: if some directed path from `Z` to `Y` avoids `A`, there are a model with
a positive observed law and values `z`, `z'`, `a` with `P(Y_{z,a} ≠ Y_{z',a}) > 0`, and with
different effects `P(y | do(z, a)) ≠ P(y | do(z', a))` (written with `x`, `x'` for `(z, a)`
and `(z', a)`). Any value sets with at least two values at each vertex will do. -/
theorem exists_model_of_path (U : Finset V) [∀ v, Nontrivial (α v)] (hZ : Z ∉ A)
    (h : ¬ PathThrough G A Z Y) :
    ∃ M : SCM G α, (∀ t, M.toCM.marginal Uᶜ t ≠ 0) ∧
      (∃ z z' a, 0 < pr M (fun r => eval r (doZA Z z a) Y ≠ eval r (doZA (A := A) Z z' a) Y)) ∧
      ∃ (x x' : Assignment (α := α) (insert Z A)) (y : Assignment (α := α) {Y}),
        x.restrict (Finset.subset_insert Z A) = x'.restrict (Finset.subset_insert Z A) ∧
        (doModel M.toCM (insert Z A) x).marginal {Y} y ≠
          (doModel M.toCM (insert Z A) x').marginal {Y} y := by
  choose o i hne using fun v => exists_pair_ne (α v)
  set a : Assignment (α := α) A := fun u => o u.1 with ha
  have hr : (cutIn G A).Reaches Z Y := not_not.mp fun hr => h ((pathThrough_iff hZ).mpr hr)
  have h0 := eval_or_zero (G := G) (A := A) (Z := Z) hne Y
  have h1 := eval_or_one (G := G) (A := A) (o := o) (i := i) hr
  obtain ⟨x, hx, hxa⟩ := exists_insert hZ (i Z) a
  obtain ⟨x', hx', hxa'⟩ := exists_insert hZ (o Z) a
  set y : Assignment (α := α) {Y} := fun v => i v.1 with hy
  -- the probabilities of the three events, as the noise goes to zero
  have t := tendsto_pr_noisyN (U := U) (orSCM o i G)
    (fun r => eval r (doZA Z (i Z) a) Y ≠ eval r (doZA Z (o Z) a) Y)
  have t1 := tendsto_pr_noisyN (U := U) (orSCM o i G) (fun r => eval r (ofAssign x) Y = i Y)
  have t0 := tendsto_pr_noisyN (U := U) (orSCM o i G) (fun r => eval r (ofAssign x') Y = i Y)
  rw [pr_orSCM, if_pos (by rw [ha, h0, h1]; exact (hne Y).symm)] at t
  rw [pr_orSCM, hx, if_pos h1] at t1
  rw [pr_orSCM, hx', if_neg (by rw [ha, h0]; exact hne Y)] at t0
  obtain ⟨n, hn, hn1, hn0⟩ := ((t.eventually (lt_mem_nhds one_pos)).and
    ((t1.eventually (lt_mem_nhds ENNReal.one_half_lt_one)).and
      (t0.eventually (gt_mem_nhds (ENNReal.half_pos one_ne_zero))))).exists
  refine ⟨noisyN U n (orSCM o i G), marginal_noisy_ne_zero (epsN_ne_zero n) _,
    ⟨_, _, _, hn⟩, x, x', y, hxa.trans hxa'.symm, ?_⟩
  rw [← pr_eval_eq, ← pr_eval_eq, hx, hx']
  exact ne_of_gt (hn0.trans (by rwa [one_div]))

/-- **The exclusion restriction, six equivalent statements.** For `Z ∉ A` and at least two values at each
vertex, these are equivalent: every directed path from `Z` to `Y` passes through `A`;
`Y_{z,a} = Y_{z',a}` in every unit; with probability one in every model; with probability
one in every model with a positive observed law; `P(y | do(z, a)) = P(y | do(a))` in every
model (`x` is `(z, a)`); the same in every model with a positive observed law. -/
theorem exclusion_tfae (U : Finset V) [∀ v, Nontrivial (α v)] (hZ : Z ∉ A) : List.TFAE [
    PathThrough G A Z Y,
    ∀ r : Profile G α, UnitExcl A Z Y r,
    ∀ (M : SCM G α) (z z' : α Z) (a : Assignment (α := α) A),
      pr M (fun r => eval r (doZA Z z a) Y = eval r (doZA Z z' a) Y) = 1,
    ∀ M : SCM G α, (∀ t, M.toCM.marginal Uᶜ t ≠ 0) →
      ∀ (z z' : α Z) (a : Assignment (α := α) A),
        pr M (fun r => eval r (doZA Z z a) Y = eval r (doZA Z z' a) Y) = 1,
    ∀ (M : G.CausalModel α) (x : Assignment (α := α) (insert Z A))
      (y : Assignment (α := α) {Y}), (doModel M (insert Z A) x).marginal {Y} y =
        (doModel M A (x.restrict (Finset.subset_insert Z A))).marginal {Y} y,
    ∀ M : G.CausalModel α, (∀ t, M.marginal Uᶜ t ≠ 0) →
      ∀ (x : Assignment (α := α) (insert Z A)) (y : Assignment (α := α) {Y}),
        (doModel M (insert Z A) x).marginal {Y} y =
          (doModel M A (x.restrict (Finset.subset_insert Z A))).marginal {Y} y] := by
  tfae_have 1 → 2 := fun h r => unitExcl_of_pathThrough hZ h r
  tfae_have 2 → 3 := fun h M => pr_eq_one_of_unitExcl h M
  tfae_have 3 → 4 := fun h M _ => h M
  tfae_have 4 → 1 := by
    intro h
    by_contra hp
    obtain ⟨M, hM, ⟨z, z', a, hlt⟩, -⟩ := exists_model_of_path (α := α) U hZ hp
    -- the event and its complement have total probability one
    have hsum : pr M (fun r => eval r (doZA Z z a) Y = eval r (doZA Z z' a) Y) +
        pr M (fun r => eval r (doZA Z z a) Y ≠ eval r (doZA Z z' a) Y) = 1 := by
      rw [← pr_true M, pr_eq_sum, pr_eq_sum, pr_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : eval r (doZA Z z a) Y = eval r (doZA Z z' a) Y <;> simp [hr]
    rw [h M hM z z' a] at hsum
    exact hlt.ne' ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm))
  tfae_have 2 → 5 := fun h M x y => do_eq_of_unitExcl h M x y
  tfae_have 5 → 6 := fun h M _ => h M
  tfae_have 6 → 1 := by
    intro h
    by_contra hp
    obtain ⟨M, hM, -, x, x', y, hxx, hne⟩ := exists_model_of_path (α := α) U hZ hp
    exact hne (by rw [h M.toCM hM x y, h M.toCM hM x' y, hxx])
  tfae_finish

/-! ## Rule 3 -/

/-- In `G_{Ā Z̄}`, a walk to `Z` that has arrived along an edge is blocked given `A`: it has a
collider, and no vertex with a parent is in `A` or an ancestor of `A`. -/
theorem blocked_of_fwd {c t : V} (p : Walk (cutIn (cutIn G A) {Z}) c t) (ht : t = Z)
    (hc : ∃ b, (cutIn (cutIn G A) {Z}).edge b c) : Walk.blockedAux A .fwd p := by
  induction p with
  | nil v =>
    obtain ⟨b, hb⟩ := hc
    exact absurd (Finset.mem_singleton.mpr ht) hb.2
  | fwd e _ ih => exact Or.inr (ih ht ⟨_, e⟩)
  | bwd e _ ih =>
    refine Or.inl fun w hw hr => ?_
    rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, _, hb⟩
    · obtain ⟨b, hb⟩ := hc
      exact hb.1.2 hw
    · exact hb.1.2 hw

/-- In `G_{Ā Z̄}`, a walk from `c` to `Z` that is open given `A` and does not arrive at `c` along
an edge is a directed path from `Z` to `c`, read backwards. -/
theorem reaches_of_open {c t : V} (p : Walk (cutIn (cutIn G A) {Z}) c t) (ht : t = Z)
    (hp : ¬ Walk.blockedAux A .bwd p) : (cutIn G A).Reaches Z c := by
  induction p with
  | nil v => exact ht ▸ Reaches.refl _ _
  | fwd e q _ => exact absurd (Or.inr (blocked_of_fwd q ht ⟨_, e⟩)) hp
  | bwd e _ ih => exact Reaches.trans _ (ih ht fun h => hp (Or.inr h)) (Reaches.of_edge _ e.1)

/-- **The side condition of rule 3 is the path condition.** Rule 3 with `X := A`, `W := ∅` lets
`do(z)` be dropped from `P(y | do(z, a))` when `Y` and `Z` are d-separated by `A` in
`G_{Ā Z̄}`; the statement has the form of the condition in `Completeness.rule3_iff`. -/
theorem dsep_rule3_iff (hZ : Z ∉ A) :
    (cutIn (cutIn G A) (Rule3.Z2 (cutIn G A) {Z} ∅)).DSeparated (A ∪ ∅) Y Z ↔
      PathThrough G A Z Y := by
  have e : ∀ W ⊆ A, Rule3.Z2 (cutIn G A) {Z} W = {Z} := fun W hW =>
    Finset.filter_true_of_mem fun z hz hanc => by
      obtain ⟨w, hw, hr⟩ := mem_ancestors_iff.mp hanc
      rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, _, hb⟩
      · exact hZ (Finset.mem_singleton.mp hz ▸ hW hw)
      · exact hb.2 (hW hw)
  rw [e ∅ (Finset.empty_subset A), Finset.union_empty, pathThrough_iff hZ]
  constructor
  · intro h
    have hs : SetSound.DSeparatedSet (cutIn (cutIn G A) (Rule3.Z2 (cutIn G A) {Z} A)) A
        {Y} {Z} := by
      rw [e A subset_rfl]
      intro y hy z hz
      rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz]
      exact dsepPath_of_dsep h
    exact Rule3.not_reaches_Y hs (by rw [e A subset_rfl]; exact Finset.mem_singleton_self Z)
      (Finset.mem_singleton_self Y)
  · intro h p
    by_contra hp
    refine h ?_
    cases p with
    | nil => exact Reaches.refl _ _
    | fwd e q => exact absurd (blocked_of_fwd q rfl ⟨_, e⟩) hp
    | bwd e q => exact Reaches.trans _ (reaches_of_open q rfl hp) (Reaches.of_edge _ e.1)

end PearlDoCalculus.Ctf
