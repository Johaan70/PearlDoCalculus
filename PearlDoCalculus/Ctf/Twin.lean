/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.SeedModel
public import PearlDoCalculus.Ctf.Query

/-!
# The twin model (phase 4, unit M9)

"The counterfactual graph is just a causal diagram for a model where some nodes share
functions" (SP08, Thm 26(b) proof), made precise (`docs/design-phase4.md`, item 3). The
model is a causal model in the library's sense, so d-separation and the rules of the
do-calculus apply to it directly.

* **Its graph** (`twinG`) has a node for each *copy* in a set `K`, and a *response node*
  for each vertex. A copy is a vertex under a subscript, as the check's variables are.
  The parents of a copy `W_t` are:
  * the response node of `W`;
  * the response nodes of its latent parents;
  * the copies `P_{t_P}` of its observed parents that `t` does not set, each under the
    subscript minimized for it.

  So the copies of one vertex share its response node, which is SP08's bidirected edge
  between copies. A latent with two children is a response node with two children.
* **Its model** (`twinSCM`) draws each response node from the law of the vertex's response
  functions. A copy applies the response function to its parents' values, the fixed
  labels of its subscript, and the latents' values. A unit of `G` gives a unit of the twin
  (`twinUnit`), and the twin's probabilities are those of `M` (`pr_twin`).

**Every copy is its potential response** (`eval_twin`), also under an intervention on one
copy `c = Y_t`. Under `do(c = a)`, the copy `W_s` takes the value of `W` under `s` with
`Y := a` added, if `c` is its copy of `Y`:
* `Y` is an ancestor of `W` in `G_{S̄}`;
* `s` does not set `Y`;
* `s` minimized for `Y` is `t`.

Otherwise it keeps its value. This is the subscript substitution of the repaired IDC\*
line 4 (G4), for γ and δ alike. Its marginals are the joint laws of the copies
(`marginal_twin`, `marginal_twin_copies`).

**Rule 2 transferred** (`twin_rule2`). Take a copy `c`, and sets `A`, `B` of other copies.
If `A` and `c` are d-separated by `B` in the twin graph without the edges out of `c`, then
`P(A, c, B) · P(B') = P(A', B') · P(c, B)`. Primes mark the copies under `do(c)`, all at
given values. This is the library's `rule2_core` in the twin model, read back in `M`. With
`A` the copies of γ and `B` those of δ, it is IDC\* line 4, repaired.

The design note proposed the twin model on the merged counterfactual graph. Here it is on
the unmerged copies, which is a causal model outright; a merge needs the query's event and
holds only on it. A numerical comparison of the two readings of IDC\* line 4 is in
`docs/design-phase4.md` (Progress, v4.358).

**Main results.** `TwinOK`, `TNode`, `twinG`, `tβ`, `twinSCM`, `twinUnit`, `pr_twin`,
`Desc`, `xOf`, `tInt`, `eval_twin`, `marginal_twin`, `marginal_twin_copies`, `tSet`,
`twin_rule2`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-- `ancCut` shrinks as the cut set grows. -/
theorem ancCut_anti {G : DAG V} {X X' : Finset V} (h : X' ⊆ X) (v : V) :
    ancCut G X v ⊆ ancCut G X' v :=
  ancCut_least (mem_ancCut_self _ _) fun _ hu huX _ hp => ancCut_closed hu (fun h' => huX (h h')) hp

section Graph

variable (G : DAG V) (U : Finset V) (K : Finset (V × SInterv V))

/-- **A set of copies the twin model can be built on**: observed vertices under observed
subscripts that do not set their own vertex, minimized, and closed under observed parents
(as the check's variables are, `vars`). -/
structure TwinOK : Prop where
  obs : ∀ k ∈ K, k.1 ∉ U
  obsSub : ∀ k ∈ K, ObsSub U k.2
  unset : ∀ k ∈ K, k.2 k.1 = none
  min : ∀ k ∈ K, minimize G k.2 k.1 = k.2
  closed : ∀ k ∈ K, ∀ P ∈ G.parents k.1, P ∉ U → k.2 P = none → (P, minimize G k.2 P) ∈ K

/-- **The nodes of the twin graph**: the copies, and a response node for each vertex. -/
abbrev TNode : Type := {k // k ∈ K} ⊕ V

/-- The edges of the twin graph. -/
def tEdge : TNode K → TNode K → Prop
  | .inr v, .inl k => v = k.1.1 ∨ (v ∈ U ∧ v ∈ G.parents k.1.1)
  | .inl k', .inl k => k'.1.1 ∈ G.parents k.1.1 ∧ k'.1.1 ∉ U ∧ k.1.2 k'.1.1 = none ∧
      k'.1.2 = minimize G k.1.2 k'.1.1
  | _, .inr _ => False

instance tEdge.decidable : DecidableRel (tEdge G U K)
  | .inr v, .inl k => inferInstanceAs (Decidable (v = k.1.1 ∨ (v ∈ U ∧ v ∈ G.parents k.1.1)))
  | .inl k', .inl k => inferInstanceAs (Decidable (k'.1.1 ∈ G.parents k.1.1 ∧ k'.1.1 ∉ U ∧
      k.1.2 k'.1.1 = none ∧ k'.1.2 = minimize G k.1.2 k'.1.1))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- The rank of a node: `0` for response nodes. -/
def tRank : TNode K → ℕ
  | .inr _ => 0
  | .inl k => G.rank k.1.1 + 1

/-- **The twin graph.** -/
def twinG : DAG (TNode K) where
  edge := tEdge G U K
  decEdge := tEdge.decidable G U K
  rank := tRank G K
  rank_strict_mono := by
    rintro (a | a) (b | b) h
    · obtain ⟨h1, -⟩ := h
      exact Nat.succ_lt_succ (G.rank_strict_mono _ _ (mem_parents.mp h1))
    · exact h.elim
    · exact Nat.succ_pos _
    · exact h.elim

variable (α : V → Type)

/-- The values of the nodes: a copy of `W` takes values in `α W`, a response node of `v` is
a response function of `v`. -/
def tβ : TNode K → Type
  | .inl k => α k.1.1
  | .inr v => Resp G α v

instance tβ.fintype [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] : ∀ t, Fintype (tβ G K α t)
  | .inl k => inferInstanceAs (Fintype (α k.1.1))
  | .inr v => inferInstanceAs (Fintype (Resp G α v))

instance tβ.decEq [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] : ∀ t, DecidableEq (tβ G K α t)
  | .inl k => inferInstanceAs (DecidableEq (α k.1.1))
  | .inr v => inferInstanceAs (DecidableEq (Resp G α v))

end Graph

variable {G : DAG V} {U : Finset V} {K : Finset (V × SInterv V)} {α : V → Type}

theorem twin_not_mem_parents_inr (t : TNode K) (v : V) : t ∉ (twinG G U K).parents (.inr v) := by
  intro h
  have h' := mem_parents.mp h
  rcases t with t | t <;> exact h'.elim

theorem twin_inr_mem_parents {k : {k // k ∈ K}} : (.inr k.1.1 : TNode K) ∈ (twinG G U K).parents (.inl k) :=
  mem_parents.mpr (Or.inl rfl)

theorem twin_lat_mem_parents {k : {k // k ∈ K}} {P : V} (hP : P ∈ G.parents k.1.1) (hU : P ∈ U) :
    (.inr P : TNode K) ∈ (twinG G U K).parents (.inl k) :=
  mem_parents.mpr (Or.inr ⟨hU, hP⟩)

theorem twin_copy_mem_parents {k : {k // k ∈ K}} {P : V} (hP : P ∈ G.parents k.1.1) (hU : P ∉ U)
    (h : k.1.2 P = none) (hk : (P, minimize G k.1.2 P) ∈ K) :
    (.inl ⟨_, hk⟩ : TNode K) ∈ (twinG G U K).parents (.inl k) :=
  mem_parents.mpr ⟨hP, hU, h, rfl⟩

/-! ## The twin model -/

section Model

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (f : ∀ v, ℕ → α v) [∀ v, Nonempty (α v)]

include hroot in
/-- The argument of a latent's response function: it has no parents. -/
def emptyPa {u : V} (hu : u ∈ U) : PaVal G α u :=
  fun p => absurd (mem_parents.mp p.2) (hroot u hu p.1)

/-- **The arguments of a copy's response function**, read from its twin parents: a
latent's value, a label the subscript fixes, or the value of the parent's copy. -/
noncomputable def copyArg (k : {k // k ∈ K}) (pa : PaVal (twinG G U K) (tβ G K α) (.inl k)) :
    PaVal G α k.1.1 := fun P =>
  if hU : P.1 ∈ U then
    (pa ⟨.inr P.1, twin_lat_mem_parents P.2 hU⟩ : Resp G α P.1) (emptyPa hroot hU)
  else if hP : k.1.2 P.1 = none then
    if hk : (P.1, minimize G k.1.2 P.1) ∈ K then
      (pa ⟨.inl ⟨_, hk⟩, twin_copy_mem_parents P.2 hU hP hk⟩ : α P.1)
    else Classical.arbitrary _
  else f P.1 ((k.1.2 P.1).get (Option.ne_none_iff_isSome.mp hP))

/-- **A copy's response**: its vertex's response function, at the arguments. -/
noncomputable def copyResp (k : {k // k ∈ K}) : Resp (twinG G U K) (tβ G K α) (.inl k) :=
  fun pa => (pa ⟨.inr k.1.1, twin_inr_mem_parents⟩ : Resp G α k.1.1) (copyArg hroot f k pa)

theorem copyArg_lat (k : {k // k ∈ K}) (pa : PaVal (twinG G U K) (tβ G K α) (.inl k))
    (P : {u // u ∈ G.parents k.1.1}) (hU : P.1 ∈ U) :
    copyArg hroot f k pa P =
      (pa ⟨.inr P.1, twin_lat_mem_parents P.2 hU⟩ : Resp G α P.1) (emptyPa hroot hU) :=
  dif_pos hU

theorem copyArg_copy (k : {k // k ∈ K}) (pa : PaVal (twinG G U K) (tβ G K α) (.inl k))
    (P : {u // u ∈ G.parents k.1.1}) (hU : P.1 ∉ U) (hP : k.1.2 P.1 = none)
    (hk : (P.1, minimize G k.1.2 P.1) ∈ K) :
    copyArg hroot f k pa P = (pa ⟨.inl ⟨_, hk⟩, twin_copy_mem_parents P.2 hU hP hk⟩ : α P.1) := by
  unfold copyArg
  rw [dif_neg hU, dif_pos hP]
  exact dif_pos hk

theorem copyArg_fix (k : {k // k ∈ K}) (pa : PaVal (twinG G U K) (tβ G K α) (.inl k))
    (P : {u // u ∈ G.parents k.1.1}) (hU : P.1 ∉ U) {c : ℕ} (hc : k.1.2 P.1 = some c) :
    copyArg hroot f k pa P = f P.1 c := by
  have hP : k.1.2 P.1 ≠ none := by rw [hc]; simp
  unfold copyArg
  rw [dif_neg hU, dif_neg hP]
  exact congrArg (f P.1) (Option.some.inj ((Option.some_get _).trans hc))

/-- **The twin model**: response nodes drawn from `M`, copies deterministic. -/
noncomputable def twinSCM (M : SCM G α) : SCM (twinG G U K) (tβ G K α) where
  resp
    | .inl k => PMF.pure (copyResp hroot f k)
    | .inr v => (M.resp v).map fun g _ => g

/-- **The twin unit of a unit of `G`.** -/
noncomputable def twinUnit (r : Profile G α) : Profile (twinG G U K) (tβ G K α)
  | .inl k => copyResp hroot f k
  | .inr v => fun _ => r v

/-- The empty argument of a response node. -/
def emptyT (v : V) : PaVal (twinG G U K) (tβ G K α) (.inr v) :=
  fun p => absurd p.2 (twin_not_mem_parents_inr _ v)

omit [∀ v, Nonempty (α v)] in
theorem paVal_inr_eq (v : V) (p q : PaVal (twinG G U K) (tβ G K α) (.inr v)) : p = q :=
  funext fun x => absurd x.2 (twin_not_mem_parents_inr _ v)

theorem twinUnit_injective : Function.Injective (twinUnit (K := K) hroot f) := by
  intro r r' h
  funext v
  exact congrFun (congrFun h (.inr v)) (emptyT v)

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem weight_twinUnit (M : SCM G α) (r : Profile G α) :
    weight (twinSCM (K := K) hroot f M) (twinUnit hroot f r) = weight M r := by
  rw [weight, weight, Fintype.prod_sum_type]
  have h1 : ∀ k : {k // k ∈ K}, (twinSCM (K := K) hroot f M).resp (.inl k) (twinUnit hroot f r (.inl k)) = 1 :=
    fun k => PMF.pure_apply_self _
  have h2 : ∀ v, (twinSCM (K := K) hroot f M).resp (.inr v) (twinUnit hroot f r (.inr v)) = M.resp v (r v) := by
    intro v
    show ((M.resp v).map fun g _ => g) (fun _ => r v) = M.resp v (r v)
    rw [PMF.map_apply, tsum_eq_single (r v)]
    · rw [if_pos rfl]
    · intro g hg
      rw [if_neg]
      intro h
      exact hg (congrFun h (emptyT v)).symm
  simp only [h1, h2, Finset.prod_const_one, one_mul]

theorem weight_twin_eq_zero (M : SCM G α) (r' : Profile (twinG G U K) (tβ G K α))
    (h : r' ∉ Set.range (twinUnit hroot f)) : weight (twinSCM hroot f M) r' = 0 := by
  by_cases hk : ∀ k : {k // k ∈ K}, r' (.inl k) = copyResp hroot f k
  · refine absurd ⟨fun v => r' (.inr v) (emptyT v), ?_⟩ h
    funext t
    rcases t with k | v
    · exact (hk k).symm
    · funext p
      exact congrArg (r' (.inr v)) (paVal_inr_eq v _ _)
  · push Not at hk
    obtain ⟨k, hk⟩ := hk
    exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl k)) (by
      show (PMF.pure (copyResp hroot f k)) (r' (.inl k)) = 0
      exact PMF.pure_apply_of_ne _ _ hk)

open Classical in
/-- **The twin's probabilities are those of `M`.** -/
theorem pr_twin (M : SCM G α) (E : Profile (twinG G U K) (tβ G K α) → Prop) :
    pr (twinSCM hroot f M) E = pr M (fun r => E (twinUnit hroot f r)) := by
  rw [pr_eq_sum, pr_eq_sum]
  symm
  refine Fintype.sum_of_injective _ (twinUnit_injective hroot f) _ _ (fun r' hr' => ?_)
    (fun r => ?_)
  · rw [weight_twin_eq_zero hroot f M r' hr']
    simp
  · rw [weight_twinUnit]

end Model

/-! ## Every copy is its potential response -/

section Eval

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (f : ∀ v, ℕ → α v) [∀ v, Nonempty (α v)]

/-- **`c = Y_t` is the copy of `Y` for the copy `k`**: `Y` is an ancestor of `k`'s vertex in
`G` cut at `k`'s subscript, the subscript does not set `Y`, and minimized for `Y` it is
`t`. -/
def Desc (Y : V) (t : SInterv V) (k : V × SInterv V) : Prop :=
  Y ∈ ancCut G k.2.dom k.1 ∧ k.2 Y = none ∧ minimize G k.2 Y = t

instance (Y : V) (t : SInterv V) (k : V × SInterv V) : Decidable (Desc (G := G) Y t k) := by
  unfold Desc; infer_instance

variable (G) in
/-- **The world of a copy under `do(Y_t = a)`**: its subscript, with `Y := a` added when
`Y_t` is its copy of `Y`. -/
noncomputable def xOf (Y : V) (t : SInterv V) (a : Option (α Y)) (k : V × SInterv V) : Interv α :=
  if Desc (G := G) Y t k then Function.update (instSub f k.2) Y a else instSub f k.2

variable (G) in
/-- The twin intervention `do(Y_t = a)`, or none for `a = none`. -/
def tInt {Y : V} {t : SInterv V} (hc : (Y, t) ∈ K) (a : Option (α Y)) :
    Interv (tβ G K α) :=
  Function.update (fun _ => none) (.inl ⟨(Y, t), hc⟩) a

theorem eval_twin_inr {x : Interv (tβ G K α)} (r : Profile G α) {v : V} (hx : x (.inr v) = none) :
    eval (twinUnit (K := K) hroot f r) x (.inr v) = r v := by
  rw [eval_of_none _ hx]
  rfl

include hroot in
/-- **Every copy is its potential response**, under `do(Y_t = a)`: the twin node of `W_s`
takes the value of `W` in the world `xOf`. -/
theorem eval_twin (hK : TwinOK G U K) (r : Profile G α) {Y : V} {t : SInterv V}
    (hc : (Y, t) ∈ K) (a : Option (α Y)) (k : {k // k ∈ K}) :
    eval (twinUnit hroot f r) (tInt G hc a) (.inl k) = eval r (xOf G f Y t a k.1) k.1.1 := by
  obtain ⟨n, hn⟩ : ∃ n, G.rank k.1.1 = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    obtain ⟨⟨W, s⟩, hk⟩ := k
    simp only at hn ⊢
    have hYU : Y ∉ U := hK.obs _ hc
    have hsW : s W = none := hK.unset _ hk
    have hDc : Desc (G := G) Y t (Y, t) :=
      ⟨mem_ancCut_self _ _, hK.unset _ hc, hK.min _ hc⟩
    -- a copy with `Desc` and vertex `Y` is `c`
    have hcopy : W = Y → Desc (G := G) Y t (W, s) → s = t := by
      rintro rfl ⟨-, -, h3⟩
      rw [← h3, hK.min _ hk]
    by_cases hA : ∃ b, a = some b ∧ (⟨(W, s), hk⟩ : {k // k ∈ K}) = ⟨(Y, t), hc⟩
    · obtain ⟨b, rfl, hkc⟩ := hA
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Subtype.mk.inj hkc)
      rw [eval_of_some _ (show tInt G hc (some b) (.inl ⟨(W, s), hk⟩) = some b from
        Function.update_self _ _ _)]
      rw [eval_of_some r (show xOf G f W s (some b) (W, s) W = some b by
        unfold xOf
        rw [if_pos hDc]
        exact Function.update_self _ _ _)]
    · have hT : tInt G hc a (.inl ⟨(W, s), hk⟩) = none := by
        by_cases hkc : (Sum.inl ⟨(W, s), hk⟩ : TNode K) = .inl ⟨(Y, t), hc⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Subtype.mk.inj (Sum.inl.inj hkc))
          cases a with
          | none => exact Function.update_self _ _ _
          | some b => exact absurd ⟨b, rfl, rfl⟩ hA
        · exact Function.update_of_ne hkc _ _
      have hX : xOf G f Y t a (W, s) W = none := by
        unfold xOf
        split_ifs with hD
        · by_cases hWY : W = Y
          · subst hWY
            obtain rfl := hcopy rfl hD
            rw [Function.update_self]
            cases a with
            | none => rfl
            | some b => exact absurd ⟨b, rfl, rfl⟩ hA
          · rw [Function.update_of_ne hWY]
            simp [instSub, hsW]
        · simp [instSub, hsW]
      have hTW : tInt G hc a (.inr W : TNode K) = none :=
        Function.update_of_ne (by simp) _ _
      rw [eval_of_none _ hT, eval_of_none r hX]
      show (eval (twinUnit hroot f r) (tInt G hc a) (.inr W) : Resp G α W)
        (copyArg hroot f ⟨(W, s), hk⟩ (fun p => eval (twinUnit hroot f r) (tInt G hc a) p.1)) = _
      rw [eval_twin_inr hroot f r hTW]
      refine congrArg (r W) (funext fun P => ?_)
      have hPW : P.1 ∈ ancCut G s.dom W :=
        ancCut_closed (mem_ancCut_self _ _) (fun h => Interv.mem_dom.mp h hsW) P.2
      by_cases hU : P.1 ∈ U
      · rw [copyArg_lat hroot f _ _ P hU]
        have hsP : s P.1 = none := hK.obsSub _ hk P.1 hU
        have hx : xOf G f Y t a (W, s) P.1 = none := by
          unfold xOf
          split_ifs
          · rw [Function.update_of_ne (fun h => hYU (by rw [← h]; exact hU))]
            simp [instSub, hsP]
          · simp [instSub, hsP]
        rw [eval_twin_inr hroot f r (Function.update_of_ne (by simp) _ _), eval_of_none r hx]
        exact congrArg (r P.1) (funext fun q => absurd (mem_parents.mp q.2) (hroot _ hU q.1))
      by_cases hP : s P.1 = none
      · -- an observed parent the subscript does not set
        have hkP := hK.closed _ hk _ P.2 hU hP
        rw [copyArg_copy hroot f ⟨(W, s), hk⟩ _ P hU hP hkP]
        rw [ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp P.2)) ⟨_, hkP⟩ rfl]
        simp only
        set m := minimize G s P.1 with hm
        refine (eval_local_cut r (fun u => u ∈ ancCut G s.dom P.1) (fun u hu hxu p hp => ?_)
          (fun u hu => ?_) P.1 (mem_ancCut_self _ _)).symm
        · refine ancCut_closed hu (fun hd => ?_) hp
          have hsu : s u = none := by
            unfold xOf at hxu
            split_ifs at hxu with hD
            · by_cases huY : u = Y
              · subst huY
                exact hD.2.1
              · rw [Function.update_of_ne huY] at hxu
                simpa [instSub] using hxu
            · simpa [instSub] using hxu
          exact Interv.mem_dom.mp hd hsu
        · have hmu : m u = s u := minimize_of_mem hu
          by_cases huY : u = Y
          · subst huY
            have hD : Desc (G := G) u t (W, s) ↔ Desc (G := G) u t (P.1, m) := by
              unfold Desc
              simp only
              rw [hmu, minimize_minimize hu]
              refine and_congr ⟨fun _ => ancCut_anti ?_ _ hu, fun _ => ancCut_subset_of_mem hPW hu⟩
                Iff.rfl
              rw [hm, dom_minimize]
              exact Finset.inter_subset_left
            unfold xOf
            by_cases h1 : Desc (G := G) u t (W, s)
            · rw [if_pos h1, if_pos (hD.mp h1), Function.update_self, Function.update_self]
            · rw [if_neg h1, if_neg (fun h => h1 (hD.mpr h))]
              simp [instSub, hmu]
          · unfold xOf
            split_ifs <;> simp [Function.update_of_ne huY, instSub, hmu]
      · -- a parent the subscript sets
        obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.mp hP
        rw [copyArg_fix hroot f ⟨(W, s), hk⟩ _ P hU hc']
        have hx : xOf G f Y t a (W, s) P.1 = some (f P.1 c') := by
          unfold xOf
          split_ifs with hD
          · rw [Function.update_of_ne (fun h => by subst h; exact hP hD.2.1)]
            simp [instSub, hc']
          · simp [instSub, hc']
        rw [eval_of_some r hx]

end Eval

/-! ## The twin's marginals -/

section Marginal

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (f : ∀ v, ℕ → α v) [∀ v, Nonempty (α v)]
  [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- **The twin's interventional marginals are laws of `M`**: the probability that the twin
nodes of `S` take the values `a` under the twin intervention. -/
theorem marginal_twin (M : SCM G α) {Z : Finset (TNode K)} (z : Assignment (α := tβ G K α) Z)
    (S : Finset (TNode K)) (a : Assignment (α := tβ G K α) S) :
    (doModel (twinSCM hroot f M).toCM Z z).marginal S a =
      pr M (fun r => ∀ n (hn : n ∈ S), eval (twinUnit hroot f r) (ofAssign z) n = a ⟨n, hn⟩) := by
  rw [← prob_world, prob_eq_pr, pr_twin]
  refine pr_congr M fun r => ?_
  rw [holds_world_iff]
  constructor
  · intro h n hn
    exact congrFun h ⟨n, hn⟩
  · intro h
    funext n
    exact h n.1 n.2

omit [∀ v, Nonempty (α v)] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- The twin intervention on one copy, as `ofAssign`. -/
theorem ofAssign_single {Y : V} {t : SInterv V} (hc : (Y, t) ∈ K)
    (z : Assignment (α := tβ G K α) {(.inl ⟨(Y, t), hc⟩ : TNode K)}) :
    ofAssign z = tInt G hc (some (z ⟨_, Finset.mem_singleton_self _⟩)) := by
  funext n
  unfold ofAssign tInt
  by_cases hn : n = (.inl ⟨(Y, t), hc⟩ : TNode K)
  · subst hn
    rw [dif_pos (Finset.mem_singleton_self _)]
    exact (@Function.update_self (TNode K) (fun n => Option (tβ G K α n)) _ _ _ _).symm
  · rw [dif_neg (by simpa using hn)]
    exact (Function.update_of_ne hn (f := fun _ => (none : Option _)) _).symm

omit [∀ v, Nonempty (α v)] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- No twin intervention, as `ofAssign`. -/
theorem ofAssign_empty {Y : V} {t : SInterv V} (hc : (Y, t) ∈ K)
    (z : Assignment (α := tβ G K α) (∅ : Finset (TNode K))) :
    ofAssign z = tInt G hc none := by
  funext n
  unfold ofAssign tInt
  rw [dif_neg (Finset.notMem_empty _)]
  by_cases hn : n = (.inl ⟨(Y, t), hc⟩ : TNode K)
  · subst hn
    exact (@Function.update_self (TNode K) (fun n => Option (tβ G K α n)) _ _ _ _).symm
  · exact (Function.update_of_ne hn (f := fun _ => (none : Option _)) _).symm

end Marginal

/-! ## Rule 2 in the twin model -/

section Rule2

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (f : ∀ v, ℕ → α v) [∀ v, Nonempty (α v)]
  [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

omit [∀ v, Nonempty (α v)] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem xOf_none {Y : V} {t : SInterv V} {k : V × SInterv V} :
    xOf G f Y t none k = instSub f k.2 := by
  unfold xOf
  split_ifs with hD
  · funext u
    by_cases hu : u = Y
    · subst hu
      simp [Function.update, instSub, hD.2.1]
    · rw [Function.update_of_ne hu]
  · rfl

/-- Values for every twin node, from values of the copies. -/
noncomputable def asgOf (g : ∀ k : {k // k ∈ K}, α k.1.1) : ∀ n : TNode K, tβ G K α n
  | .inl k => g k
  | .inr v => show Resp G α v from Classical.arbitrary _

/-- The twin nodes of a set of copies. -/
def tSet (A : Finset {k // k ∈ K}) : Finset (TNode K) := A.map ⟨Sum.inl, Sum.inl_injective⟩

omit [DecidableEq V] [Fintype V] in
theorem mem_tSet {A : Finset {k // k ∈ K}} {n : TNode K} :
    n ∈ tSet A ↔ ∃ k ∈ A, n = .inl k := by
  simp [tSet, eq_comm]

include hroot in
theorem marginal_twin_copies (hK : TwinOK G U K) (M : SCM G α) {Y : V} {t : SInterv V}
    (hc : (Y, t) ∈ K) {Z : Finset (TNode K)} (z : Assignment (α := tβ G K α) Z)
    (a : Option (α Y)) (hz : ofAssign z = tInt G hc a) (S : Finset (TNode K))
    (hS : ∀ v, (.inr v : TNode K) ∉ S) (g : ∀ k : {k // k ∈ K}, α k.1.1) :
    (doModel (twinSCM hroot f M).toCM Z z).marginal S (fun n => asgOf g n.1) =
      pr M (fun r => ∀ k : {k // k ∈ K}, (.inl k : TNode K) ∈ S →
        eval r (xOf G f Y t a k.1) k.1.1 = g k) := by
  rw [marginal_twin, hz]
  refine pr_congr M fun r => ⟨fun h k hk => ?_, fun h n hn => ?_⟩
  · rw [← eval_twin hroot f hK r hc a k]
    exact h _ hk
  · rcases n with k | v
    · rw [eval_twin hroot f hK r hc a k]
      exact h k hn
    · exact absurd hn (hS v)

include hroot in
/-- **Rule 2 in the twin model.** Let `c = Y_t` be a copy, `A` and `B` sets of other copies,
disjoint. If `A` and `c` are d-separated by `B` in the twin graph without the edges out of
`c`, then observing `c = g c` and intervening `do(c = g c)` are interchangeable:

`P(A, c, B) · P(B') = P(A', B') · P(c, B)`,

where a primed set is under the intervention (`xOf`), all at the values `g`. -/
theorem twin_rule2 (hK : TwinOK G U K) (M : SCM G α) {Y : V} {t : SInterv V}
    (hc : (Y, t) ∈ K) (A B : Finset {k // k ∈ K}) (hAB : Disjoint A B)
    (hcA : ⟨(Y, t), hc⟩ ∉ A) (hcB : ⟨(Y, t), hc⟩ ∉ B)
    (hd : SetSound.DSeparatedSet (cutOut (twinG G U K) {.inl ⟨(Y, t), hc⟩}) (tSet B) (tSet A)
      {.inl ⟨(Y, t), hc⟩})
    (g : ∀ k : {k // k ∈ K}, α k.1.1) :
    pr M (fun r => ∀ k : {k // k ∈ K}, (k ∈ A ∨ k = ⟨(Y, t), hc⟩ ∨ k ∈ B) →
        eval r (instSub f k.1.2) k.1.1 = g k) *
      pr M (fun r => ∀ k ∈ B, eval r (xOf G f Y t (some (g ⟨(Y, t), hc⟩)) k.1) k.1.1 = g k) =
    pr M (fun r => ∀ k : {k // k ∈ K}, (k ∈ A ∨ k ∈ B) →
        eval r (xOf G f Y t (some (g ⟨(Y, t), hc⟩)) k.1) k.1.1 = g k) *
      pr M (fun r => ∀ k : {k // k ∈ K}, (k = ⟨(Y, t), hc⟩ ∨ k ∈ B) →
        eval r (instSub f k.1.2) k.1.1 = g k) := by
  set c : {k // k ∈ K} := ⟨(Y, t), hc⟩ with hcdef
  set Zt : Finset (TNode K) := {.inl c}
  have hYZ : Disjoint (tSet A) Zt := by
    rw [Finset.disjoint_singleton_right, mem_tSet]
    rintro ⟨k, hk, he⟩
    exact hcA (Sum.inl.inj he ▸ hk)
  have hWZ : Disjoint (tSet B) Zt := by
    rw [Finset.disjoint_singleton_right, mem_tSet]
    rintro ⟨k, hk, he⟩
    exact hcB (Sum.inl.inj he ▸ hk)
  have hYW : Disjoint (tSet A) (tSet B) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    obtain ⟨k, hk, rfl⟩ := mem_tSet.mp h1
    obtain ⟨k', hk', he⟩ := mem_tSet.mp h2
    obtain rfl := Sum.inl.inj he
    exact Finset.disjoint_left.mp hAB hk hk'
  let T : Finset (TNode K) := tSet A ∪ Zt ∪ tSet B
  let tt : Assignment (α := tβ G K α) T := fun n => asgOf g n.1
  let z₀ : Assignment (α := tβ G K α) Zt := fun n => asgOf g n.1
  have key := rule2_core (twinSCM hroot f M).toCM (tSet A) Zt (tSet B) z₀ hYZ hWZ hYW hd tt rfl
  have hz₀ : ofAssign z₀ = tInt G hc (some (g c)) := by
    rw [ofAssign_single hc z₀]
    rfl
  let x₀ : Assignment (α := tβ G K α) (∅ : Finset (TNode K)) :=
    fun n => absurd n.2 (Finset.notMem_empty _)
  have hx₀ : ofAssign x₀ = tInt G hc none := ofAssign_empty hc x₀
  have hinr : ∀ (S : Finset (TNode K)), S ⊆ T → ∀ v, (.inr v : TNode K) ∉ S := by
    intro S hS v hv
    have := hS hv
    simp only [T, Zt, Finset.mem_union, mem_tSet, Finset.mem_singleton] at this
    rcases this with (⟨k, -, h⟩ | h) | ⟨k, -, h⟩ <;> cases h
  have e1 := marginal_twin_copies hroot f hK M hc x₀ none hx₀ T (hinr T le_rfl) g
  have e2 := marginal_twin_copies hroot f hK M hc z₀ (some (g c)) hz₀ (tSet B)
    (hinr _ Finset.subset_union_right) g
  have e3 := marginal_twin_copies hroot f hK M hc z₀ (some (g c)) hz₀ (tSet A ∪ tSet B)
    (hinr _ (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      Finset.subset_union_right)) g
  have e4 := marginal_twin_copies hroot f hK M hc x₀ none hx₀ (Zt ∪ tSet B)
    (hinr _ (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right)) g
  rw [← marginal_eq_doModel_empty (twinSCM hroot f M) _ x₀] at e1 e4
  simp only [xOf_none f] at e1 e4
  have m1 : ∀ k : {k // k ∈ K}, (.inl k : TNode K) ∈ T ↔ k ∈ A ∨ k = c ∨ k ∈ B := by
    intro k
    simp only [T, Zt, Finset.mem_union, mem_tSet, Finset.mem_singleton, Sum.inl.injEq]
    simp only [exists_eq_right']
    tauto
  have m2 : ∀ k : {k // k ∈ K}, (.inl k : TNode K) ∈ tSet B ↔ k ∈ B := by
    intro k; simp [mem_tSet]
  have m3 : ∀ k : {k // k ∈ K}, (.inl k : TNode K) ∈ tSet A ∪ tSet B ↔ k ∈ A ∨ k ∈ B := by
    intro k; simp [mem_tSet]
  have m4 : ∀ k : {k // k ∈ K}, (.inl k : TNode K) ∈ Zt ∪ tSet B ↔ k = c ∨ k ∈ B := by
    intro k; simp [Zt, mem_tSet]
  simp only [m1, m2, m3, m4] at e1 e2 e3 e4
  rw [← e1, ← e3, ← e4]
  rw [show (fun r => ∀ k ∈ B, eval r (xOf G f Y t (some (g c)) k.1) k.1.1 = g k) =
      (fun r => ∀ k : {k // k ∈ K}, k ∈ B → eval r (xOf G f Y t (some (g c)) k.1) k.1.1 = g k)
      from rfl, ← e2]
  exact key

end Rule2

end PearlDoCalculus.Ctf
