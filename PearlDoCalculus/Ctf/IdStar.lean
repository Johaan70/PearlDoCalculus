/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Graph
public import PearlDoCalculus.Ctf.Exo

/-!
# ID\*, repaired, and its equivalence with the check (phase 4, unit M10)

SP08's ID\* (Fig. 12), on the counterfactual graph of `Ctf/Graph`, with the three repairs of
`docs/design-phase4.md` (item 4):

* **G1**, minimized subscripts. The copies of make-cg carry minimized subscripts
  (`Ctf/Graph`), as T22 says line 7 needs.
* **G2**, the parents reading of line 6. Each node of a component `S_i` is subscripted by
  the values of its own parents in the graph (`pval`), not by `v(G′) ∖ s^i`.
* **G3**, when line 6 applies. Line 6 splits the graph into its c-components and sums over
  the nodes without a known value. Each recursive call then has one component and a value
  for every node, so it goes to lines 7–9.

A value in the graph is a label (fixed by a subscript or known from an event) or a node,
summed over (`CgVal`). Two values are *equal in the graph* when they are the same label,
the same node, or a node and the label it is known to have (`cgEq`). Line 8 is read as SP08
Thm 32 states the criterion, and as `verification/phase4_checks.py` implements it: a
conflict between a subscript value `x ∈ sub(S)` and a value `x′ ∈ sub(S) ∪ ev(S)` of the
same vertex (`line8`). The printed line 8 compares `sub(S)` with `ev(S)` only; read that
way it would pass the w-graph `P(y_x, y'_{x'})`, whose conflict is `x, x′ ∈ sub(S)`.

**The equivalence** (`line8_eq_def6`, `idStar_eq`) holds value by value. A graph value of a
parent is equal to another exactly when the check's unification says so: the same node is
key equality (`cgClass_eq_iff`), and a known label is a constant (`cgKnown_eq_some_iff`).
So line 8 is CLB21's Definition 6, and ID\* succeeds exactly when the check passes. Its
soundness, its completeness and its value follow from the check's (`idStar_iff`,
`idStar_iff_exo`, `prob_of_idStar_zero`, `prob_of_idStar_prod`). SP08 Thm 32's graphical
criterion is the failure of line 8 (`CgWitness`, `not_identifiable_iff_cgWitness`).

The literal readings are here too: line 8 on the unminimized events (`lit8Fail`) and the
literal line-6 subscript (`lit6IllFormed`). Their witnesses, G1 and G2, are in
`Examples/CtfIdStar`.

**Main results.** `CgVal`, `pval`, `cgEq`, `line8`, `IdStarOut`, `idStar`,
`cgKnown_eq_some_iff`, `line8_eq_def6`, `idStar_eq`, `idStar_iff`, `idStar_iff_exo`,
`prob_of_idStar_zero`, `prob_of_idStar_prod`, `CgWitness`,
`not_identifiable_iff_cgWitness`, `lit8Fail`, `lit6IllFormed`.
-/

@[expose] public section

open PearlDoCalculus DAG

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-- **A value in the counterfactual graph**: a label, or the value of a node (a copy, as a
representative of its class). -/
inductive CgVal (V : Type) where
  /-- A label: fixed by a subscript, or known from an event. -/
  | lab (c : ℕ)
  /-- The value of a node. -/
  | node (k : V × SInterv V)

section Defs

variable (G : DAG V) (U : Finset V) (q : SQuery V)

/-- **The value of the parent `P` in the world `t`**: the label `t` fixes, or the node of
the copy `P_{t_P}` (the parents reading, G2). -/
def pval (t : SInterv V) (P : V) : CgVal V :=
  match t P with
  | some c => .lab c
  | none => .node (P, minimize G t P)

/-- **Equal in the graph**: the same label, the same node, or a node with the label it is
known to have. -/
def cgEq : CgVal V → CgVal V → Bool
  | .lab c, .lab c' => decide (c = c')
  | .lab c, .node k => decide (cgKnown G U q k = some c)
  | .node k, .lab c => decide (cgKnown G U q k = some c)
  | .node k, .node k' => decide (cgClass G U q k = cgClass G U q k') ||
      ((cgKnown G U q k).isSome && decide (cgKnown G U q k = cgKnown G U q k'))

/-- **Line 8** for every c-component `S`: no subscript value of a vertex conflicts with
another subscript value of it, or with the value of one of its nodes in `S`. -/
def line8 : Bool :=
  decide (∀ k ∈ vars G U q, ∀ k' ∈ vars G U q, k'.1 ∈ comp G U q k.1 →
    (∀ P ∈ G.parents k.1, P ∈ G.parents k'.1 → P ∉ U →
      cgEq G U q (pval G k.2 P) (pval G k'.2 P) = true) ∧
    (k'.1 ∈ G.parents k.1 → cgEq G U q (pval G k.2 k'.1) (.node k') = true))

end Defs

/-- **What ID\* returns**: `0` (lines 2 and 5), or line 6's product over the c-components of
`P_{pa(S)}(S)`, summed over the nodes of the graph without a known value. -/
inductive IdStarOut (V : Type) where
  /-- The query has probability `0`. -/
  | zero
  /-- The graph and its c-components. -/
  | prod (H : Cg V) (S : Finset (Finset V))

/-- **ID\*, repaired**: `none` is FAIL. -/
def idStar (G : DAG V) (U : Finset V) (q : SQuery V) : Option (IdStarOut V) :=
  match makeCg G U q with
  | none => some .zero
  | some H => if line8 G U q = true then some (.prod H (comps G U q)) else none

variable {G : DAG V} {U : Finset V} {q : SQuery V}

/-! ## Graph values and the check's unification -/

/-- **A known value is a constant of the check**, when the query is not `0`. -/
theorem cgKnown_eq_some_iff (hz : zeroQ G U q = false) {k : V × SInterv V} {c : ℕ} :
    cgKnown G U q k = some c ↔ cstW G q (kTop G U q) k.1 k.2 c = true := by
  constructor
  · exact mem_cgKnown
  · intro h
    unfold cgKnown
    cases hf : ((qvars G q).map (·.2.2)).find? (fun c => cstW G q (kTop G U q) k.1 k.2 c) with
    | none =>
      obtain ⟨x, hx, -, hc, -⟩ := cstW_iff.mp h
      have := List.find?_eq_none.mp hf c (List.mem_map.mpr ⟨x, hx, hc⟩)
      rw [h] at this
      exact absurd this (by simp)
    | some c' =>
      have h' : cstW G q (kTop G U q) k.1 k.2 c' = true := List.find?_some hf
      rw [cstW_unique hz kTop_symm (kTop_trans hz) kTop_le h' h]

theorem cgEq_lab_node (hz : zeroQ G U q = false) (c : ℕ) (k : V × SInterv V) :
    cgEq G U q (.lab c) (.node k) = cstW G q (kTop G U q) k.1 k.2 c := by
  rw [Bool.eq_iff_iff, cgEq, decide_eq_true_iff, cgKnown_eq_some_iff hz]

theorem cgEq_node_lab (hz : zeroQ G U q = false) (c : ℕ) (k : V × SInterv V) :
    cgEq G U q (.node k) (.lab c) = cstW G q (kTop G U q) k.1 k.2 c := by
  rw [Bool.eq_iff_iff, cgEq, decide_eq_true_iff, cgKnown_eq_some_iff hz]

/-- **Two nodes are equal in the graph exactly when the check unifies them.** -/
theorem cgEq_node_node (hz : zeroQ G U q = false) {P : V} {s s' : SInterv V}
    (hk : (P, s) ∈ vars G U q) (hk' : (P, s') ∈ vars G U q) :
    cgEq G U q (.node (P, s)) (.node (P, s')) = veqW G q (kTop G U q) P s s' := by
  rw [Bool.eq_iff_iff, veqW_iff, cgEq, Bool.or_eq_true, decide_eq_true_iff,
    cgClass_eq_iff hz hk hk', Bool.and_eq_true, decide_eq_true_iff]
  refine or_congr_right ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨x, hx, h1, h2⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h1
    have e1 := (cgKnown_eq_some_iff hz).mp hc
    have e2 := (cgKnown_eq_some_iff hz).mp (h2 ▸ hc)
    obtain ⟨x, hx, -, rfl, -⟩ := cstW_iff.mp e1
    exact ⟨x, hx, e1, e2⟩
  · have e1 := (cgKnown_eq_some_iff (k := (P, s)) hz).mpr h1
    have e2 := (cgKnown_eq_some_iff (k := (P, s')) hz).mpr h2
    rw [e1, e2]
    exact ⟨rfl, rfl⟩

/-- **A slot test of line 8 is the check's slot test.** -/
theorem cgEq_pval_pval (hz : zeroQ G U q = false) {k k' : V × SInterv V}
    (hk : k ∈ vars G U q) (hk' : k' ∈ vars G U q) {P : V} (hP : P ∈ G.parents k.1)
    (hP' : P ∈ G.parents k'.1) (hPU : P ∉ U) :
    cgEq G U q (pval G k.2 P) (pval G k'.2 P) = slotW G q (kTop G U q) P k.2 k'.2 := by
  unfold pval slotW
  cases h1 : k.2 P with
  | some c =>
    cases h2 : k'.2 P with
    | some c' => rfl
    | none => exact cgEq_lab_node hz _ _
  | none =>
    cases h2 : k'.2 P with
    | some c' => exact cgEq_node_lab hz _ _
    | none => exact cgEq_node_node hz (vars_closed hk hP hPU h1) (vars_closed hk' hP' hPU h2)

/-- **A parent's value against a node is the check's test of a parent against a
variable.** -/
theorem cgEq_pval_node (hq : q.Observed U) (hz : zeroQ G U q = false) {k k' : V × SInterv V}
    (hk : k ∈ vars G U q) (hk' : k' ∈ vars G U q) (hP : k'.1 ∈ G.parents k.1) :
    cgEq G U q (pval G k.2 k'.1) (.node k') = slotVarW G q (kTop G U q) k'.1 k.2 k'.2 := by
  obtain ⟨P, s⟩ := k'
  have hPU := (vars_props hq hk').1
  unfold pval slotVarW
  cases h1 : k.2 P with
  | some c => exact cgEq_lab_node hz _ _
  | none => exact cgEq_node_node hz (vars_closed hk hP hPU h1) hk'

/-! ## The equivalence -/

/-- **Line 8 is CLB21's Definition 6**, when the query is not `0`. -/
theorem line8_eq_def6 (hq : q.Observed U) (hz : zeroQ G U q = false) :
    line8 G U q = def6 G U q := by
  unfold line8 def6
  refine decide_eq_decide.mpr (forall₂_congr fun k hk => forall₂_congr fun k' hk' =>
    imp_congr_right fun _ => and_congr (forall₂_congr fun P hP => imp_congr_right fun hP' =>
      imp_congr_right fun hPU => ?_) (imp_congr_right fun hpar => ?_))
  · rw [cgEq_pval_pval hz hk hk' hP hP' hPU]
  · rw [cgEq_pval_node hq hz hk hk' hpar]

theorem idStar_of_zeroQ (hz : zeroQ G U q = true) : idStar G U q = some .zero := by
  unfold idStar
  rw [makeCg_eq_none_iff.mpr hz]

theorem idStar_of_not_zeroQ (hz : zeroQ G U q = false) :
    idStar G U q =
      if line8 G U q = true then some (.prod ⟨cgNodes G U q, cgKnown G U q, cgPar G U⟩
        (comps G U q)) else none := by
  unfold idStar makeCg
  rw [if_neg (by rw [hz]; decide)]

/-- **ID\*, repaired, succeeds exactly when the check passes.** -/
theorem idStar_eq (hq : q.Observed U) : (idStar G U q).isSome = ctfCheck G U q := by
  cases hz : zeroQ G U q with
  | true => rw [idStar_of_zeroQ hz, ctfCheck, hz]; rfl
  | false =>
    rw [idStar_of_not_zeroQ hz, ctfCheck, hz, Bool.false_or, ← line8_eq_def6 hq hz]
    split_ifs with h
    · rw [h]; rfl
    · rw [Bool.not_eq_true] at h
      rw [h]; rfl

/-- **ID\* is sound and complete** (SP08 Thm 26(a) and 31(a), repaired), for latents that
are roots. -/
theorem idStar_iff (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) :
    (idStar G U q).isSome = true ↔
      ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
        CtfIdentifiable G U β q := by
  rw [idStar_eq hq]
  exact ctfCheck_iff hroot hq

/-- **ID\* is sound and complete on every latent DAG**, run on its exogenous form. -/
theorem idStar_iff_exo (hq : q.Observed U) :
    (idStar (ADMG.exo G U) U q).isSome = true ↔
      ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
        CtfIdentifiable G U β q := by
  rw [idStar_eq hq]
  exact ctfCheck_iff_exo hq

section Value

variable {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)]
  (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) (ι : Interp q α)

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] in
include hroot hq in
/-- **Lines 2 and 5**: the answer `0` is right. -/
theorem prob_of_idStar_zero (h : idStar G U q = some .zero) (M : SCM G α) :
    prob M (q.inst ι) = 0 := by
  cases hz : zeroQ G U q with
  | true => exact prob_zero_of_zeroQ hroot hq ι hz M
  | false =>
    rw [idStar_of_not_zeroQ hz] at h
    split_ifs at h
    cases h

include hroot hq in
/-- **Line 6**: the product over the c-components, summed, is the probability; it is the
check's formula `ctfVal`, a sum of products of P\* terms. -/
theorem prob_of_idStar_prod {H : Cg V} {S : Finset (Finset V)} (h : idStar G U q = some (.prod H S))
    (M : SCM G α) : prob M (q.inst ι) = ctfVal (G := G) (U := U) ι (pstar U M) := by
  cases hz : zeroQ G U q with
  | true => rw [idStar_of_zeroQ hz] at h; cases h
  | false =>
    rw [idStar_of_not_zeroQ hz] at h
    split_ifs at h with h8
    rw [line8_eq_def6 hq hz] at h8
    refine prob_eq_ctfVal hroot hq ι h8 ?_ M
    rintro ⟨b, hb, h1, h2⟩
    have : zeroQ G U q = true := by
      simp only [zeroQ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact Or.inl ⟨b, hb, h1, h2⟩
    rw [hz] at this
    exact absurd this (by decide)

end Value

/-! ## SP08 Thm 32: the graphical criterion -/

variable (G U q) in
/-- **SP08 Thm 32's witness**: the query is not `0`, and some c-component `S` has a
subscript value `x` of a vertex that conflicts with another subscript value of it in `S`,
or with the value of one of its nodes in `S`. -/
def CgWitness : Prop :=
  zeroQ G U q = false ∧ ∃ k ∈ vars G U q, ∃ k' ∈ vars G U q, k'.1 ∈ comp G U q k.1 ∧
    ((∃ P ∈ G.parents k.1, P ∈ G.parents k'.1 ∧ P ∉ U ∧
      cgEq G U q (pval G k.2 P) (pval G k'.2 P) = false) ∨
    (k'.1 ∈ G.parents k.1 ∧ cgEq G U q (pval G k.2 k'.1) (.node k') = false))

theorem cgWitness_iff : CgWitness G U q ↔ (idStar G U q).isSome = false := by
  unfold CgWitness
  cases hz : zeroQ G U q with
  | true => simp [idStar_of_zeroQ hz]
  | false =>
    rw [idStar_of_not_zeroQ hz]
    simp only [true_and]
    have : (line8 G U q = false) ↔ ∃ k ∈ vars G U q, ∃ k' ∈ vars G U q,
        k'.1 ∈ comp G U q k.1 ∧
        ((∃ P ∈ G.parents k.1, P ∈ G.parents k'.1 ∧ P ∉ U ∧
          cgEq G U q (pval G k.2 P) (pval G k'.2 P) = false) ∨
        (k'.1 ∈ G.parents k.1 ∧ cgEq G U q (pval G k.2 k'.1) (.node k') = false)) := by
      unfold line8
      rw [decide_eq_false_iff_not]
      simp only [not_forall, not_and_or, Bool.not_eq_true, exists_prop]
    rw [← this]
    split_ifs with h
    · simp [h]
    · simp [Bool.not_eq_true] at h
      simp [h]

/-- **SP08 Thm 32, repaired**: a query is not identifiable exactly when the graph has a
witness, for latents that are roots. -/
theorem not_identifiable_iff_cgWitness (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hq : q.Observed U) :
    (∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiable G U β q) ↔ CgWitness G U q := by
  rw [cgWitness_iff, ← Bool.not_eq_true, idStar_iff hroot hq]
  constructor
  · rintro ⟨β, i1, i2, h⟩ h'
    exact h (@h' β i1 i2)
  · intro h
    by_contra h'
    refine h fun β _ _ => ?_
    by_contra h''
    exact h' ⟨β, inferInstance, inferInstance, h''⟩

/-! ## The literal readings, for the witnesses of G1 and G2 -/

variable (G U q) in
/-- **The printed line 8 on the unminimized events**: two events in one c-component, where
the first's subscript sets a vertex to `x ∈ sub(S)` and the second is an event of that
vertex with value `x′ ∈ ev(S)`, `x′ ≠ x`. A true answer is a FAIL. -/
def lit8Fail : Bool :=
  q.any fun a => q.any fun b => decide (b.v ∈ comp G U q a.v ∧ a.sub b.v ≠ none ∧
    a.sub b.v ≠ some b.val)

variable (G U q) in
/-- The value of a node: its known label, or the node. -/
def nodeVal (k : V × SInterv V) : CgVal V :=
  match cgKnown G U q k with
  | some c => .lab c
  | none => .node k

variable (G U q) in
/-- **The literal line-6 subscript is ill-formed**: for a node `k` of the graph, the
subscript `v(G′) ∖ s^i` together with `k`'s own world gives one vertex two values. Either its
own world sets a vertex that another component's node has a different value at, or two
nodes of another component have different values at one vertex. -/
def lit6IllFormed : Bool :=
  decide (∃ k ∈ vars G U q, ∃ k' ∈ vars G U q, k'.1 ∉ comp G U q k.1 ∧
    ((k.2 k'.1).any (fun c => !cgEq G U q (.lab c) (nodeVal G U q k')) = true ∨
      ∃ k'' ∈ vars G U q, k''.1 = k'.1 ∧
        cgEq G U q (nodeVal G U q k') (nodeVal G U q k'') = false))

end PearlDoCalculus.Ctf
