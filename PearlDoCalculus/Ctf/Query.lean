/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Factor

/-!
# Symbolic counterfactual queries (phase 4, unit M5b)

`docs/design-phase4.md`, "Identifiability, with symbolic values". The identification of a
counterfactual depends on its values only through equalities between the values of one
variable. A query is therefore *symbolic*: a natural-number label stands in place of each
value (`SAtom`, `SQuery`). An interpretation maps the labels used at each vertex
injectively into the values of that vertex (`Interp`), and turns the query into a list of
events (`SQuery.inst`).

* `AgreeStar U M₁ M₂`: the two models have the same interventional laws on the observed
  vertices `Uᶜ`, under every intervention on observed vertices (the set P\*).
* `CtfIdentifiable G U α q`: for every interpretation, two models that agree on P\*, the
  first with a positive observed law, give the query the same probability.
* Minimization commutes with interpretation (`minimize_instSub`); minimizing twice, for a
  vertex and then for one of its ancestors in `G_{X̄}`, is minimizing once for the
  ancestor (`minimize_minimize`). The ancestors in `G_{X̄}` are the least set that contains
  the vertex and the parents of its members outside `X` (`ancCut_least`).
* A structural model has a value at every vertex (`SCM.nonempty`).

**Main results.** `SInterv`, `SAtom`, `SQuery`, `Interp`, `SQuery.inst`, `SQuery.Observed`,
`AgreeStar`, `CtfIdentifiable`, `minimize_instSub`, `eval_instSub_minimize`,
`ancCut_least`, `minimize_minimize`, `SCM.nonempty`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type}

/-! ## Queries and interpretations -/

/-- A symbolic intervention: a label at each vertex it sets. -/
abbrev SInterv (V : Type) : Type := Interv (fun _ : V => ℕ)

/-- A symbolic counterfactual event `v_sub = val`. -/
structure SAtom (V : Type) where
  v : V
  sub : SInterv V
  val : ℕ

/-- A symbolic counterfactual query: a conjunction of events. -/
abbrev SQuery (V : Type) : Type := List (SAtom V)

/-- The labels the query uses at `v`: the values of its events at `v`, and the values its
subscripts give `v`. -/
def SQuery.labelsAt (q : SQuery V) (v : V) : Set ℕ :=
  {n | ∃ a ∈ q, (a.v = v ∧ a.val = n) ∨ a.sub v = some n}

/-- **An interpretation** of the labels: injective at each vertex on the labels used. -/
structure Interp (q : SQuery V) (α : V → Type) where
  val : ∀ v, ℕ → α v
  inj : ∀ v, Set.InjOn (val v) (q.labelsAt v)

/-- A symbolic intervention, interpreted. -/
def instSub (f : ∀ v, ℕ → α v) (t : SInterv V) : Interv α := fun u => (t u).map (f u)

/-- A symbolic event, interpreted. -/
def SAtom.inst (f : ∀ v, ℕ → α v) (a : SAtom V) : Atom α := ⟨a.v, instSub f a.sub, f a.v a.val⟩

/-- A symbolic query, interpreted. -/
def SQuery.inst (q : SQuery V) (ι : Interp q α) : List (Atom α) := q.map (SAtom.inst ι.val)

/-- The query mentions only observed vertices: its events are on observed vertices, and its
subscripts set no latent vertex. -/
def SQuery.Observed (U : Finset V) (q : SQuery V) : Prop :=
  ∀ a ∈ q, a.v ∉ U ∧ ∀ u ∈ U, a.sub u = none

/-- A symbolic intervention sets no latent vertex. -/
def ObsSub (U : Finset V) (t : SInterv V) : Prop := ∀ u ∈ U, t u = none

/-- **Agreement on P\***: the same interventional law on the observed vertices, under every
intervention on observed vertices. -/
def AgreeStar [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (U : Finset V)
    (M₁ M₂ : SCM G α) : Prop :=
  ∀ X : Finset V, X ⊆ Uᶜ → ∀ x : Assignment (α := α) X,
    (doModel M₁.toCM X x).marginal Uᶜ = (doModel M₂.toCM X x).marginal Uᶜ

/-- **Counterfactual identifiability from P\***, with value sets `β`: every interpretation
gives the query the same probability in two models that agree on P\*, the first with a
positive observed law. -/
def CtfIdentifiable (G : DAG V) (U : Finset V) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] (q : SQuery V) : Prop :=
  ∀ ι : Interp q β, ∀ M₁ M₂ : SCM G β, AgreeStar U M₁ M₂ →
    (∀ a, M₁.toCM.marginal Uᶜ a ≠ 0) → prob M₁ (q.inst ι) = prob M₂ (q.inst ι)

theorem holds_inst_iff (q : SQuery V) (ι : Interp q α) (r : Profile G α) :
    Holds r (q.inst ι) ↔ ∀ a ∈ q, eval r (instSub ι.val a.sub) a.v = ι.val a.v a.val := by
  simp [Holds, SQuery.inst, SAtom.inst]

/-! ## Minimization and interpretation -/

omit [DecidableEq V] in
theorem dom_instSub (f : ∀ v, ℕ → α v) (t : SInterv V) : (instSub f t).dom = t.dom := by
  ext u
  simp [Interv.mem_dom, instSub]

theorem minimize_apply (x : Interv α) (v u : V) :
    minimize G x v u = if u ∈ ancCut G x.dom v then x u else none := rfl

/-- **Minimization commutes with interpretation.** -/
theorem minimize_instSub (f : ∀ v, ℕ → α v) (t : SInterv V) (v : V) :
    minimize G (instSub f t) v = instSub f (minimize G t v) := by
  funext u
  rw [minimize_apply, dom_instSub]
  simp only [instSub, minimize_apply]
  split_ifs <;> rfl

theorem eval_instSub_minimize (r : Profile G α) (f : ∀ v, ℕ → α v) (t : SInterv V) (v : V) :
    eval r (instSub f (minimize G t v)) v = eval r (instSub f t) v := by
  rw [← minimize_instSub, eval_minimize]

theorem minimize_of_none {x : Interv α} {v u : V} (h : x u = none) : minimize G x v u = none := by
  simp [minimize_apply, h]

theorem minimize_of_mem {x : Interv α} {v u : V} (h : u ∈ ancCut G x.dom v) :
    minimize G x v u = x u := by
  simp [minimize_apply, h]

theorem obsSub_minimize {U : Finset V} {t : SInterv V} (h : ObsSub U t) (v : V) :
    ObsSub U (minimize G t v) :=
  fun u hu => minimize_of_none (h u hu)

/-! ## The ancestors in `G_{X̄}`, and minimizing twice -/

/-- **The ancestors in `G_{X̄}` are the least set** that contains the vertex and the
parents of its members outside `X`. -/
theorem ancCut_least {X S : Finset V} {v : V} (hv : v ∈ S)
    (hS : ∀ u ∈ S, u ∉ X → ∀ p ∈ G.parents u, p ∈ S) : ancCut G X v ⊆ S := by
  unfold ancCut IdAlgo.ancIn
  refine Finset.iterate_subset S (IdAlgo.ancStep (cutIn G X) Finset.univ) ?_ {v}
    (Finset.singleton_subset_iff.mpr hv) _
  intro A hA w hw
  rcases Finset.mem_union.mp hw with h | h
  · exact hA h
  · obtain ⟨-, a, ha, hwa⟩ := Finset.mem_filter.mp h
    obtain ⟨he, haX⟩ : G.edge w a ∧ a ∉ X := hwa
    exact hS a (hA ha) haX w (mem_parents.mpr he)

theorem ancCut_subset_of_mem {X : Finset V} {w P : V} (hP : P ∈ ancCut G X w) :
    ancCut G X P ⊆ ancCut G X w :=
  ancCut_least hP fun _ hu huX _ hp => ancCut_closed hu huX hp

/-- Cutting by the part of `X` among the ancestors of `w` does not change the ancestors of
an ancestor of `w`. -/
theorem ancCut_inter {X : Finset V} {w P : V} (hP : P ∈ ancCut G X w) :
    ancCut G (X ∩ ancCut G X w) P = ancCut G X P := by
  apply Finset.Subset.antisymm
  · refine ancCut_least (mem_ancCut_self _ _) fun u hu huX p hp => ancCut_closed hu ?_ hp
    intro hX
    exact huX (Finset.mem_inter.mpr ⟨hX, ancCut_subset_of_mem hP hu⟩)
  · refine ancCut_least (mem_ancCut_self _ _) fun u hu huX p hp => ancCut_closed hu ?_ hp
    intro h
    exact huX (Finset.mem_inter.mp h).1

theorem dom_minimize (x : Interv α) (w : V) :
    (minimize G x w).dom = x.dom ∩ ancCut G x.dom w := by
  ext u
  rw [Interv.mem_dom, Finset.mem_inter, Interv.mem_dom, minimize_apply]
  by_cases h : u ∈ ancCut G x.dom w <;> simp [h]

/-- **Minimizing twice**: for `w`, then for an ancestor `P` of `w` in `G_{X̄}`, is
minimizing for `P`. -/
theorem minimize_minimize {x : Interv α} {w P : V} (hP : P ∈ ancCut G x.dom w) :
    minimize G (minimize G x w) P = minimize G x P := by
  funext u
  rw [minimize_apply, dom_minimize, ancCut_inter hP, minimize_apply, minimize_apply]
  by_cases h : u ∈ ancCut G x.dom P
  · simp [h, ancCut_subset_of_mem hP h]
  · simp [h]

theorem minimize_idem (x : Interv α) (w : V) : minimize G (minimize G x w) w = minimize G x w :=
  minimize_minimize (mem_ancCut_self _ _)

/-! ## Models have values everywhere -/

/-- **A structural model has a value at every vertex**: by induction on the rank, its
response functions have arguments, and their distributions have a point in the support. -/
theorem SCM.nonempty (M : SCM G α) (v : V) : Nonempty (α v) := by
  obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have hpa : Nonempty (PaVal G α v) := ⟨fun u => Classical.choice
      (ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp u.2)) u.1 rfl)⟩
    obtain ⟨f, -⟩ := (M.resp v).support_nonempty
    exact ⟨f (Classical.choice hpa)⟩

end PearlDoCalculus.Ctf
