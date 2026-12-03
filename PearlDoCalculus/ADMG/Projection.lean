/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Defs
public import PearlDoCalculus.Computable.Reach

/-!
# The latent projection and the exogenous form

For a DAG `G` with latent vertices `U`, whose latents may have parents
(`docs/design-admg.md`, unit 1):

* `latReach G U a`: the vertices that `a` reaches by a directed path of length at least
  one whose interior vertices are all latent (`mem_latReach`). It is computed by the
  search of `Computable/Reach`, so `decide` evaluates it.
* `exo G U`, **the exogenous form**: on the same vertices, an edge `a → c` whenever `c`
  is observed and `c ∈ latReach G U a`. Latents lose their parents (`exo_root`) and keep
  as children the observed vertices they reach through latents. When the latents of `G`
  are already roots, `exo G U` has the edges of `G` (`exo_edge_of_root`).
* `proj G U`, **the latent projection**: the ADMG on the observed vertices with `a → b`
  when `b ∈ latReach G U a`, and `a ↔ b` when `a ≠ b` and some latent reaches both.
* `proj_exo` (A1): the exogenous form has the same projection as `G`.

**Main results.** `latReach`, `mem_latReach`, `rank_lt_of_mem_latReach`, `exo`,
`exo_root`, `exo_edge_of_root`, `proj`, `latReach_exo`, `proj_exo`.
-/

@[expose] public section

open PearlDoCalculus DAG

namespace PearlDoCalculus.ADMG

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## Paths through latents -/

/-- One step out of a latent vertex: `b` is latent and `b → c`. -/
def latEdge (G : DAG V) (U : Finset V) (b c : V) : Prop := b ∈ U ∧ G.edge b c

instance (G : DAG V) (U : Finset V) : DecidableRel (latEdge G U) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The vertices that `a` reaches by a directed path of length at least one whose
interior vertices are latent: a first edge `a → b`, then steps out of latents. -/
def latReach (G : DAG V) (U : Finset V) (a : V) : Finset V :=
  Computable.reachSet (latEdge G U) (Finset.univ.filter (G.edge a))

/-- Membership in `latReach`: a first edge, then steps out of latents. -/
theorem mem_latReach {G : DAG V} {U : Finset V} {a c : V} :
    c ∈ latReach G U a ↔ ∃ b, G.edge a b ∧ Relation.ReflTransGen (latEdge G U) b c := by
  unfold latReach
  rw [Computable.mem_reachSet]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The rank increases along a path through latents. -/
theorem rank_lt_of_mem_latReach {G : DAG V} {U : Finset V} {a c : V}
    (h : c ∈ latReach G U a) : G.rank a < G.rank c := by
  obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
  clear h
  have h1 := G.rank_strict_mono a b hab
  have h2 : G.rank b ≤ G.rank c := by
    induction hbc with
    | refl => exact le_rfl
    | tail _ hst ih => exact ih.trans (G.rank_strict_mono _ _ hst.2).le
  omega

/-! ## The exogenous form -/

/-- **The exogenous form** of `G`: an edge `a → c` whenever `c` is observed and `a`
reaches `c` through latents. -/
def exo (G : DAG V) (U : Finset V) : DAG V where
  edge a c := c ∉ U ∧ c ∈ latReach G U a
  decEdge := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  rank := G.rank
  rank_strict_mono := fun _ _ h => rank_lt_of_mem_latReach h.2

/-- **In the exogenous form the latents are roots.** -/
theorem exo_root (G : DAG V) (U : Finset V) : ∀ u ∈ U, ∀ w, ¬ (exo G U).edge w u :=
  fun _ hu _ h => h.1 hu

/-- **When the latents of `G` are roots, `exo G U` has the edges of `G`**: no edge enters a
latent, so a path through latents is a single edge, and its end is observed. -/
theorem exo_edge_of_root (G : DAG V) (U : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (a c : V) : (exo G U).edge a c ↔ G.edge a c := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
    rcases Relation.ReflTransGen.cases_head hbc with rfl | ⟨d, hbd, _⟩
    · exact hab
    · exact absurd hab (hroot b hbd.1 a)
  · intro h
    refine ⟨fun hc => hroot c hc a h, mem_latReach.mpr ⟨c, h, .refl⟩⟩

/-- In the exogenous form a path through latents is a single edge, so it reaches the
observed vertices that `G` reaches through latents. -/
theorem latReach_exo {G : DAG V} {U : Finset V} {a c : V} :
    c ∈ latReach (exo G U) U a ↔ c ∉ U ∧ c ∈ latReach G U a := by
  rw [mem_latReach]
  constructor
  · rintro ⟨b, hab, hbc⟩
    rcases Relation.ReflTransGen.cases_head hbc with rfl | ⟨d, hbd, _⟩
    · exact hab
    · exact absurd hbd.1 hab.1
  · intro h
    exact ⟨c, h, .refl⟩

/-! ## The latent projection -/

/-- **The latent projection** of `G` onto its observed vertices: `a → b` when `a` reaches
`b` through latents, and `a ↔ b` when `a ≠ b` and some latent reaches both. -/
def proj (G : DAG V) (U : Finset V) : ADMG {v // v ∉ U} where
  dir a b := b.1 ∈ latReach G U a.1
  decDir := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))
  bi a b := a ≠ b ∧ ∃ u ∈ U, a.1 ∈ latReach G U u ∧ b.1 ∈ latReach G U u
  decBi := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  bi_symm := fun _ _ ⟨hne, u, hu, ha, hb⟩ => ⟨Ne.symm hne, u, hu, hb, ha⟩
  bi_irrefl := fun _ h => h.1 rfl
  rank a := G.rank a.1
  rank_strict_mono := fun _ _ h => rank_lt_of_mem_latReach h

/-- **A1: the exogenous form has the same latent projection as `G`.** -/
theorem proj_exo (G : DAG V) (U : Finset V) : proj (exo G U) U = proj G U := by
  refine ADMG.ext (fun a b => ?_) (fun a b => ?_) (fun _ => rfl)
  · show b.1 ∈ latReach (exo G U) U a.1 ↔ b.1 ∈ latReach G U a.1
    rw [latReach_exo]
    exact ⟨fun h => h.2, fun h => ⟨b.2, h⟩⟩
  · show (a ≠ b ∧ ∃ u ∈ U, a.1 ∈ latReach (exo G U) U u ∧ b.1 ∈ latReach (exo G U) U u) ↔
      (a ≠ b ∧ ∃ u ∈ U, a.1 ∈ latReach G U u ∧ b.1 ∈ latReach G U u)
    simp only [latReach_exo]
    exact ⟨fun ⟨h, u, hu, ha, hb⟩ => ⟨h, u, hu, ha.2, hb.2⟩,
      fun ⟨h, u, hu, ha, hb⟩ => ⟨h, u, hu, ⟨a.2, ha⟩, ⟨b.2, hb⟩⟩⟩

end PearlDoCalculus.ADMG
