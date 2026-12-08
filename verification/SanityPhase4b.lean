/-
The sanity table of phase 4b (`docs/design-phase4b.md`, section 5.3), for the amended
IDC* of unit B4 (`Ctf.idcStarA`, `PearlDoCalculus/Ctf/IdcAmended.lean`).

Run with `lake env lean verification/SanityPhase4b.lean`; the output is committed as
`verification/sanity_phase4b_output.txt`. Each expectation is a `#guard`, so the file fails
if one does not hold; the `#eval` lines print the answers, and for D6a and the two NO
answers the pair that line 5 receives (`Ctf.line5Pair`; its subscripts are not minimized,
the check minimizes them). As in phase 4,
statements about runs of the algorithm are checked by evaluation only: `decide` does not
reduce `dsepSetB` on the twin graph. Graphs are written with their latents as vertices
(an ADMG's bidirected edge `a ↔ b` is a latent root with edges to `a` and `b`).
-/
import PearlDoCalculus
open PearlDoCalculus PearlDoCalculus.Ctf

def mkG (n : ℕ) (es : List (ℕ × ℕ)) (rk : List ℕ) : DAG (Fin n) where
  edge u v := (u.val, v.val) ∈ es ∧ rk.getD u.val 0 < rk.getD v.val 0
  decEdge := fun _ _ => inferInstance
  rank v := rk.getD v.val 0
  rank_strict_mono := fun _ _ h => h.2

def uset {n : ℕ} [NeZero n] (l : List ℕ) : Finset (Fin n) := (l.map fun u => Fin.ofNat n u).toFinset
def sb {n : ℕ} (l : List (ℕ × ℕ)) : SInterv (Fin n) := fun v => (l.find? (·.1 = v.val)).map (·.2)
def ev {n : ℕ} [NeZero n] (v : ℕ) (l : List (ℕ × ℕ)) (x : ℕ) : SAtom (Fin n) :=
  ⟨Fin.ofNat n v, sb l, x⟩

def showA {n : ℕ} (a : SAtom (Fin n)) : String :=
  let s := (List.finRange n).filterMap fun u => (a.sub u).map fun c => s!"v{u.val}={c}"
  let sub := if s.isEmpty then "" else "_{" ++ String.intercalate "," s ++ "}"
  s!"V{a.v.val}{sub} = {a.val}"
def showQ {n : ℕ} (q : SQuery (Fin n)) : String := "[" ++ String.intercalate ", " (q.map showA) ++ "]"
def showP {n : ℕ} (p : SQuery (Fin n) × SQuery (Fin n)) : String :=
  s!"gamma' {showQ p.1}  delta' {showQ p.2}"

/-! ## E2 (G6's instance): `V0 → V1 → V2`, `V0 ↔ V1`, `V1 ↔ V2`. γ follows from δ. -/

def gE2 : DAG (Fin 5) := mkG 5 [(0, 1), (1, 2), (3, 0), (3, 1), (4, 1), (4, 2)] [1, 2, 3, 0, 0]
def γE2 : SQuery (Fin 5) := [ev 1 [(2, 1)] 1, ev 2 [] 0]
def δE2 : SQuery (Fin 5) := [ev 1 [] 1, ev 2 [(0, 1)] 1, ev 2 [(1, 1)] 0]
#guard idcStarA gE2 (uset [3, 4]) γE2 δE2 = true
#guard idcStar gE2 (uset [3, 4]) γE2 δE2 = false
#eval IO.println s!"E2: idcStarA {idcStarA gE2 (uset [3, 4]) γE2 δE2}, idcStar {idcStar gE2 (uset [3, 4]) γE2 δE2}; S2 leaves gamma' {showQ (dropImplied gE2 (uset [3, 4]) γE2 δE2)}"

/-! ## (198, 2): the chain `V0 → V1 → V2`, no latents. -/

def g198 : DAG (Fin 3) := mkG 3 [(0, 1), (1, 2)] [1, 2, 3]
def γ198 : SQuery (Fin 3) := [ev 0 [(2, 0)] 0]
def δ198 : SQuery (Fin 3) := [ev 2 [(0, 0)] 1, ev 2 [(1, 0)] 1]
#guard idcStarA g198 ∅ γ198 δ198 = true
#eval IO.println s!"(198, 2): idcStarA {idcStarA g198 ∅ γ198 δ198}, idcStar {idcStar g198 ∅ γ198 δ198}"

/-! ## (15, 3): `V1 → V2`, isolated `V0`; residual, and not identifiable with `Fin 3`
(`Examples.IdcStar153.not_idc153`). -/

open Examples.IdcStar153 in
#guard idcStarA g153 ∅ γ153 δ153 = false
open Examples.IdcStar153 in
#guard decide (Residual g153 ∅ (line5Pair g153 ∅ γ153 δ153).1 (line5Pair g153 ∅ γ153 δ153).2)
open Examples.IdcStar153 in
#eval IO.println s!"(15, 3): idcStarA {idcStarA g153 ∅ γ153 δ153}; line 5 gets {showP (line5Pair g153 ∅ γ153 δ153)}; residual {decide (Residual g153 ∅ (line5Pair g153 ∅ γ153 δ153).1 (line5Pair g153 ∅ γ153 δ153).2)}"

/-! ## E1: `X → Y`, `X ↔ Y`; `P(X = 0 | Y_{x=0} = 0)`. -/

def gE1 : DAG (Fin 3) := mkG 3 [(0, 1), (2, 0), (2, 1)] [1, 2, 0]
def γE1 : SQuery (Fin 3) := [ev 0 [] 0]
def δE1 : SQuery (Fin 3) := [ev 1 [(0, 0)] 0]
#guard idcStarA gE1 (uset [2]) γE1 δE1 = true
#eval IO.println s!"E1: idcStarA {idcStarA gE1 (uset [2]) γE1 δE1}, idcStar {idcStar gE1 (uset [2]) γE1 δE1}"

/-! ## D6a: `Z ↔ C ↔ Y` (`Examples.IdcStarG4.g4G`); `P(y | z, c)`. `z` is not moved, and
line 5 answers. -/

def γD6 : SQuery (Fin 5) := [ev 2 [] 0]
def δD6 : SQuery (Fin 5) := [ev 0 [] 0, ev 1 [] 0]
open Examples.IdcStarG4 in
#guard idcStarA g4G (uset [3, 4]) γD6 δD6 = true
open Examples.IdcStarG4 in
#guard showP (line5Pair g4G (uset [3, 4]) γD6 δD6) = showP (γD6, δD6)
open Examples.IdcStarG4 in
#eval IO.println s!"D6a: idcStarA {idcStarA g4G (uset [3, 4]) γD6 δD6}, idcStar {idcStar g4G (uset [3, 4]) γD6 δD6}; line 5 gets {showP (line5Pair g4G (uset [3, 4]) γD6 δD6)}"

/-! ## A query of D11's first column, (4, 1): `V0 → V1`, `V0 → V2`, no latents. The check
passes on δ′ and fails on `γ′ ∧ δ′`, so by L1 (`Ctf.idcStarA_exact`) the query is not
identifiable for some sets of values. -/

def g41 : DAG (Fin 3) := mkG 3 [(0, 1), (0, 2)] [1, 2, 3]
def γ41 : SQuery (Fin 3) := [ev 1 [] 0]
def δ41 : SQuery (Fin 3) := [ev 1 [(0, 1), (2, 1)] 1]
#guard idcStarA g41 ∅ γ41 δ41 = false
#guard ctfCheck g41 ∅ (line5Pair g41 ∅ γ41 δ41).2 = true
#guard ctfCheck g41 ∅ ((line5Pair g41 ∅ γ41 δ41).1 ++ (line5Pair g41 ∅ γ41 δ41).2) = false
#guard !decide (Residual g41 ∅ (line5Pair g41 ∅ γ41 δ41).1 (line5Pair g41 ∅ γ41 δ41).2)
#eval IO.println s!"(4, 1): idcStarA {idcStarA g41 ∅ γ41 δ41}; line 5 gets {showP (line5Pair g41 ∅ γ41 δ41)}; check on delta' {ctfCheck g41 ∅ (line5Pair g41 ∅ γ41 δ41).2}, on the joint {ctfCheck g41 ∅ ((line5Pair g41 ∅ γ41 δ41).1 ++ (line5Pair g41 ∅ γ41 δ41).2)}; residual {decide (Residual g41 ∅ (line5Pair g41 ∅ γ41 δ41).1 (line5Pair g41 ∅ γ41 δ41).2)}"
