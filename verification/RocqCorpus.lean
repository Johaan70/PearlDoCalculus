import PearlDoCalculus

/-!
# The corpus for the Rocq check (phase V, unit V5, R7–R8)

```
lake env lean --run verification/RocqCorpus.lean <out.v>
```

Writes the corpus that the Rocq side checks by computation (`docs/design-rocq.md`,
section 4), as one Rocq source file in the format of `rocq/CORPUS.md`, version 2:
* **d-separation cases:** a graph, three sets `X`, `Y`, `Z`, and the answer of
  `Computable.dsepSetB`;
* **ID cases:** a graph with latent vertices, a query `(X, Y)`, and the answer of
  `IdAlgo.idCheck`;
* **formula cases** (R8): a query that `IdAlgo.idCheck` accepts, Lean's formula
  `Formula.idFormulaS` for it, and three random positive models in SP08's form; the
  expected answer is `true`: the formula's value is `P_x(y)` in each model, at all values of
  `X`, `Y` and of the formula's other free vertices (`Formula.idFormulaS` may leave an
  observed vertex free when the effect does not depend on its value, as in the napkin
  formula);
* **negative controls:** one case of each kind made wrong on purpose (a flipped answer for
  d-separation and ID; for formulas the front-door formula with a factor dropped), listed
  in `corpus_controls`; the Rocq check passes only if exactly these cases disagree.

The corpus is not committed. It is determined by this file: the seed and the sizes below.

**The graphs.** A graph is first built in a canonical form: observed vertices `0, ..., k-1`
with edges `a → b` only for `a < b`, and one latent vertex for each group of observed
children, numbered after them. Every DAG with latent roots is isomorphic to one of these.
Each graph is then relabelled by a random permutation of all its vertices (latent ones
included), so that the Rocq side never sees a topological numbering. The library's `DAG`
needs a rank that increases along edges: the canonical one (latent vertices `0`, observed
vertex `v` rank `v + 1`) is carried along the permutation, and the program checks that
every listed edge increases it, so the graph that Lean decides is exactly the exported one.

**The lists.**
* d-separation: a few textbook graphs; every graph on 2 and 3 vertices with every triple
  of disjoint sets; every graph on 4 vertices with every pair of distinct single vertices
  and every `Z` among the other two; 400 random graphs with 5 to 7 observed vertices and up
  to 3 latent vertices, with random sets over all vertices.
* ID: a few textbook graphs; every graph with at most 3 observed vertices and at most 2
  latent vertices with two children each (on distinct pairs), with every query; every such
  graph with 4 observed vertices, with one random query; 400 random graphs with 5 to 7
  observed vertices and up to 3 latent vertices with 2 or 3 children.
* formulas: the identifiable textbook queries, then random queries (`|X ∪ Y| ≤ 3`) on
  random graphs with 2 to 5 observed vertices and up to 2 shared latent vertices, each
  observed vertex with a private latent parent (a latent with that single child, which
  adds no confounding), until there are 100 cases with the control. A model gives each
  vertex 2 or 3 values, the latent vertices laws with positive integer weights up to 9,
  and each observed vertex `v` the function `(r(other parents) + private value) mod |v|`
  for a random table `r`, so its observed law is positive; at most 512 background
  assignments. The random draws of the formula list come after those of the other two
  lists, which are unchanged from R7.
-/

open PearlDoCalculus

namespace RocqCorpus

/-! ## A pseudo-random generator with a fixed seed -/

/-- The seed of the corpus. -/
def seed : UInt64 := 20261206

/-- Random graphs for each list. -/
def randomGraphs : Nat := 400

/-- A 64-bit linear congruential generator (Knuth's MMIX constants); the high bits are used. -/
abbrev RandM := StateM UInt64

def nextRaw : RandM Nat := do
  let s := (← get) * 6364136223846793005 + 1442695040888963407
  set s
  return (s >>> 33).toNat

/-- A number in `0, ..., k - 1` (`0` for `k = 0`). -/
def below (k : Nat) : RandM Nat := do
  let x ← nextRaw
  return if k = 0 then 0 else x % k

/-- True with probability `num / den`. -/
def chance (num den : Nat) : RandM Bool := do
  return (← below den) < num

/-- A random permutation of `0, ..., n - 1`, as the array of images. -/
def perm (n : Nat) : RandM (Array Nat) := do
  let mut a := Array.range n
  for i in [0:n] do
    let j := i + (← below (n - i))
    let ai := a[i]!
    let aj := a[j]!
    a := (a.set! i aj).set! j ai
  return a

/-! ## Lists of numbers -/

def sortNat (l : List Nat) : List Nat := l.mergeSort (· ≤ ·)

def lexLe (p q : Nat × Nat) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)

def sortEdges (l : List (Nat × Nat)) : List (Nat × Nat) := l.mergeSort lexLe

/-- All sublists (subsets) of a list. -/
def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

/-- The pairs `(a, b)` with `a < b < k`. -/
def pairs (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap fun b => (List.range b).map fun a => (a, b)

/-- A random subset of `pool` with between `lo` and `hi` elements, sorted. -/
def randSubset (pool : List Nat) (lo hi : Nat) : RandM (List Nat) := do
  let hi := min hi pool.length
  if hi < lo then return []
  let size := lo + (← below (hi - lo + 1))
  let π ← perm pool.length
  return sortNat ((List.range size).map fun i => pool.getD π[i]! 0)

/-! ## Graphs -/

/-- A graph in canonical form: observed vertices `0, ..., k - 1`, directed edges `a → b`
with `a < b` among them, and one latent vertex `k + j` for the group `groups[j]` of
observed children. -/
structure Canon where
  k : Nat
  dir : List (Nat × Nat)
  groups : List (List Nat)

/-- A corpus graph: `n` vertices, the edges sorted, the latent vertices sorted, and a rank
for each vertex (for the library's `DAG`; it must increase along every edge). -/
structure CGraph where
  n : Nat
  edges : List (Nat × Nat)
  latent : List Nat
  rank : Array Nat

def Canon.n (c : Canon) : Nat := c.k + c.groups.length

/-- The canonical graph relabelled by `π`: vertex `c` becomes `π[c]`. -/
def Canon.relabel (c : Canon) (π : Array Nat) : CGraph :=
  let n := c.n
  let lat := (List.range c.groups.length).map (c.k + ·)
  let es := c.dir ++ (List.range c.groups.length).flatMap fun j =>
    (c.groups.getD j []).map fun v => (c.k + j, v)
  let inv := Id.run do
    let mut inv := Array.replicate n 0
    for v in [0:n] do
      inv := inv.set! π[v]! v
    return inv
  { n := n
    edges := sortEdges (es.map fun (a, b) => (π[a]!, π[b]!))
    latent := sortNat (lat.map (π[·]!))
    rank := (Array.range n).map fun w => let v := inv[w]!; if v < c.k then v + 1 else 0 }

/-- The canonical graph with its own labels. -/
def Canon.plain (c : Canon) : CGraph := c.relabel (Array.range c.n)

/-- The library's DAG of a corpus graph. An edge is kept only if the rank increases along
it, which `CGraph.wellFormed` checks for every listed edge. -/
def CGraph.dag (g : CGraph) : DAG (Fin g.n) where
  edge u v := (u.val, v.val) ∈ g.edges ∧ g.rank[u.val]! < g.rank[v.val]!
  decEdge := fun _ _ => inferInstance
  rank v := g.rank[v.val]!
  rank_strict_mono := fun _ _ h => h.2

/-- The finite set of the vertices in `l`. -/
def fset (n : Nat) (l : List Nat) : Finset (Fin n) :=
  ((List.finRange n).filter fun v => l.contains v.val).toFinset

def sortedSet (n : Nat) (l : List Nat) : Bool :=
  l.all (fun v => decide (v < n)) && (l.zip l.tail).all fun (a, b) => decide (a < b)

def disjoint (a b : List Nat) : Bool := a.all fun v => !b.contains v

/-- The conditions of `rocq/CORPUS.md`, section 2, and the ranks. -/
def CGraph.wellFormed (g : CGraph) : Bool :=
  g.n ≥ 1 && g.rank.size == g.n &&
  g.edges.all (fun (a, b) =>
    decide (a < g.n) && decide (b < g.n) && a != b && decide (g.rank[a]! < g.rank[b]!)) &&
  (g.edges.zip g.edges.tail).all (fun (p, q) => lexLe p q && p != q) &&
  sortedSet g.n g.latent &&
  g.edges.all (fun (_, b) => !g.latent.contains b)

/-! ## Lean's answers -/

/-- `X` and `Y` are d-separated by `Z` (`Computable.dsepSetB`, proved equal to
d-separation of sets by `Computable.dsepSetB_iff`). -/
def CGraph.dsep (g : CGraph) (X Y Z : List Nat) : Bool :=
  Computable.dsepSetB g.dag (fset g.n Z) (fset g.n X) (fset g.n Y)

/-- The ID check, `IdAlgo.idCheck`, with the latent vertices of the graph. -/
def CGraph.idc (g : CGraph) (X Y : List Nat) : Bool :=
  IdAlgo.idCheck g.dag (fset g.n g.latent) (fset g.n X) (fset g.n Y)

/-! ## Rocq rendering (`rocq/CORPUS.md`, section 6) -/

def rList (l : List String) : String :=
  if l.isEmpty then "[::]" else "[:: " ++ "; ".intercalate l ++ "]"

def rSet (l : List Nat) : String := rList (l.map toString)

def rBool (b : Bool) : String := if b then "true" else "false"

def rGraph (g : CGraph) : String :=
  s!"({g.n}, {rList (g.edges.map fun (a, b) => s!"({a}, {b})")}, {rSet g.latent})"

/-! ## The case lists -/

/-- A case list being built: the rendered cases, and the counts of `true` answers. -/
structure Cases where
  items : Array String := #[]
  yes : Nat := 0
  controls : List Nat := []

def Cases.next (c : Cases) : Nat := c.items.size

/-- Adds a d-separation case; `flip` makes it a negative control. -/
def Cases.addDsep (c : Cases) (g : CGraph) (X Y Z : List Nat) (note : String := "")
    (flip : Bool := false) : ExceptT String RandM Cases := do
  unless g.wellFormed do throw s!"d-separation case {c.next}: graph not well formed"
  unless sortedSet g.n X && sortedSet g.n Y && sortedSet g.n Z && disjoint X Y &&
      disjoint X Z && disjoint Y Z do
    throw s!"d-separation case {c.next}: sets not well formed"
  let ans := g.dsep X Y Z
  let e := if flip then !ans else ans
  let com := if note.isEmpty then "" else s!"(* {note} *) "
  return { c with
    items := c.items.push s!"{com}({c.next}, {rGraph g}, {rSet X}, {rSet Y}, {rSet Z}, {rBool e})"
    yes := c.yes + (if ans then 1 else 0)
    controls := if flip then c.controls ++ [c.next] else c.controls }

/-- Adds an ID case; `flip` makes it a negative control. -/
def Cases.addId (c : Cases) (g : CGraph) (X Y : List Nat) (note : String := "")
    (flip : Bool := false) : ExceptT String RandM Cases := do
  unless g.wellFormed do throw s!"ID case {c.next}: graph not well formed"
  unless sortedSet g.n X && sortedSet g.n Y && disjoint X Y && !Y.isEmpty &&
      disjoint X g.latent && disjoint Y g.latent do
    throw s!"ID case {c.next}: sets not well formed"
  let ans := g.idc X Y
  let e := if flip then !ans else ans
  let com := if note.isEmpty then "" else s!"(* {note} *) "
  return { c with
    items := c.items.push s!"{com}({c.next}, {rGraph g}, {rSet X}, {rSet Y}, {rBool e})"
    yes := c.yes + (if ans then 1 else 0)
    controls := if flip then c.controls ++ [c.next] else c.controls }

/-- The definitions of one list, in chunks of at most 100 cases. -/
def renderList (name ty : String) (items : Array String) : String := Id.run do
  let k := (items.size + 99) / 100
  let mut out := ""
  for j in [0:k] do
    let chunk := (items.extract (100 * j) (100 * j + 100)).toList
    out := out ++ s!"Definition {name}_chunk_{j} : seq {ty} :=\n  [:: " ++
      ";\n     ".intercalate chunk ++ "].\n\n"
  let all := if k = 0 then "[::]" else
    " ++ ".intercalate ((List.range k).map fun j => s!"{name}_chunk_{j}")
  return out ++ s!"Definition {name}_cases : seq {ty} := {all}.\n\n"

/-! ## Graph families -/

/-- Every canonical graph on `k` observed vertices with at most `maxLat` latent vertices,
each with two children, on distinct pairs. -/
def allCanon (k maxLat : Nat) : List Canon :=
  (subsets (pairs k)).flatMap fun dir =>
    ((subsets (pairs k)).filter (·.length ≤ maxLat)).map fun lats =>
      { k, dir, groups := lats.map fun (a, b) => [a, b] }

/-- A random canonical graph: each edge `a → b` (`a < b`) with probability 2/5, and up to
`maxGroups` latent vertices with 2 (or, with probability 1/5, 3) observed children. -/
def randCanon (k maxGroups : Nat) : RandM Canon := do
  let mut dir : List (Nat × Nat) := []
  for (a, b) in pairs k do
    if ← chance 2 5 then dir := dir ++ [(a, b)]
  let ng ← below (maxGroups + 1)
  let mut groups : List (List Nat) := []
  for _ in [0:ng] do
    let size := if k ≥ 3 && (← chance 1 5) then 3 else 2
    if k ≥ size then
      groups := groups ++ [← randSubset (List.range k) size size]
  return { k, dir, groups }

/-- The canonical graph relabelled at random, with the permutation. -/
def randRelabel (c : Canon) : RandM (CGraph × Array Nat) := do
  let π ← perm c.n
  return (c.relabel π, π)

def mapSet (π : Array Nat) (l : List Nat) : List Nat := sortNat (l.map (π[·]!))

/-- Every assignment of `vs` to `parts` parts, as lists of the parts' members. -/
def assignments (vs : List Nat) (parts : Nat) : List (Array (List Nat)) :=
  vs.foldr (fun v acc => acc.flatMap fun a =>
    (List.range (parts + 1)).map fun p => if p < parts then a.modify p (v :: ·) else a)
    [Array.replicate parts []]

/-! ## Textbook graphs -/

/-- `(name, graph)`, with canonical labels. -/
def textbook : List (String × Canon) :=
  [ ("chain X -> M -> Y: X = 0, M = 1, Y = 2", { k := 3, dir := [(0, 1), (1, 2)], groups := [] }),
    ("fork X <- M -> Y: M = 0, X = 1, Y = 2", { k := 3, dir := [(0, 1), (0, 2)], groups := [] }),
    ("collider X -> C <- Y: X = 0, Y = 1, C = 2",
      { k := 3, dir := [(0, 2), (1, 2)], groups := [] }),
    ("collider with a descendant: X = 0, Y = 1, C = 2, D = 3",
      { k := 4, dir := [(0, 2), (1, 2), (2, 3)], groups := [] }),
    ("bow (SP08 Fig. 1 (a)): X = 0, Y = 1, U = 2",
      { k := 2, dir := [(0, 1)], groups := [[0, 1]] }),
    ("front door (SP08 Fig. 2 (e)): X = 0, Z = 1, Y = 2, U = 3",
      { k := 3, dir := [(0, 1), (1, 2)], groups := [[0, 2]] }),
    ("back door: Z = 0, X = 1, Y = 2",
      { k := 3, dir := [(0, 1), (0, 2), (1, 2)], groups := [] }),
    ("napkin: W1 = 0, W2 = 1, X = 2, Y = 3, U1 = 4 (W1, Y), U2 = 5 (W1, X)",
      { k := 4, dir := [(0, 1), (1, 2), (2, 3)], groups := [[0, 3], [0, 2]] }),
    ("Verma: A = 0, B = 1, C = 2, D = 3, U = 4 (B, D)",
      { k := 4, dir := [(0, 1), (1, 2), (2, 3)], groups := [[1, 3]] }) ]

/-- The textbook queries: `(graph index, X, Y, Z)` for d-separation, `(graph index, X, Y)`
for ID, with canonical labels. -/
def textbookDsep : List (Nat × List Nat × List Nat × List Nat) :=
  [ (0, [0], [2], []), (0, [0], [2], [1]), (1, [1], [2], []), (1, [1], [2], [0]),
    (2, [0], [1], []), (2, [0], [1], [2]), (3, [0], [1], [3]), (3, [0], [1], []),
    (4, [0], [1], []), (4, [0], [1], [2]), (5, [0], [2], [1]), (5, [0], [2], [1, 3]),
    (6, [1], [2], [0]), (7, [0], [3], [2]), (8, [0], [3], [2]), (8, [0], [3], [1, 2]) ]

def textbookId : List (Nat × List Nat × List Nat) :=
  [ (4, [0], [1]), (5, [0], [2]), (5, [0], [1]), (6, [1], [2]), (7, [2], [3]),
    (8, [0], [3]), (8, [2], [3]), (8, [1], [3]) ]

/-! ## The corpus -/

def note (names : List (String × Canon)) (i : Nat) : String × Canon :=
  names.getD i ("", { k := 1, dir := [], groups := [] })

/-- The d-separation list. -/
def dsepCases : ExceptT String RandM Cases := do
  let mut c : Cases := {}
  for (i, X, Y, Z) in textbookDsep do
    let (nm, g) := note textbook i
    c ← c.addDsep g.plain X Y Z nm
  for k in [2, 3] do
    for g0 in allCanon k 0 do
      let (g, π) ← randRelabel g0
      for a in assignments (List.range k) 3 do
        c ← c.addDsep g (mapSet π a[0]!) (mapSet π a[1]!) (mapSet π a[2]!)
  for g0 in allCanon 4 0 do
    let (g, π) ← randRelabel g0
    for (a, b) in pairs 4 do
      let rest := (List.range 4).filter fun v => v != a && v != b
      for Z in subsets rest do
        let sw ← chance 1 2
        let (X, Y) := if sw then ([a], [b]) else ([b], [a])
        c ← c.addDsep g (mapSet π X) (mapSet π Y) (mapSet π Z)
  for _ in [0:randomGraphs] do
    let k := 5 + (← below 3)
    let g0 ← randCanon k 3
    let (g, _) ← randRelabel g0
    let all := List.range g.n
    let X ← randSubset all 1 2
    let Y ← randSubset (all.filter fun v => !X.contains v) 1 2
    let Z ← randSubset (all.filter fun v => !X.contains v && !Y.contains v) 0 3
    c ← c.addDsep g X Y Z
  -- the negative control: the chain, open given ∅, with its answer flipped
  let (nm, g) := note textbook 0
  c ← c.addDsep g.plain [0] [2] [] s!"NEGATIVE CONTROL, answer flipped: {nm}" (flip := true)
  return c

/-- The ID list. -/
def idCases : ExceptT String RandM Cases := do
  let mut c : Cases := {}
  for (i, X, Y) in textbookId do
    let (nm, g) := note textbook i
    c ← c.addId g.plain X Y nm
  for k in [1, 2, 3] do
    for g0 in allCanon k 2 do
      let (g, π) ← randRelabel g0
      for a in assignments (List.range k) 2 do
        unless a[1]!.isEmpty do
          c ← c.addId g (mapSet π a[0]!) (mapSet π a[1]!)
  for g0 in allCanon 4 2 do
    let (g, π) ← randRelabel g0
    let Y ← randSubset (List.range 4) 1 2
    let X ← randSubset ((List.range 4).filter fun v => !Y.contains v) 0 2
    c ← c.addId g (mapSet π X) (mapSet π Y)
  for _ in [0:randomGraphs] do
    let k := 5 + (← below 3)
    let g0 ← randCanon k 3
    let (g, π) ← randRelabel g0
    let Y ← randSubset (List.range k) 1 2
    let X ← randSubset ((List.range k).filter fun v => !Y.contains v) 0 2
    c ← c.addId g (mapSet π X) (mapSet π Y)
  -- the negative control: the bow, not identifiable, with its answer flipped
  let (nm, g) := note textbook 4
  c ← c.addId g.plain [0] [1] s!"NEGATIVE CONTROL, answer flipped: {nm}" (flip := true)
  return c

/-! ## Formula cases (R8) -/

/-- Formula cases, the formula negative control included. A smaller count can be given on
the command line for a timing slice: its random cases are the first ones of the full list,
and its last case is the control. -/
def formulaCount : Nat := 100

/-- The largest number of background assignments of a model. -/
def maxBackground : Nat := 512

/-- The members of a finite set of vertices, in increasing order. -/
def setList {n : Nat} (S : Finset (Fin n)) : List Nat :=
  ((List.finRange n).filter fun v => decide (v ∈ S)).map (·.val)

/-- A formula in the Rocq rendering of `rocq/CORPUS.md`, section 5.1. -/
def rExpr {n : Nat} : DoCalc.Expr (Fin n) → String
  | .prob Y Z X => s!"(fP {rSet (setList Y)} {rSet (setList Z)} {rSet (setList X)})"
  | .one => "fOne"
  | .mul a b => s!"(fMul {rExpr a} {rExpr b})"
  | .div a b => s!"(fDiv {rExpr a} {rExpr b})"
  | .sum S e => s!"(fSum {rSet (setList S)} {rExpr e})"

/-- The number of nodes of a formula. -/
def exprSize {n : Nat} : DoCalc.Expr (Fin n) → Nat
  | .prob .. => 1
  | .one => 1
  | .mul a b => exprSize a + exprSize b + 1
  | .div a b => exprSize a + exprSize b + 1
  | .sum _ e => exprSize e + 1

/-- The vertices of a formula. -/
def exprVars {n : Nat} : DoCalc.Expr (Fin n) → List Nat
  | .prob Y Z X => setList Y ++ setList Z ++ setList X
  | .one => []
  | .mul a b => exprVars a ++ exprVars b
  | .div a b => exprVars a ++ exprVars b
  | .sum S e => setList S ++ exprVars e

/-- The formula with one factor dropped: the first product, in preorder, replaced by its
left factor (the negative control of `docs/design-rocq.md`, section 4). -/
def dropFactor {n : Nat} : DoCalc.Expr (Fin n) → Option (DoCalc.Expr (Fin n))
  | .mul a _ => some a
  | .div a b => match dropFactor a with
    | some a' => some (.div a' b)
    | none => (dropFactor b).map (.div a ·)
  | .sum S e => (dropFactor e).map (.sum S ·)
  | _ => none

/-- Lean's formula for `P(Y | do(X))`, `Formula.idFormulaS`, with the latent vertices of the
graph. -/
def CGraph.formula (g : CGraph) (X Y : List Nat) : DoCalc.Expr (Fin g.n) :=
  Formula.idFormulaS g.dag (fset g.n g.latent) (fset g.n X) (fset g.n Y)

def CGraph.parents (g : CGraph) (v : Nat) : List Nat :=
  sortNat ((g.edges.filter fun (_, b) => b == v).map (·.1))

/-- The mixed-radix index of `vals` with the radices `cards` (the last varies fastest). -/
def mixedIndex (cards vals : List Nat) : Nat :=
  (cards.zip vals).foldl (fun acc (c, a) => acc * c + a) 0

/-- The digits of `idx` in the mixed radix `cards` (the last varies fastest). -/
def mixedDigits (cards : List Nat) (idx : Nat) : List Nat :=
  (cards.foldr (fun c (acc, r) => (r % c :: acc, r / c)) ([], idx)).1

/-- A random model of `g` in SP08's form (`rocq/CORPUS.md`, section 5.2), positive by
construction: every observed vertex `v` has a private latent parent `priv v` with the
values of `v` and a law with no zero, and the function of `v` is
`(r(other parents) + private value) mod card(v)` for a random table `r`. So every value of
`v` has positive probability given any values of its other parents. Values: 2 for each
vertex, or 3 with probability 1/4; at most `maxBackground` background assignments.
Laws: positive integers up to 9, divided by their sum. -/
def randModel (g : CGraph) (obs : List Nat) (priv : Nat → Nat) : RandM String := do
  let mut cards : Array Nat := Array.replicate g.n 2
  for _ in [0:20] do
    let mut cs := Array.replicate g.n 2
    for v in [0:g.n] do
      if ← chance 1 4 then cs := cs.set! v 3
    for v in obs do
      cs := cs.set! (priv v) cs[v]!
    let bg := g.latent.foldl (fun acc l => acc * cs[l]!) 1
    if bg ≤ maxBackground then
      cards := cs
      break
  let mut laws : List String := []
  for l in g.latent do
    let ws ← (List.range cards[l]!).mapM fun _ => do return 1 + (← below 9)
    let tot := ws.foldl (· + ·) 0
    laws := laws ++ [rList (ws.map fun w => s!"({w}, {tot})")]
  let mut tables : List String := []
  for v in obs do
    let ps := g.parents v
    let pc := ps.map (cards[·]!)
    let others := ps.filter (· != priv v)
    let oc := others.map (cards[·]!)
    let rs ← (List.range (oc.foldl (· * ·) 1)).mapM fun _ => below cards[v]!
    let len := pc.foldl (· * ·) 1
    let entries := (List.range len).map fun idx =>
      let ds := mixedDigits pc idx
      let e := ((ps.zip ds).find? fun (p, _) => p == priv v).map (·.2) |>.getD 0
      let key := mixedIndex oc ((ps.zip ds).filter (fun (p, _) => p != priv v) |>.map (·.2))
      (rs.getD key 0 + e) % cards[v]!
    tables := tables ++ [rSet entries]
  return s!"({rList (cards.toList.map toString)}, {rList laws}, {rList tables})"

/-- A formula case: the canonical graph `c` with a private latent parent for each observed
vertex added, relabelled at random (or not, for textbook graphs), the query, Lean's
formula and three random models. Returns `none` if `idCheck` refuses the query, if the
formula is too large, or (for a control) has no product to drop. -/
def formulaCase (num : Nat) (c : Canon) (X Y : List Nat) (relabel : Bool) (note : String)
    (control : Bool) : ExceptT String RandM (Option String) := do
  let s := c.groups.length
  let c' : Canon := { c with groups := c.groups ++ (List.range c.k).map fun v => [v] }
  let π ← if relabel then perm c'.n else pure (Array.range c'.n)
  let g := c'.relabel π
  unless g.wellFormed do throw s!"formula case {num}: graph not well formed"
  let X' := mapSet π X
  let Y' := mapSet π Y
  unless g.idc X' Y' do return none
  let f := g.formula X' Y'
  unless (exprVars f).all fun v => !g.latent.contains v do
    throw s!"formula case {num}: the formula mentions a latent vertex"
  if exprSize f > 400 then return none
  let f' ← if control then
      match dropFactor f with
      | some f' => pure f'
      | none => return none
    else pure f
  let obs := sortNat ((List.range c.k).map (π[·]!))
  let priv : Nat → Nat := fun w =>
    match (List.range c.k).find? fun v => π[v]! == w with
    | some v => π[c.k + s + v]!
    | none => 0
  let m1 ← randModel g obs priv
  let m2 ← randModel g obs priv
  let m3 ← randModel g obs priv
  let com := if note.isEmpty then "" else s!"(* {note} *) "
  return some (s!"{com}({num}, {rGraph g}, {rSet X'}, {rSet Y'}, {rExpr f'}, " ++
    s!"{rList [m1, m2, m3]}, true)")

/-- The formula list: the identifiable textbook queries, then random queries on graphs with
2 to 5 observed vertices and up to 2 shared latent vertices (`|X ∪ Y| ≤ 3`), then the
negative control: the front-door formula with a factor dropped. -/
def formulaCases (count : Nat := formulaCount) : ExceptT String RandM Cases := do
  let mut c : Cases := {}
  for (i, X, Y) in textbookId do
    let (nm, g) := note textbook i
    if let some t ← formulaCase c.next g X Y false nm false then
      c := { c with items := c.items.push t, yes := c.yes + 1 }
  let mut tries := 0
  while c.next + 1 < count && tries < 20 * count do
    tries := tries + 1
    let k := [2, 3, 3, 4, 4, 4, 5].getD (← below 7) 3
    let g0 ← randCanon k 2
    let Y ← randSubset (List.range k) 1 2
    let X ← randSubset ((List.range k).filter fun v => !Y.contains v) 0 (3 - Y.length)
    if let some t ← formulaCase c.next g0 X Y true "" false then
      c := { c with items := c.items.push t, yes := c.yes + 1 }
  let (nm, g) := note textbook 5
  match ← formulaCase c.next g [0] [2] false
      s!"NEGATIVE CONTROL, a factor dropped: {nm}" true with
  | some t => c := { c with items := c.items.push t, controls := c.controls ++ [c.next] }
  | none => throw "the formula control could not be made"
  return c

def header : String :=
  "(* The corpus of the Rocq check (phase V, unit V5), written by\n" ++
  "   verification/RocqCorpus.lean in the format of rocq/CORPUS.md, version 2.\n" ++
  s!"   Seed {seed}. Do not edit: the expected answers are Lean's. *)\n\n" ++
  "From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.\n" ++
  "From PearlRocq Require Import CorpusFormat.\n\n" ++
  "Definition corpus_version : nat := 2.\n\n"

end RocqCorpus

open RocqCorpus in
def main (args : List String) : IO UInt32 := do
  let (out, count) ← match args with
    | [out] => pure (out, formulaCount)
    | [out, k] => match k.toNat? with
      | some k => pure (out, k)
      | none => IO.eprintln "usage: RocqCorpus <out.v> [formula cases]"; return 2
    | _ => IO.eprintln "usage: RocqCorpus <out.v> [formula cases]"; return 2
  let run : ExceptT String RandM (Cases × Cases × Cases) := do
    let d ← dsepCases
    let i ← idCases
    let f ← formulaCases count
    return (d, i, f)
  let (r, _) := Id.run ((run.run).run seed)
  match r with
  | .error e => IO.eprintln s!"corpus not written: {e}"; return 1
  | .ok (d, i, f) =>
    let controls := d.controls.map (0, ·) ++ i.controls.map (1, ·) ++ f.controls.map (2, ·)
    let text := header ++
      s!"Definition corpus_counts : nat * nat * nat := ({d.items.size}, {i.items.size}, {f.items.size}).\n\n" ++
      s!"Definition corpus_controls : seq (nat * nat) := " ++
        rList (controls.map fun (a, b) => s!"({a}, {b})") ++ ".\n\n" ++
      renderList "dsep" "dsep_case" d.items ++
      renderList "id" "id_case" i.items ++
      renderList "formula" "formula_case" f.items
    IO.FS.writeFile out text
    IO.println s!"d-separation cases: {d.items.size} ({d.yes} separated, {d.items.size - d.yes} not)"
    IO.println s!"ID cases: {i.items.size} ({i.yes} identifiable, {i.items.size - i.yes} not)"
    IO.println s!"formula cases: {f.items.size} (each with 3 positive models)"
    IO.println s!"controls: {controls}"
    return 0
