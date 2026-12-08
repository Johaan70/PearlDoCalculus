/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/

/-!
# `idcheck`: the ID and IDC checks from the command line

`lake exe idcheck [--raw] [--certify[=PATH]] FILE` reads a causal graph and a query from a text
file and says whether the effect is identifiable (`docs/design-computable.md`, step 4).

**Input.** One item per line; `#` starts a comment.

* `a -> b`: a directed edge.
* `a <-> b`: a hidden common cause of `a` and `b` (a latent vertex with edges to both).
* `a`: a variable without edges.
* `query: Y | do(X)` for `P(Y | do(X))`, or `query: Y | do(X), W` for `P(Y | do(X), W)`;
  `Y`, `X`, `W` are comma-separated names, and `X` may be empty.

**What runs.** The tool does not compute the answer itself. It numbers the vertices (the
latents first, then the observed variables in a topological order, so that every edge goes
up and `rank v = v` is a rank), writes a Lean file with the graph over `Fin n`, and runs
`lean` on it: the file evaluates `IdAlgo.idCheck` (no `W`) or `Computable.idcCheckC` with
the moved set `Computable.movedSetC` (with `W`), the functions of the library about which
the completeness theorems are proved. So the tool needs the library built (`lake build`),
and it imports nothing from it: it is only a front end, and it builds in seconds.

**Overlapping sets.** If `Y` meets `X` or `W`, or `X` meets `W`, the tool normalizes the
query first: `Y` without `X ∪ W`, `W` without `X`. This is the same effect
(`ADMG.identifiable_sdiff_iff`, `ADMG.identifiableCond_congr`), and the IDC check is complete
only on the normalized query (`ADMG.idcCheckN_iff`; the raw check can say no on an
overlapping query whose normalized form is identifiable, `Examples.Overlap`). The first
line of the output then reads `normalized: P(…)` with the normalized query, and the rest,
the certificate included, is about it. If no variable of `Y` is left, the tool reports an
error: the query is trivial.

**Output.** `yes` or `no`; for a query with `W`, a second line `moved: {…}` with the
variables of `W` that IDC moves into the intervention. After `yes`, a line
`P(Y | do(X)) = …` (or `P(Y | W, do(X)) = …`) with the identifying formula, simplified by
proved steps: the expression `Formula.idFormulaS` (or `Formula.idcFormulaS`), printed by
`Formula.renderEquationTextbook` with the names of the input file
(`docs/design-simplify.md`). On the front-door graph it is
`P(y | do(x)) = Σ_m P(m | x) Σ_{x'} P(y | x', m) P(x')`. The formula is derivable from the
query, by `Formula.idFormulaS_derives`; the printed text is display only, and the printer
is not verified. With `--raw` the tool prints the unsimplified formula
`Formula.idFormula` (or `Formula.idcFormula`) with `Formula.renderEquation` instead
(`docs/design-formula.md`), and the certificate is about that one.

After `no` the tool prints the hedge that blocks identification
(`docs/design-hedge-witness.md`): the witness `Hedge.hedgeFrom`, the pair `F ⊊ F'` that
the proof of `Hedge.idCheck_false_hedge` builds, with the roots of `F`. The first line is
in the textbook style: the observed vertices of each set, with the bidirected arcs that
have both ends in it; the second gives the sets exactly as the certificate has them, the
latents written as their arcs in brackets. On the bow:

```
hedge for P(y | do(x)), F ⊊ F':
  F = {y}, F' = {x, y} (x <-> y), roots {y}
  as sets in the certificate: F = {y, [x <-> y]}, F' = {x, y, [x <-> y]}
```

For a query with `W` the hedge is the one of the failing case of the completeness proof
(`Idc.idc_only_if`): for `P(Y ∪ W' | do(X ∪ M))` if the ID check says yes for
`P(W' | do(X ∪ M))`, and for `P(W' | do(X ∪ M))` if not, with `M` the moved set and
`W' = W ∖ M`.

**Certificates.** With `--certify` the tool also writes a Lean file (next to the input,
with the extension `.lean`, or at `PATH`) in which the answer is a theorem proved by
`decide`, together with its consequence for identifiability through `Hedge.idCheck_iff`
or `Computable.idcCheckC_iff`. `lake env lean` on that file checks it with the kernel.
After `yes` the certificate also contains the formula as a Lean term (`formula`, printed by
`Formula.toLean`), the theorem `formula_eq` that it is the computed formula (simplified,
or with `--raw` the unsimplified one), by `decide`, and `formula_derives`: the query
derives `formula`, which has no `do` and only observed variables. After `no` it contains
the hedge: `F`, `F'` and the roots `R` as `Finset` literals, `witness` (the library's
`Hedge.hedgeFrom` gives this pair), `roots` and `hedge` (`Hedge.IsHedge` for the query),
all by `decide`; for a query without `W` also `not_identifiable_of_hedge`, non-identifiability
with the value types `Hedge.PM.Val2 U` from the printed hedge alone, by
`Hedge.PM.hedge_not_ident_Y`; for a query with `W` the case of the completeness proof
(`hedge_case`). The translation from the text file to the graph is not verified; the
certificate lists the numbering, so a reader can check it.

**Latents have no parents.** Every latent comes from an arc `a <-> b` and gets edges to `a`
and `b` only, so the input language cannot give a latent a parent. The tool still checks it
before writing the Lean file, and rejects the graph otherwise; and every generated file
proves `latents_roots : ∀ u ∈ U, ∀ w, ¬ G.edge w u` by `decide` before anything is
evaluated, so `lean` fails on a graph whose latents have parents. This is the hypothesis
under which the latents are read as the bidirected arcs of the input, and the hypothesis of
`Hedge.idCheck_iff`.

**Errors.** Unreadable lines, unknown or latent names in the query, an outcome `Y` inside
`X ∪ W`, cycles of directed edges, and a latent with a parent are reported with exit code 1.
-/

namespace IdCheckTool

/-! ## The input -/

/-- A query `P(Y | do(X))`, or `P(Y | do(X), W)` when `w` is given. -/
structure Query where
  y : List String
  x : List String
  w : Option (List String)

/-- One line of the input. -/
inductive Item where
  | directed (a b : String)
  | bidirected (a b : String)
  | vertex (a : String)
  | query (q : Query)

/-- A name: letters, digits, `_`, `'` and `.`. -/
def validName (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '\'' || c == '.'

/-- A trimmed name, or an error. -/
def name (ln : Nat) (s : String) : Except String String :=
  let t := s.trimAscii.toString
  if validName t then .ok t else .error s!"line {ln}: '{t}' is not a variable name"

/-- A comma-separated list of names; the empty string gives the empty list. -/
def names (ln : Nat) (s : String) : Except String (List String) :=
  if s.trimAscii.isEmpty then .ok [] else (s.splitOn ",").mapM (name ln)

/-- The query after `query:`. -/
def parseQuery (ln : Nat) (s : String) : Except String Query := do
  let err := s!"line {ln}: a query reads 'query: Y | do(X)' or 'query: Y | do(X), W'"
  let [ys, rest] := s.splitOn "|" | .error err
  let y ← names ln ys
  if y.isEmpty then .error s!"line {ln}: the query has no outcome Y"
  let rest := rest.trimAscii.toString
  unless rest.startsWith "do(" do .error err
  let [xs, after] := (rest.drop 3).toString.splitOn ")" | .error err
  let x ← names ln xs
  let after := after.trimAscii.toString
  if after.isEmpty then return { y, x, w := none }
  unless after.startsWith "," do .error err
  let w ← names ln (after.drop 1).toString
  if w.isEmpty then .error s!"line {ln}: the conditioning set after 'do(...),' is empty"
  return { y, x, w := some w }

/-- One line, without its comment; `none` for an empty line. -/
def parseLine (ln : Nat) (line : String) : Except String (Option Item) := do
  let s := ((line.splitOn "#").headD "").trimAscii.toString
  if s.isEmpty then return none
  if s.startsWith "query:" then
    return some (.query (← parseQuery ln (s.drop 6).toString))
  match s.splitOn "<->" with
  | [a, b] => return some (.bidirected (← name ln a) (← name ln b))
  | [_] =>
    match s.splitOn "->" with
    | [a, b] => return some (.directed (← name ln a) (← name ln b))
    | [a] => return some (.vertex (← name ln a))
    | _ => .error s!"line {ln}: one edge per line"
  | _ => .error s!"line {ln}: one edge per line"

/-! ## The graph over `Fin n` -/

/-- The graph, numbered: vertices `0, …, nLat - 1` are the latents, and every edge goes
from a lower to a higher number. -/
structure Numbered where
  /-- The display name of each vertex. -/
  label : Array String
  nLat : Nat
  edges : List (Nat × Nat)
  /-- The number of an observed variable. -/
  index : String → Option Nat

/-- Add `a` to `l` unless it is there. -/
def addNew (l : Array String) (a : String) : Array String :=
  if l.contains a then l else l.push a

/-- Observed variables in a topological order of the directed edges: repeatedly the first
variable (in the order of the file) whose parents are all placed. `none` for a cycle. -/
def topoOrder (vs : Array String) (es : List (String × String)) : Option (Array String) :=
  go vs.size #[]
where
  go : Nat → Array String → Option (Array String)
    | 0, acc => if acc.size == vs.size then some acc else none
    | k + 1, acc =>
      match vs.find? fun v => !acc.contains v &&
          es.all fun (a, b) => b != v || acc.contains a with
      | some v => go k (acc.push v)
      | none => if acc.size == vs.size then some acc else none

/-- Number the graph of the parsed items. -/
def number (items : List Item) : Except String Numbered := do
  let mut obs : Array String := #[]
  let mut dir : List (String × String) := []
  let mut lat : List (String × String) := []
  for it in items do
    match it with
    | .directed a b =>
      if a == b then .error s!"'{a} -> {a}' is a loop"
      obs := addNew (addNew obs a) b
      unless dir.contains (a, b) do dir := dir ++ [(a, b)]
    | .bidirected a b =>
      if a == b then .error s!"'{a} <-> {a}' joins a variable to itself"
      obs := addNew (addNew obs a) b
      unless lat.contains (a, b) || lat.contains (b, a) do lat := lat ++ [(a, b)]
    | .vertex a => obs := addNew obs a
    | .query _ => pure ()
  let some order := topoOrder obs dir | .error "the directed edges contain a cycle"
  let k := lat.length
  let index : String → Option Nat := fun v => (order.idxOf? v).map (k + ·)
  let idx (v : String) : Nat := (index v).getD 0
  let latEdges := (lat.zipIdx).flatMap fun ((a, b), i) => [(i, idx a), (i, idx b)]
  let dirEdges := dir.map fun (a, b) => (idx a, idx b)
  let latLabels := lat.toArray.map fun (a, b) => s!"latent of {a} <-> {b}"
  let edges := latEdges ++ dirEdges
  -- the latents must have no parents: the projection reads them as bidirected arcs, and the
  -- completeness theorems assume it (`Hedge.idCheck_iff`)
  if let some (a, b) := edges.find? fun (_, b) => b < k then
    .error s!"the latent variable {b} would have the parent {a}; latent variables must have no parents"
  return { label := latLabels ++ order, nLat := k, edges, index }

/-! ## The Lean file -/

/-- A `Finset` literal. -/
def finsetLit (l : List Nat) : String :=
  if l.isEmpty then "∅" else "{" ++ ", ".intercalate (l.map toString) ++ "}"

/-- The numbers of the variables of the query, checked (known, observed) and normalized
(disjoint). -/
structure Sets where
  y : List Nat
  x : List Nat
  w : Option (List Nat)
  /-- The normalized query, printed, when the given one had overlapping sets. -/
  normalized : Option String := none

/-- Look up and check the variables of the query, and normalize it: `Y` without `X ∪ W`,
`W` without `X`. -/
def querySets (g : Numbered) (q : Query) : Except String Sets := do
  let look (v : String) : Except String Nat :=
    match g.index v with
    | some i => .ok i
    | none => .error s!"the query names '{v}', which is not a variable of the graph"
  let y ← q.y.mapM look
  let x ← q.x.mapM look
  let w ← q.w.mapM (·.mapM look)
  let x := x.eraseDups
  let w := w.map (·.eraseDups)
  let y := y.eraseDups
  let wl := w.getD []
  let y' := y.filter fun v => !(x.contains v || wl.contains v)
  let w' := w.map (·.filter fun v => !x.contains v)
  if y'.isEmpty then
    .error "every variable of Y is in X or W, so the query is trivial"
  let name (i : Nat) := g.label[i]?.getD s!"{i}"
  let names (l : List Nat) := ", ".intercalate (l.map name)
  let changed := y'.length != y.length || (w'.map List.length) != (w.map List.length)
  let shown := s!"P({names y'} | do({names x})" ++
    (match w' with | some (a :: l) => s!", {names (a :: l)}" | _ => "") ++ ")"
  return { y := y', x := x, w := w', normalized := if changed then some shown else none }

/-- The header of the generated file: the graph and the sets. -/
def header (src : String) (g : Numbered) (s : Sets) : String :=
  let n := g.label.size
  let numbering := (g.label.toList.zipIdx).map fun (l, i) => s!"* `{i}`: {l}"
  let pairs := ", ".intercalate (g.edges.map fun (a, b) => s!"({a}, {b})")
  let lat := finsetLit (List.range g.nLat)
  "import PearlDoCalculus.Formula.Print\nimport PearlDoCalculus.Formula.Simplify\n" ++
  "import PearlDoCalculus.Hedge.Witness\n\n" ++
  s!"/-!\n# Generated by `lake exe idcheck` from `{src}`\n\n" ++
  "The vertices, the latent variables first:\n\n" ++ "\n".intercalate numbering ++ "\n-/\n\n" ++
  "open PearlDoCalculus DAG Identification Idc Computable\n\n" ++
  "set_option maxRecDepth 100000\n\n" ++
  "namespace IdCheckInput\n\n" ++
  s!"/-- The edges, as pairs of vertex numbers. -/\ndef edges : List (ℕ × ℕ) := [{pairs}]\n\n" ++
  s!"/-- The graph. Every edge goes up, so `rank v = v` is a rank. -/\n" ++
  s!"def G : DAG (Fin {n}) where\n" ++
  "  edge u v := (u.val, v.val) ∈ edges\n" ++
  "  decEdge := fun u v => inferInstanceAs (Decidable ((u.val, v.val) ∈ edges))\n" ++
  "  rank v := v.val\n" ++
  "  rank_strict_mono := by decide\n\n" ++
  s!"/-- The names of the vertices, for printing the formula. -/\n" ++
  s!"def names : Array String := #[{", ".intercalate (g.label.toList.map fun l => s!"\"{l}\"")}]\n\n" ++
  s!"/-- The latent variables. -/\ndef U : Finset (Fin {n}) := {lat}\n" ++
  "/-- The latent variables have no parents, checked by the kernel before anything is\n" ++
  "evaluated (the hypothesis of `Hedge.idCheck_iff`). -/\n" ++
  "theorem latents_roots : ∀ u ∈ U, ∀ w, ¬ G.edge w u := by decide\n" ++
  s!"/-- The intervention. -/\ndef X : Finset (Fin {n}) := {finsetLit s.x}\n" ++
  s!"/-- The outcome. -/\ndef Y : Finset (Fin {n}) := {finsetLit s.y}\n" ++
  (match s.w with
    | some w => s!"/-- The conditioning set. -/\ndef W : Finset (Fin {n}) := {finsetLit w}\n"
    | none => "") ++ "\n"

/-- The lines that print the query, the formula and its Lean term: in the textbook style,
or with `raw` in the style of `Formula.renderEquation`. -/
def formulaPart (raw : Bool) (query formula : String) : String :=
  let printer := if raw then "Formula.renderEquation" else "Formula.renderEquationTextbook"
  s!"#eval IO.println (\"IDCHECK-FORMULA \" ++ {printer} (fun v => names[v.val]!)\n" ++
    "  (" ++ query ++ ") (" ++ formula ++ "))\n" ++
  "#eval IO.println (\"IDCHECK-LEAN \" ++ Formula.toLean (fun v => toString v.val) (" ++
    formula ++ "))\n"

/-- The name of the formula: simplified (`Formula.idFormulaS`, `Formula.idcFormulaS`), or
with `raw` the unsimplified one. -/
def formulaName (raw : Bool) (cond : Bool) : String :=
  (if cond then "Formula.idcFormula" else "Formula.idFormula") ++ (if raw then "" else "S")

/-- The intervention of the IDC hedge, as a Lean term: `X` with the moved set. -/
def idcX : String := "(X ∪ movedSetC G X Y W)"

/-- The case of the IDC completeness proof, as a Lean term: whether the ID check says yes
for the conditioning set left over. -/
def idcCase : String := "IdAlgo.idCheck G U (X ∪ movedSetC G X Y W) (W \\ movedSetC G X Y W)"

/-- The outcome of the IDC hedge, as a Lean term: `Y ∪ W'` in case 1 and `W'` in case 2,
with `W'` the conditioning set left over (`Idc.idc_only_if`). -/
def idcY (case1 : Bool) : String :=
  if case1 then "(Y ∪ (W \\ movedSetC G X Y W))" else "(W \\ movedSetC G X Y W)"

/-- The line that evaluates the hedge witness `Hedge.hedgeFrom` for the query `P(ys | do(xs))`
and prints `F`, `F'` and the roots, as vertex numbers. -/
def hedgeEval (n : Nat) (xs ys : String) : String :=
  let nums (t : String) := s!"(((List.finRange {n}).filter fun i => decide (i ∈ {t})).map Fin.val)"
  s!"#eval match Hedge.hedgeFrom G U {xs} {ys} (List.finRange {n}) with\n" ++
  s!"  | some (F, F') => IO.println (\"IDCHECK-HEDGE \" ++ toString {nums "F"} ++ \" | \" ++\n" ++
  s!"      toString {nums "F'"} ++ \" | \" ++ toString {nums "(Hedge.rootsIn G F)"})\n" ++
  "  | none => pure ()\n"

/-- The lines that evaluate the check and the formula, and the hedge when the answer is no. -/
def evalPart (raw : Bool) (n : Nat) (s : Sets) : String :=
  match s.w with
  | none => "#eval IO.println s!\"IDCHECK-ANSWER {IdAlgo.idCheck G U X Y}\"\n" ++
    formulaPart raw "DoCalc.Expr.query Y X" (formulaName raw false ++ " G U X Y") ++
    hedgeEval n "X" "Y"
  | some _ =>
    "#eval IO.println s!\"IDCHECK-ANSWER {idcCheckC G U X Y W}\"\n" ++
    formulaPart raw "DoCalc.Expr.prob Y W X" (formulaName raw true ++ " G U X Y W") ++
    s!"#eval IO.println s!\"IDCHECK-CASE \{{idcCase}}\"\n" ++
    hedgeEval n idcX s!"(if {idcCase} then {idcY true} else {idcY false})" ++
    s!"#eval IO.println s!\"IDCHECK-MOVED \{((List.finRange {n}).filter fun i => " ++
      "decide (i ∈ movedSetC G X Y W)).map (·.val)}\"\n"

/-- A hedge found by the tool: `F`, `F'` and the roots of `F`, as vertex numbers. -/
structure HedgeOut where
  f : List Nat
  f' : List Nat
  roots : List Nat

/-- The hedge part of the certificate, for the query `P(ys | do(xs))` (Lean terms). `tac`
is the proof of each fact: `decide`, or for IDC first `rw [moved]`, so that the kernel
evaluates the moved set only once, in `moved`. -/
def hedgeCert (n : Nat) (xs ys tac : String) (h : HedgeOut) : String :=
  "\n/-! ## The hedge -/\n\n" ++
  "/-- The hedge printed by the tool (`F ⊊ F'`): the pair that the proof of step H2\n" ++
  "(`Hedge.idCheck_false_hedge`, through `Hedge.hedge_of_stuck`) builds, computed by\n" ++
  "`Hedge.hedgeFrom`. -/\n" ++
  s!"def F : Finset (Fin {n}) := {finsetLit h.f}\n" ++
  s!"/-- The larger set of the hedge. -/\ndef F' : Finset (Fin {n}) := {finsetLit h.f'}\n" ++
  s!"/-- The roots of `F`. -/\ndef R : Finset (Fin {n}) := {finsetLit h.roots}\n\n" ++
  "/-- The printed hedge is the witness of the library, by `decide`. -/\n" ++
  s!"theorem witness :\n    Hedge.hedgeFrom G U {xs} {ys} (List.finRange {n}) =\n" ++
  s!"      some (F, F') := by\n  {tac}\n\n" ++
  "/-- Its roots, by `decide`. -/\n" ++
  "theorem roots : Hedge.rootsIn G F = R := by decide\n\n" ++
  "/-- **The printed sets form a hedge** for the query, by `decide`. -/\n" ++
  s!"theorem hedge : Hedge.IsHedge G U {xs} {ys} F F' := by\n  {tac}\n"

/-- The theorems of the certificate, for the computed answer. -/
def certPart (raw : Bool) (n : Nat) (s : Sets) (ans : Bool) (moved : List Nat) (lit : String)
    (hedge : Option HedgeOut) (case1 : Bool) : String :=
  let fId := formulaName raw false
  let fIdc := formulaName raw true
  let all := s!"∀ (α : Fin {n} → Type) [∀ v, Nonempty (α v)], "
  let formulaDef :=
    "\n/-- The formula printed by the tool, as an expression of the do-calculus. -/\n" ++
    s!"def formula : DoCalc.Expr (Fin {n}) :=\n  {lit}\n\n"
  let fin := "\nend IdCheckInput\n"
  match s.w with
  | none =>
    let stmt := all ++ "Identifiable G α Uᶜ X Y"
    let hyps := "(by decide) (by decide) (by decide) (by decide)"
    s!"/-- The ID check, computed by `decide`. -/\n" ++
    s!"theorem check : IdAlgo.idCheck G U X Y = {ans} := by decide\n\n" ++
    (if ans then
      "/-- So `P(Y | do(X))` is identifiable (`Hedge.idCheck_iff`). -/\n" ++
      s!"theorem identifiable :\n    {stmt} :=\n" ++
      s!"  (Hedge.idCheck_iff G U X Y {hyps}).mp check\n" ++ formulaDef ++
      "/-- The computed formula is this expression, by `decide`. -/\n" ++
      s!"theorem formula_eq : {fId} G U X Y = formula := by decide\n\n" ++
      "/-- **The printed formula is derivable** from `P(Y | do(X))`, has no `do`, and mentions\n" ++
      s!"only observed variables (`{fId}_derives`). -/\n" ++
      "theorem formula_derives :\n    DoCalc.Derives G U (DoCalc.Expr.query Y X) formula ∧ " ++
      "formula.DoFree ∧\n      formula.vars ⊆ Uᶜ := by\n" ++
      "  rw [← formula_eq]\n" ++
      s!"  exact {fId}_derives G U X Y {hyps} check\n"
    else
      "/-- So `P(Y | do(X))` is not identifiable for some value types (`Hedge.idCheck_iff`). -/\n" ++
      s!"theorem not_identifiable :\n    ¬ {stmt} := by\n" ++
      s!"  rw [← Hedge.idCheck_iff G U X Y {hyps}, check]\n  decide\n" ++
      (match hedge with
        | none => ""
        | some h => hedgeCert n "X" "Y" "decide" h ++
          "\n/-- **The printed hedge blocks identification** (step H4,\n" ++
          "`Hedge.PM.hedge_not_ident_Y`): `P(Y | do(X))` is not identifiable with the value\n" ++
          "types `Hedge.PM.Val2 U`. -/\n" ++
          "theorem not_identifiable_of_hedge : ¬ Identifiable G (Hedge.PM.Val2 U) Uᶜ X Y :=\n" ++
          s!"  Hedge.PM.hedge_not_ident_Y G U hedge {hyps}\n")) ++ fin
  | some _ =>
    let stmt := all ++ "IdentifiableCond G α Uᶜ X Y ∅ W"
    let hyps := "\n    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)" ++
      " (by decide)"
    s!"/-- The moved set of IDC, computed by `decide`. -/\n" ++
    s!"theorem moved : movedSetC G X Y W = {finsetLit moved} := by decide\n\n" ++
    s!"/-- The IDC check, computed by `decide`. -/\n" ++
    s!"theorem check : idcCheckC G U X Y W = {ans} := by decide\n\n" ++
    (if ans then
      "/-- So `P(Y | do(X), W)` is identifiable (`Computable.idcCheckC_iff`). -/\n" ++
      s!"theorem identifiable :\n    {stmt} :=\n" ++
      s!"  (idcCheckC_iff G U X Y W {hyps}).mp check\n" ++ formulaDef ++
      "/-- The computed formula is this expression, by `decide`. -/\n" ++
      s!"theorem formula_eq : {fIdc} G U X Y W = formula := by decide\n\n" ++
      "/-- **The printed formula is derivable** from `P(Y | do(X), W)`, has no `do`, and\n" ++
      s!"mentions only observed variables (`{fIdc}_derives`). -/\n" ++
      "theorem formula_derives :\n    DoCalc.Derives G U (DoCalc.Expr.prob Y W X) formula ∧ " ++
      "formula.DoFree ∧\n      formula.vars ⊆ Uᶜ := by\n" ++
      "  rw [← formula_eq]\n" ++
      s!"  exact {fIdc}_derives G U X Y W {hyps} check\n"
    else
      "/-- So `P(Y | do(X), W)` is not identifiable for some value types\n" ++
      "(`Computable.idcCheckC_iff`). -/\n" ++
      s!"theorem not_identifiable :\n    ¬ {stmt} := by\n" ++
      s!"  rw [← idcCheckC_iff G U X Y W {hyps}, check]\n  decide\n" ++
      (match hedge with
        | none => ""
        | some h =>
          "\n/-- The case of the completeness proof (`Idc.idc_only_if`): with `W'` the\n" ++
          "conditioning set left over, the ID check for `P(W' | do(X ∪ moved))` says yes\n" ++
          "(case 1: the hedge is for `Y ∪ W'`) or no (case 2: the hedge is for `W'`). -/\n" ++
          s!"theorem hedge_case :\n    {idcCase} = {case1} := by\n  rw [moved]\n  decide\n" ++
          hedgeCert n idcX (idcY case1) "rw [moved]\n  decide" h)) ++ fin

/-! ## Running -/

/-- The rest of the first line of `out` that starts with `tag`. -/
def taggedLine (out : String) (tag : String) : Option String :=
  (out.splitOn "\n").findSome? fun l =>
    if l.startsWith tag then some (l.drop tag.length).toString else none

/-- The vertex numbers in a printed list such as `[0, 2]`. -/
def parseNums (t : String) : List Nat :=
  ((t.replace "[" "").replace "]" "").splitOn "," |>.filterMap (·.trimAscii.toString.toNat?)

/-- Read the hedge printed by the generated file. -/
def readHedge (out : String) : Option HedgeOut := do
  let l ← taggedLine out "IDCHECK-HEDGE "
  match l.splitOn "|" with
  | [a, b, c] => some { f := parseNums a, f' := parseNums b, roots := parseNums c }
  | _ => none

/-- The two children of a latent vertex (from `a <-> b`). -/
def latChildren (g : Numbered) (i : Nat) : List Nat :=
  g.edges.filterMap fun (a, b) => if a == i then some b else none

/-- The name of a vertex: an observed variable by its name, a latent by its arc. -/
def vName (g : Numbered) (i : Nat) : String :=
  if i < g.nLat then
    match latChildren g i with
    | [a, b] => s!"{g.label[a]?.getD "?"} <-> {g.label[b]?.getD "?"}"
    | _ => g.label[i]?.getD "?"
  else g.label[i]?.getD "?"

/-- A set in the textbook style: its observed vertices, then in parentheses the bidirected
arcs with both ends in the set. -/
def textbookSet (g : Numbered) (t : List Nat) : String :=
  let obs := t.filter (· ≥ g.nLat)
  let arcs := (List.range g.nLat).filter fun i =>
    let c := latChildren g i
    !c.isEmpty && c.all (obs.contains ·)
  "{" ++ ", ".intercalate (obs.map (vName g)) ++ "}" ++
    (if arcs.isEmpty then "" else " (" ++ ", ".intercalate (arcs.map (vName g)) ++ ")")

/-- A set exactly as the certificate has it: the observed vertices, then the latents
inside it, written as their arcs in brackets. -/
def exactSet (g : Numbered) (t : List Nat) : String :=
  let obs := t.filter (· ≥ g.nLat)
  let lat := t.filter (· < g.nLat)
  "{" ++ ", ".intercalate (obs.map (vName g) ++ lat.map fun i => "[" ++ vName g i ++ "]") ++ "}"

/-- The lines that print a hedge for `P(ys | do(xs))`. -/
def hedgeLines (g : Numbered) (ys xs : List Nat) (h : HedgeOut) : String :=
  let names (l : List Nat) := ", ".intercalate (l.map (vName g))
  s!"hedge for P({names ys} | do({names xs})), F ⊊ F':\n" ++
  s!"  F = {textbookSet g h.f}, F' = {textbookSet g h.f'}, roots \{{names h.roots}}\n" ++
  s!"  as sets in the certificate: F = {exactSet g h.f}, F' = {exactSet g h.f'}"

/-- Read the values printed by the generated file. -/
def readOutput (out : String) : Option (Bool × List Nat) := do
  let lines := out.splitOn "\n"
  let ans ← lines.findSome? fun l =>
    if l.startsWith "IDCHECK-ANSWER " then
      match (l.drop 15).trimAscii.toString with
      | "true" => some true
      | "false" => some false
      | _ => none
    else none
  let moved := (lines.findSome? fun l =>
    if l.startsWith "IDCHECK-MOVED " then
      let inner := ((l.drop 14).trimAscii.toString.replace "[" "").replace "]" ""
      some (parseNums inner)
    else none).getD []
  return (ans, moved)

def usage : String :=
  "usage: lake exe idcheck [--raw] [--certify[=PATH]] FILE\n" ++
  "  FILE has one edge per line ('a -> b', or 'a <-> b' for a hidden common cause),\n" ++
  "  '#' comments, and one line 'query: Y | do(X)' or 'query: Y | do(X), W'.\n" ++
  "  After 'yes' it prints the identifying formula, simplified by proved steps (the\n" ++
  "  printed text is display only); after 'no' the hedge F ⊊ F' that blocks it.\n" ++
  "  --raw prints the unsimplified formula instead, and certifies that one.\n" ++
  "  --certify writes a Lean file with the answer as a theorem by `decide`, and after\n" ++
  "  'yes' a theorem that the printed formula is derivable, after 'no' that the\n" ++
  "  printed sets form a hedge\n" ++
  "  (default: FILE with the extension .lean); check it with `lake env lean`."

/-- The command line: the input file, where to write a certificate, if asked, and
whether to print the unsimplified formula (`--raw`). -/
def parseArgs (args : List String) :
    Except String (String × Option (Option String) × Bool) := do
  let mut file : Option String := none
  let mut cert : Option (Option String) := none
  let mut raw := false
  for a in args do
    if a == "--raw" then raw := true
    else if a == "--certify" then cert := some none
    else if a.startsWith "--certify=" then cert := some (some (a.drop 10).toString)
    else if a.startsWith "-" then .error s!"unknown option {a}"
    else if file.isSome then .error "only one input file"
    else file := some a
  let some f := file | .error "no input file"
  return (f, cert, raw)

/-- Run `lean` on a generated file and return its standard output. -/
def runLean (content : String) : IO (Except String String) := do
  let lean := (← IO.getEnv "LEAN").getD "lean"
  let (h, path) ← IO.FS.createTempFile
  h.putStr content
  h.flush
  let out ← IO.Process.output { cmd := lean, args := #[path.toString] }
  IO.FS.removeFile path
  if out.exitCode == 0 then return .ok out.stdout
  return .error s!"lean failed on the generated file (is the library built? run `lake build`):\n{out.stdout}{out.stderr}"

def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"idcheck: {msg}"
  return 1

def main (args : List String) : IO UInt32 := do
  let (file, cert, raw) ← match parseArgs args with
    | .ok r => pure r
    | .error e => do IO.eprintln s!"idcheck: {e}\n{usage}"; return 1
  let text ← try IO.FS.readFile file catch e => return ← fail s!"cannot read {file}: {e}"
  let lines := (text.splitOn "\n").zipIdx
  let items ← match lines.filterMapM (fun (l, i) => parseLine (i + 1) l) with
    | .ok r => pure r
    | .error e => return ← fail e
  let queries := items.filterMap fun | .query q => some q | _ => none
  let q ← match queries with
    | [q] => pure q
    | [] => return ← fail "no line 'query: ...'"
    | _ => return ← fail "more than one query line"
  let g ← match number items with
    | .ok g => pure g
    | .error e => return ← fail e
  let s ← match querySets g q with
    | .ok s => pure s
    | .error e => return ← fail e
  let n := g.label.size
  -- the base name only: a path may contain `/-`, which would open a nested comment
  let head := header ((System.FilePath.mk file).fileName.getD "input") g s
  let out ← match ← runLean (head ++ evalPart raw n s ++ "\nend IdCheckInput\n") with
    | .ok o => pure o
    | .error e => return ← fail e
  let some (ans, moved) := readOutput out | return ← fail s!"unexpected output of lean:\n{out}"
  if let some shown := s.normalized then
    IO.println s!"normalized: {shown} (Y without X and W, W without X: the same effect)"
  IO.println (if ans then "yes" else "no")
  if s.w.isSome then
    let movedNames := moved.filterMap fun i => g.label[i]?
    IO.println ("moved: {" ++ ", ".intercalate movedNames ++ "}")
  let formula := taggedLine out "IDCHECK-FORMULA "
  let lit := taggedLine out "IDCHECK-LEAN "
  let hedge := readHedge out
  let case1 := (taggedLine out "IDCHECK-CASE ").map (·.trimAscii.toString == "true") |>.getD false
  if ans then
    let some f := formula | return ← fail s!"no formula in the output of lean:\n{out}"
    IO.println f
  else
    let some h := hedge | return ← fail s!"no hedge in the output of lean:\n{out}"
    -- the query of the hedge: `P(Y | do(X))`, or for IDC the failing case of the proof
    let (hy, hx) := match s.w with
      | none => (s.y, s.x)
      | some w =>
        let w' := w.filter (!moved.contains ·)
        (if case1 then s.y ++ w' else w', s.x ++ moved)
    IO.println (hedgeLines g hy hx h)
  if let some path := cert then
    let path := path.getD ((System.FilePath.mk file).withExtension "lean").toString
    if path == file then return ← fail s!"the certificate would overwrite {file}"
    let some lit := (if ans then lit else some "") |
      return ← fail s!"no Lean term of the formula in the output of lean:\n{out}"
    let hedgeCertified := if ans then none else hedge
    IO.FS.writeFile path (head ++ certPart raw n s ans moved lit hedgeCertified case1)
    IO.println s!"certificate: {path} (check it with: lake env lean {path})"
  return 0

end IdCheckTool

def main (args : List String) : IO UInt32 := IdCheckTool.main args
