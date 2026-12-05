/-
The list of declarations that the external kernel check exports (unit V1 of phase V,
`.github/workflows/external-kernel.yml`; `docs/results.md`, "External kernel check with
nanoda").

  lake env lean --run verification/ExportNames.lean <Module> <names-file> <deps-file>

Imports `<Module>` as `leanchecker --fresh` and `lean4export` do (`importModules` at its
default level, so private data and proof bodies are loaded).

`<names-file>`: one line per safe constant declared in `<Module>` or in a module under it
(`PearlDoCalculus` for the whole library), private and auxiliary constants included, as
`escaped<TAB>plain`:
* `escaped` is `Name.toString`, which `lean4export` reads back with `Syntax.decodeNameLit`;
  the program checks that it reads back to the same name;
* `plain` is the name with its components joined by dots and no escaping, as
  `verification/export_coverage.py` rebuilds names from the export.

Constants that are not safe are left out and counted: unsafe ones, and definitions marked
`partial`. The library declares neither itself, but Lean generates a `partial` helper
`f._unsafe_rec` for the compiled code of some recursive definitions `f`. `lean4export`
exports `partial` definitions, and nanoda refuses them (exit code 2, "unsafe and partial
definitions not supported"). The kernel forbids a safe declaration to use them, and the
program checks that none of the listed constants depends on one, so leaving them out
loses nothing that a theorem relies on.

`<deps-file>`: the dependency closure of the listed constants, as `lean4export` follows it
(the constants each one mentions, and the whole of each inductive block), one line per
constant as `plain<TAB>package`, where `package` is the first component of the module that
declares it (`Init`, `Lean`, `Mathlib`, `PearlDoCalculus`, ...). Every one of them must be
in the export (`export_coverage.py`).
-/
import Lean
open Lean

/-- Safe: not unsafe, and not a definition marked `partial`. -/
def isSafe : ConstantInfo → Bool
  | .defnInfo v => (v.safety matches .safe)
  | ci => !ci.isUnsafe

/-- The first component of the module that declares `n`. -/
def packageOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!.components.headD .anonymous).toString
  | none => "?"

def main (args : List String) : IO UInt32 := do
  let [modStr, out, depsOut] := args
    | IO.eprintln "usage: ExportNames <Module> <names-file> <deps-file>"; return 2
  let some mod := Syntax.decodeNameLit ("`" ++ modStr)
    | IO.eprintln s!"not a module name: {modStr}"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod}] {}
  let package := packageOf env
  let mut lines : Array String := #[]
  let mut roots : Array Name := #[]
  let mut unsafeN := 0
  let mut partialN := 0
  let mut bad := 0
  for (n, ci) in env.constants.map₁ do
    let some i := env.getModuleIdxFor? n | continue
    unless mod.isPrefixOf env.header.moduleNames[i.toNat]! do continue
    unless isSafe ci do
      if ci.isUnsafe then unsafeN := unsafeN + 1 else partialN := partialN + 1
      continue
    let esc := n.toString
    unless Syntax.decodeNameLit ("`" ++ esc) == some n do
      IO.eprintln s!"does not read back: {esc}"
      bad := bad + 1
    lines := lines.push s!"{esc}\t{n.toString (escape := false)}"
    roots := roots.push n
  -- the dependency closure, as lean4export follows it
  let mut seen : NameHashSet := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do stack := stack.push m
    match ci with
    | .inductInfo v =>
      for m in v.all ++ v.ctors do stack := stack.push m
      for m in v.all do stack := stack.push (mkRecName m)
    | .ctorInfo v => stack := stack.push v.induct
    | .recInfo v => for m in v.all do stack := stack.push m
    | _ => pure ()
  let mut deps : Array String := #[]
  let mut perPackage : Std.HashMap String Nat := {}
  for n in seen.toList do
    let some ci := env.find? n
      | IO.eprintln s!"dependency not in the environment: {n}"; bad := bad + 1; continue
    unless isSafe ci do
      IO.eprintln s!"a listed constant depends on a constant that is not safe: {n}"
      bad := bad + 1
    let p := package n
    deps := deps.push s!"{n.toString (escape := false)}\t{p}"
    perPackage := perPackage.insert p (perPackage.getD p 0 + 1)
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile out (String.intercalate "\n" sorted.toList ++ "\n")
  IO.FS.writeFile depsOut (String.intercalate "\n" (deps.qsort (· < ·)).toList ++ "\n")
  IO.println s!"module {mod}: {sorted.size} constants listed; left out: {unsafeN} unsafe, {partialN} partial"
  IO.println s!"import closure: {env.constants.map₁.size} constants; the listed ones depend on {seen.size} of them (themselves included)"
  let pk := perPackage.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"dependency closure by package: {pk.toList.map fun (p, k) => s!"{p} {k}"}"
  if bad > 0 then
    IO.eprintln s!"{bad} problems"
    return 1
  return 0
