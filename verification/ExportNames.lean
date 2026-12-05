/-
The list of declarations that the external kernel check exports (unit V1 of phase V,
`.github/workflows/external-kernel.yml`; `docs/results.md`, "External kernel check").

  lake env lean --run verification/ExportNames.lean <Module> <names-file>

Imports `<Module>` as `leanchecker --fresh` and `lean4export` do (`importModules` at its
default level, so private data and proof bodies are loaded). Writes to `<names-file>` one
line per constant declared in `<Module>` or in a module under it (`PearlDoCalculus` for the
whole library), private and auxiliary constants included, as `escaped<TAB>plain`:
* `escaped` is `Name.toString`, which `lean4export` reads back with `Syntax.decodeNameLit`;
  the program checks that it reads back to the same name;
* `plain` is the name with its components joined by dots and no escaping, as
  `verification/export_coverage.py` rebuilds names from the export.

Unsafe constants are left out and counted: `lean4export` does not export them by default,
and nanoda does not check them (the library declares none; Lean generates `_unsafe_rec`
helpers for compiled code). It prints the counts, and the number of constants of the
import closure that the listed ones depend on, which is what the export will contain.
-/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  let [modStr, out] := args
    | IO.eprintln "usage: ExportNames <Module> <names-file>"; return 2
  let some mod := Syntax.decodeNameLit ("`" ++ modStr)
    | IO.eprintln s!"not a module name: {modStr}"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod}] {}
  let mut lines : Array String := #[]
  let mut roots : Array Name := #[]
  let mut unsafeN := 0
  let mut bad := 0
  for (n, ci) in env.constants.map₁ do
    let some i := env.getModuleIdxFor? n | continue
    unless mod.isPrefixOf env.header.moduleNames[i.toNat]! do continue
    if ci.isUnsafe then
      unsafeN := unsafeN + 1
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
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile out (String.intercalate "\n" sorted.toList ++ "\n")
  IO.println s!"module {mod}: {sorted.size} constants listed, {unsafeN} unsafe left out"
  IO.println s!"import closure: {env.constants.map₁.size} constants; the listed ones depend on {seen.size} of them (themselves included)"
  if bad > 0 then
    IO.eprintln s!"{bad} names do not read back"
    return 1
  return 0
