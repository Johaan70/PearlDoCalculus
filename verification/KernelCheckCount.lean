/-
Counts the constants that `leanchecker --fresh PearlDoCalculus` replays
(`verification/kernel_check.sh --fresh`). It imports the root module as leanchecker does:
`importModules` at its default level `.private`, so private data and proof bodies are
loaded. It prints the number of constants, of theorems and of declared axioms, and the
number of constants that come from this library.
Run after a full `lake build`:  lake env lean --run verification/KernelCheckCount.lean
Output: verification/kernel_check_output.txt, part 3.
-/
import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `PearlDoCalculus}] {}
  let cs := env.constants.map₁
  let mut thms := 0
  let mut axs : Array Name := #[]
  let mut ours := 0
  for (n, ci) in cs do
    if ci matches .thmInfo _ then thms := thms + 1
    if ci matches .axiomInfo _ then axs := axs.push n
    if let some i := env.getModuleIdxFor? n then
      if (`PearlDoCalculus).isPrefixOf env.header.moduleNames[i.toNat]! then ours := ours + 1
  IO.println s!"constants: {cs.size}, theorems: {thms}, axioms: {axs.size} {axs}"
  IO.println s!"constants from PearlDoCalculus modules: {ours}"
  match cs[`Hedge.idCheck_iff]? with
  | some (.thmInfo t) =>
    let d := t.value.approxDepth
    IO.println s!"Hedge.idCheck_iff is a theorem; its proof term is loaded (approximate depth {d})"
  | some _ => IO.println "Hedge.idCheck_iff: not a theorem"
  | none => IO.println "Hedge.idCheck_iff: absent"
