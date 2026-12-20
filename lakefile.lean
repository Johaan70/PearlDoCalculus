import Lake
open Lake DSL

package «pearldocalculus» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

@[default_target]
lean_lib «PearlDoCalculus» where
  -- The library is the root module `PearlDoCalculus` and everything it imports, so a
  -- new file is built only once `PearlDoCalculus.lean` (or a module it imports) imports it.
  -- Every library file is a `module` (since v4.285), so that module files, such as
  -- Causalean's, can import the library: a module cannot import a non-module file.
  requiresModuleSystem := true

/-- The main results restated in one file, for a reviewer (`verification/Headline.lean`). It is
not part of the library: it imports it, and nothing imports it. It is a default target, so
`lake build` (and the gate) builds it too. -/
@[default_target]
lean_lib «Headline» where
  srcDir := "verification"
  -- not a `module`, like the other files in `verification/`
  allowNonModules := true
  -- a `sorry` here is an error, so it stops the build and the gate
  leanOptions := #[⟨`warningAsError, true⟩]

/-- The command-line front end of the ID and IDC checks (`Tool/IdCheck.lean`). It imports
nothing from the library: it writes a Lean file over the built library and runs `lean`.
It is a default target, so `lake build` (and the gate) compiles it too. -/
@[default_target]
lean_exe idcheck where
  root := `Tool.IdCheck
