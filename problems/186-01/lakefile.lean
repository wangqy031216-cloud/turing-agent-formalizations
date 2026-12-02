import Lake

open Lake DSL

package proof186 where
  version := v!"0.1.0"
  fixedToolchain := true
  moreLeanArgs := #["-j2"]
  packagesDir := ".lake/packages"
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
    "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib OAI where
  srcDir := "../../vendor/openai-math"
  globs := #[`OAI.Combinatorics.+]

lean_lib PaperContext
lean_lib ProofSteps

lean_lib FinalProof

@[default_target]
lean_lib Verification
