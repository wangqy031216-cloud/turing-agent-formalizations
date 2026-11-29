import Lake

open Lake DSL

package proof235 where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`maxRecDepth, 4096⟩]
  moreLeanArgs := #["-j2"]
  packagesDir := "../../.lake/packages"

require OAI from "../../vendor/openai-math"

lean_lib PaperContext
lean_lib ProofSteps

lean_lib FinalProof

@[default_target]
lean_lib Verification
