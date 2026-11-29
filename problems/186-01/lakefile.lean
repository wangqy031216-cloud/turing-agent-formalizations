import Lake

open Lake DSL

package proof186 where
  version := v!"0.1.0"
  fixedToolchain := true
  moreLeanArgs := #["-j2"]
  packagesDir := "../../.lake/packages"

require OAI from "../../vendor/openai-math"

lean_lib PaperContext
lean_lib ProofSteps

lean_lib FinalProof

@[default_target]
lean_lib Verification
