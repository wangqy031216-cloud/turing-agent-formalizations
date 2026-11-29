import PaperContext
import OAI.Algebra.FormulaHitting.GeneratorBridge
import OAI.Algebra.FormulaHitting.Hitting
import OAI.Algebra.FormulaHitting.FormulaBridge

theorem ProofTarget_116.{u} :
OAI.NCHittingSpecification.CompleteTheorem.{u}
 := by
  intro n s hn hs
  apply OAI.NCHittingSpecification.completeClaim_of_hitting hn hs
  intro F _ _ f hsize hcoeff
  have hsize' : f.toImplementation.size ≤ s := by
    simpa [OAI.NCHittingSpecification.Formula.toImplementation_size] using hsize
  have hcoeff' : ∃ w, f.toImplementation.coeff w ≠ 0 := by
    rcases hcoeff with ⟨w, hw⟩
    exact ⟨w, by simpa [OAI.NCHittingSpecification.Formula.toImplementation_coeff] using hw⟩
  have hnonzero := OAI.NCHitting.universal_hitting n s hn hs F f.toImplementation hsize' hcoeff'
  convert hnonzero using 2
  · exact congrArg Fin (OAI.NCHittingSpecification.dimension_eq n s)
  · exact congrArg Fin (OAI.NCHittingSpecification.dimension_eq n s)
  rename_i e1
  cases e1
  simp only [OAI.NCHittingSpecification.Formula.toImplementation_eval, OAI.NCHittingSpecification.expectedEntry_eq]
  exact HEq.symm (heq_of_eq (OAI.NCHittingSpecification.Formula.toImplementation_eval f (fun i r q => ↑(OAI.NCHitting.generator n s i r q))))
  rfl
