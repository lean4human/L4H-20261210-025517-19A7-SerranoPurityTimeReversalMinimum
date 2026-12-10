-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Entanglement.PurityTimeReversalOverlapMinimum

open D5.S3.Quantum.Entanglement
open D5.S3.Quantum.FiniteDimensional
open D5.S3.Quantum.Information

theorem wishpool_solution : wishpool_target_prop := by
  intro N A hk hN
  have pauliY_eq (a b : Fin 2) :
      SerranoPurityMin.pauliY a b = (Complex.I • (qubitX * qubitZ)) a b := by
    fin_cases a <;> fin_cases b <;>
      simp [SerranoPurityMin.pauliY, qubitX, qubitZ, Matrix.mul_apply, Fin.sum_univ_two]
  have sigmaYTensor_eq :
      SerranoPurityMin.sigmaYTensor A = PurityTimeReversalOverlapMinimum.sigmaYTensor A := by
    ext x y
    simp only [SerranoPurityMin.sigmaYTensor, PurityTimeReversalOverlapMinimum.sigmaYTensor,
      Matrix.of_apply, pauliY_eq]
  have reducedState_eq (ψ : (Fin N → Fin 2) → ℂ) :
      SerranoPurityMin.reducedState A ψ = PurityTimeReversalOverlapMinimum.reducedState A ψ := by
    ext x y
    simp [SerranoPurityMin.reducedState, PurityTimeReversalOverlapMinimum.reducedState,
      PartialTraceMutualInformation.partialTraceRight, SerranoPurityMin.join,
      PurityTimeReversalOverlapMinimum.join]
  have purityPlusOverlap_eq (ψ : (Fin N → Fin 2) → ℂ) :
      SerranoPurityMin.purityPlusOverlap A ψ =
        PurityTimeReversalOverlapMinimum.purityPlusOverlap A ψ := by
    simp only [SerranoPurityMin.purityPlusOverlap, PurityTimeReversalOverlapMinimum.purityPlusOverlap,
      reducedState_eq, SerranoPurityMin.timeReversed,
      PurityTimeReversalOverlapMinimum.timeReversed, sigmaYTensor_eq]
  simpa only [purityPlusOverlap_eq, SerranoPurityMin.conjecturedMin,
    PurityTimeReversalOverlapMinimum.conjecturedMin] using
    PurityTimeReversalOverlapMinimum.result N A hk hN
