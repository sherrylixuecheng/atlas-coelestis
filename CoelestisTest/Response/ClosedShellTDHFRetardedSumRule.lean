import Coelestis.Response.ClosedShellTDHFRetardedSumRule
import CoelestisTest.Response.ClosedShellTDHFRetardedLaplace

/-! # RS-09 · Gap-two oscillator measure

The stable unit-probe one-mode model has measure 2δ₂, first moment 4,
and the causal right slope 8. Both off-diagonal density entries and
both occupied spins are included in the response convention.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set WithLp Coelestis.Response
open scoped MatrixOrder ENNReal

namespace CoelestisTest.Response

open private A B b hS hP casidaScalar from CoelestisTest.Response.ClosedShellTDHFRetardedLaplace

example :
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix Unit Unit ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    let μ := rpaRetardedFrequencyMeasure ν d
    μ = (2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) ∧
      (∫ ω, ω ∂μ) = 4 ∧ HasDerivWithinAt (rpaCausalModalKernel ν d) 8 (Ici 0) 0 := by
  dsimp only
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix Unit Unit ℝ := hC.eigenvectorUnitary
  let ν (i : Unit) := Real.sqrt (hC.eigenvalues i)
  let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
  let μ := rpaRetardedFrequencyMeasure ν d
  change μ = (2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) ∧
    (∫ ω, ω ∂μ) = 4 ∧ HasDerivWithinAt (rpaCausalModalKernel ν d) 8 (Ici 0) 0
  have hSumRule := rpa_casida_retarded_sum_rule A B b hS hP
  dsimp only at hSumRule
  obtain ⟨_, _, _, hMoment, hWeight, _, _, _, hSlope⟩ := hSumRule
  have hQuad : b ⬝ᵥ ((A - B) *ᵥ b) = 2 := by
    norm_num [A, B, b, dotProduct, Matrix.mulVec_diagonal]
  let w : Unit → ℝ := ⇑(hC.eigenvectorBasis ())
  have hw : w ≠ 0 := (ofLp_eq_zero 2).ne.2 (hC.eigenvectorBasis.orthonormal.ne_zero ())
  have hMul : QM.ManyBody.casidaMatrix A B *ᵥ w = (4 : ℝ) • w := by
    rw [casidaScalar, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hEigen : hC.eigenvalues () = 4 := by
    have hEq := hC.mulVec_eigenvectorBasis ()
    change QM.ManyBody.casidaMatrix A B *ᵥ w = hC.eigenvalues () • w at hEq
    rw [hMul] at hEq
    exact (smul_left_injective ℝ hw hEq).symm
  have hν : ν () = 2 := by
    change Real.sqrt (hC.eigenvalues ()) = 2
    rw [hEigen]
    norm_num
  have hd : (d ()) ^ 2 = 2 := by
    change (4 * ∑ i, (d i) ^ 2) = 4 * (b ⬝ᵥ ((A - B) *ᵥ b)) at hWeight
    rw [Fintype.sum_unique, hQuad] at hWeight
    linarith
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i : Unit, ENNReal.ofReal (2 * (d i) ^ 2 / ν i) • Measure.dirac (ν i)) = _
    rw [Fintype.sum_unique, hd, hν]
    norm_num
  · change (∫ ω, ω ∂μ) = (4 * (b ⬝ᵥ ((A - B) *ᵥ b))) / 2 at hMoment
    norm_num [hQuad] at hMoment ⊢
    exact hMoment
  · change HasDerivWithinAt (rpaCausalModalKernel ν d)
      (4 * (b ⬝ᵥ ((A - B) *ᵥ b))) (Ici 0) 0 at hSlope
    norm_num [hQuad] at hSlope ⊢
    exact hSlope

end CoelestisTest.Response
