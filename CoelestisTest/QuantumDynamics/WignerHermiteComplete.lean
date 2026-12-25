import Coelestis.QuantumDynamics.WignerHermiteComplete

/-! Tests for `Coelestis.QuantumDynamics.WignerHermiteComplete` (QD-13). -/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory Polynomial QuantumMechanics.OneDimension

/-- Non-vacuity: an oscillator with `ξ = 1` exists, and the bridge applies to it. -/
example : ∃ Q : HarmonicOscillator, Q.ξ = 1 ∧ Q.eigenfunction 2 = hermiteFun 2 := by
  obtain ⟨Q, hξ⟩ := exists_oscillator_unit_length
  exact ⟨Q, hξ, eigenfunction_eq_hermiteFun Q hξ 2⟩

/-- Known answer: `H₂(1) = 4 - 2 = 2`, so `(√2)² He₂(√2) = 2`. -/
example : Real.sqrt 2 ^ 2 * aeval (Real.sqrt 2 * 1) (hermite 2) = 2 := by
  rw [← physHermite_eq_hermite]
  simp [physHermite_succ, map_ofNat]
  norm_num

/-- Known answer: the basis vector `b 0` is a.e. the Gaussian `π^{-1/4} e^{-x²/2}`. -/
example : ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)),
    (b 0 : ℝ → ℂ) =ᵐ[volume] fun x =>
      ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) * ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
  obtain ⟨b, hb⟩ := hermiteFun_hilbertBasis
  refine ⟨b, (hb 0).trans (Filter.Eventually.of_forall fun x => ?_)⟩
  simp [hermiteFun, hermiteNorm, hermiteC, hermite_zero]

end Coelestis.QuantumDynamics
