import Coelestis.Spectroscopy.KuboRandomPhase

/-! SP-13 · A zero observation window and a unit covariance calculation. -/
open MeasureTheory Set
set_option autoImplicit false
namespace Coelestis.Spectroscopy

example {Ξ : Type*} (X : Ξ → ℝ → ℝ) (ξ : Ξ) : kuboRandomPhase X 0 ξ = 0 := by
  simp [kuboRandomPhase]

example : (∫ u in Icc (0 : ℝ) 1, ∫ v in Icc (0 : ℝ) 1, Real.exp (-|v - u|)) =
    2 * Real.exp (-1) := by
  simpa using kubo_covariance_rectangle 1
    (τ := 1) (t := 1) zero_lt_one zero_le_one

end Coelestis.Spectroscopy
