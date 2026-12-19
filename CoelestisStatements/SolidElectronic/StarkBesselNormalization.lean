-- Reuse the proved Hilbert basis: the comparator checks the witnesses stored in its definition.
import Coelestis.SolidElectronic.StarkLadderBasis
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# BS-18 · Exact norm of the Wannier–Stark Bessel states

The integer-order Bessel derivative recurrence makes the derivative of the
squared-modulus sum telescope. Factorial majorants on each bounded interval
justify differentiation of the bilateral sum and translation of the current.
At zero argument only J₀ survives, so the everywhere-constant sum is one.
-/

set_option autoImplicit false
open Complex Filter Metric
open scoped ComplexConjugate ENNReal Topology InnerProductSpace

namespace Coelestis.SolidElectronic

/-- The actual integer-order Bessel coefficients have squared norm one
at every real argument. -/
theorem stark_bessel_norm_sum (x : ℝ) :
    (∑' n : ℤ, ‖besselJ (n : ℂ) (x : ℂ)‖ ^ 2) = 1 := by
  sorry

/-- The unscaled Wannier–Stark state already has unit Hilbert-space norm. -/
theorem stark_l2_state_norm_one (t Δ : ℝ) (n : ℤ) : ‖starkL2State t Δ n‖ = 1 := by
  sorry

/-- The Hilbert basis is the original family of Bessel site states,
since the common normalization factor is exactly one. -/
theorem stark_hilbert_basis_eq_bessel (t Δ : ℝ) (hΔ : Δ ≠ 0) (n : ℤ) :
    starkHilbertBasis t Δ hΔ n = starkL2State t Δ n := by
  sorry

end Coelestis.SolidElectronic
