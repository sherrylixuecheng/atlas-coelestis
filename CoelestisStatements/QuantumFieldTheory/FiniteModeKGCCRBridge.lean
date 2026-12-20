import Coelestis.QuantumFieldTheory.FiniteModeKGOperator
import Coelestis.QuantumFieldTheory.FiniteModeCCRAssembly

/-!
# QF-01 · finite-mode KG to CCR bridge

Statement mirror for the finite-mode source and Green-identity layer.  The
scope is the finite truncation only and does not assert continuum
microcausality.  Human references: Wightman, Streater--Wightman, and Haag.
-/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

theorem finiteKGOperatorKernel_operator_identity {n : ℕ}
    (ω : ℝ) (m : Fin n → DiscreteKGMode) (w : Fin n → ℝ)
    (hω : ∀ i, (m i).omega = ω) (t s : ℤ) :
    discreteKG ω (fun r => finiteKGOperatorKernel m w r s) t =
      ∑ i, w i * discreteKG (m i).omega (fun r => (m i).value (r - s)) t := by
  sorry

theorem finiteKGOperatorKernel_solves_left_zero {n : ℕ}
    (ω : ℝ) (m : Fin n → DiscreteKGMode) (w : Fin n → ℝ)
    (hω : ∀ i, (m i).omega = ω) (t s : ℤ) :
    discreteKG ω (fun r => finiteKGOperatorKernel m w r s) t = 0 := by
  sorry

theorem finiteKGOperatorKernel_equal_time_of_odd {n : ℕ}
    (m : Fin n → DiscreteKGMode) (w : Fin n → ℝ)
    (hodd : ∀ i r, (m i).value (-r) = -(m i).value r) (t : ℤ) :
    finiteKGOperatorKernel m w t t = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
