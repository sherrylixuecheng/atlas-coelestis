import Mathlib

/-!
# QF-33 · Covariance and Ward variation for a finite inverse kernel

If a finite propagator transforms by conjugation under local gauge change,
its two-sided inverse transforms by the same conjugation by uniqueness.
The statement applies to supplied interacting kernels with exact gauge
covariance. The derivative form follows from the product rule. No
construction of the interacting measure or continuum removal is used.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Gauge covariance passes to the inverse in any group of invertible operators. -/
theorem ward_inverse_gauge_covariance {G : Type*} [Group G] (U S T : G)
    (h : T = U * S * U⁻¹) : T⁻¹ = U * S⁻¹ * U⁻¹ := by
  subst T
  group

/-- Differentiating inverse covariance at the identity produces a commutator. -/
theorem ward_inverse_group_variation {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (U V : ℝ → A) (B X : A) (hU : HasDerivAt U X 0)
    (hV : HasDerivAt V (-X) 0) (hU₀ : U 0 = 1) (hV₀ : V 0 = 1) :
    HasDerivAt (fun t => U t * B * V t) (X * B - B * X) 0 := by
  simpa [Pi.mul_def,hU₀, hV₀, sub_eq_add_neg, add_comm] using (hU.mul_const B).mul hV

end Coelestis.QuantumFieldTheory
