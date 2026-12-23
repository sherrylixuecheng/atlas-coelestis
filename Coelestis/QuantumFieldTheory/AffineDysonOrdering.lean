import Mathlib

/-!
# QF-04 · Second-order time ordering for an affine interaction

For a bounded interaction H(t) = A + t B in a complete real normed algebra,
the second Dyson coefficient over [0,1] has different weights for AB and BA.
The ordered coefficient differs from half the square of the integrated
interaction by (BA − AB)/12. This finite-time calculation does not construct
a relativistic scattering operator or renormalized Feynman rules.
-/
namespace Coelestis.QuantumFieldTheory

open scoped Interval
open intervalIntegral

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- The time integral of an affine interaction from zero. -/
theorem affine_interaction_integral (A B : E) (t : ℝ) :
    (∫ s in 0..t, A + s • B) = t • A + (t^2 / 2) • B := by
  -- Fundamental theorem of calculus with antiderivative `r • A + (r²/2) • B`.
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => r • A + (r^2 / 2) • B) (A + s • B) s := by
    intro s _
    have hlin := (hasDerivAt_id s).smul_const A
    have hquad := ((hasDerivAt_pow 2 s).div_const 2).smul_const B
    convert hlin.add hquad using 1
    · rfl
    · norm_num
  rw [integral_eq_sub_of_hasDerivAt hF (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- The second ordered coefficient for an affine interaction on the unit interval. -/
theorem affine_dyson_second (A B : E) :
    (∫ s in (0 : ℝ)..1, (A + s • B) * (∫ u in (0 : ℝ)..s, A + u • B)) =
      (1 / 2 : ℝ) • (A*A) + (1 / 6 : ℝ) • (A*B) +
      (1 / 3 : ℝ) • (B*A) + (1 / 8 : ℝ) • (B*B) := by
  -- Expand the integrand into four scalar-weighted products.
  have hinner : ∀ s : ℝ, (A + s • B) * (∫ u in (0 : ℝ)..s, A + u • B) =
      s • (A*A) + (s^2 / 2) • (A*B) + s^2 • (B*A) + (s^3 / 2) • (B*B) := by
    intro s
    rw [affine_interaction_integral]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  simp only [hinner]
  -- Integrate the polynomial weights by an explicit antiderivative.
  have hG : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun r : ℝ => (r^2 / 2) • (A*A) + (r^3 / 6) • (A*B) +
        (r^3 / 3) • (B*A) + (r^4 / 8) • (B*B))
      (s • (A*A) + (s^2 / 2) • (A*B) + s^2 • (B*A) + (s^3 / 2) • (B*B)) s := by
    intro s _
    have h2 := ((hasDerivAt_pow 2 s).div_const 2).smul_const (A*A)
    have h3a := ((hasDerivAt_pow 3 s).div_const 6).smul_const (A*B)
    have h3b := ((hasDerivAt_pow 3 s).div_const 3).smul_const (B*A)
    have h4 := ((hasDerivAt_pow 4 s).div_const 8).smul_const (B*B)
    convert ((h2.add h3a).add h3b).add h4 using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    module
  rw [integral_eq_sub_of_hasDerivAt hG (by apply Continuous.intervalIntegrable; fun_prop)]
  module

/-- The discrepancy from the unordered second coefficient is a commutator term. -/
theorem affine_dyson_commutator (A B : E) :
    (∫ s in (0 : ℝ)..1, (A + s • B) * (∫ u in (0 : ℝ)..s, A + u • B)) =
      (1 / 2 : ℝ) • ((A + (1 / 2 : ℝ) • B) * (A + (1 / 2 : ℝ) • B)) +
      (1 / 12 : ℝ) • (B*A - A*B) := by
  -- Square of the integrated interaction, kept in the noncommutative order.
  have hsq : (A + (1 / 2 : ℝ) • B) * (A + (1 / 2 : ℝ) • B) =
      A*A + (1 / 2 : ℝ) • (A*B) + (1 / 2 : ℝ) • (B*A) + (1 / 4 : ℝ) • (B*B) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [affine_dyson_second, hsq, smul_sub]
  module

end Coelestis.QuantumFieldTheory
