import Coelestis.CriticalPhenomena.OnsagerIsingLimit
import Coelestis.CriticalPhenomena.KramersWannier

/-!
# CP-05 · Critical dispersion and a witness for the spectral hypothesis

The Kramers–Wannier coupling gives zero dispersion at zero momentum and
`arcosh 3` at a half turn. Exponentiating the finite-width expression supplies a positive
sequence witnessing the algebraic spectral hypothesis.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open scoped BigOperators

example : onsagerDispersion criticalCoupling 0 = 0 :=
  (onsagerDispersion_zeroMomentum_eq_zero_iff criticalCoupling criticalCoupling_pos).mpr
    sinh_two_mul_criticalCoupling

example : onsagerDispersion criticalCoupling (1 / 2) = Real.arcosh 3 := by
  have hAngle : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  rw [onsagerDispersion, hAngle, Real.cos_pi, sinh_two_mul_criticalCoupling]
  norm_num

example : ∃ leading : ℕ → ℝ, (∀ n, 0 < leading n) ∧ (∀ n : ℕ,
    Real.log (leading n) = ((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * criticalCoupling)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
        onsagerDispersion criticalCoupling (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))) := by
  let logLeading (n : ℕ) : ℝ :=
    ((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * criticalCoupling)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
        onsagerDispersion criticalCoupling (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))
  exact ⟨fun n => Real.exp (logLeading n), fun n => Real.exp_pos _, fun n => Real.log_exp _⟩

end Coelestis.CriticalPhenomena
