import Coelestis.ClassicalMechanics.KAMWeightedFourierInverse

/-!
CM-14 test for unit divisor and zero forcing.
-/

set_option autoImplicit false

open Coelestis.ClassicalMechanics

example : (2 : ℝ) ^ (1 : ℝ) ≤ Real.exp (1 * (Real.log (1 / 1) - 1) + 1 * 2) :=
  kam_polynomial_width_loss 2 1 1 (by norm_num) (by norm_num) (by norm_num)

namespace Coelestis.ClassicalMechanics

example : ∃ u : ℕ → ℂ, (∀ j, u j * Complex.I = 0) ∧ Summable (fun j => ‖u j‖) := by
  have h := kam_weighted_fourier_right_inverse
    (n := 1) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num [kamLatticeWeight, kamFrequencyDivisor])
    (by simp)
  obtain ⟨u, hEq, hSum, _⟩ := h
  exact ⟨u, by simpa [kamFrequencyDivisor] using hEq, by simpa using hSum⟩

end Coelestis.ClassicalMechanics
