import Coelestis.AMOPhysics.HeliumElectronRepulsion

/-!
# Tests for AM-56 · Newton's shell theorem and the helium electron repulsion

1. **Non-vacuity**: the angular identity's hypotheses `s ≥ 0`, `r > 0`, `s ≠ r` hold at
   `(s, r) = (0, 1)` and `(1, 2)`; the 1s theorems need only `ζ > 0` (`ζ = 1`, `ζ = 27/16`).
2. **Known answer (angular, centre)**: at `s = 0` the polar-angle integral is `∫₀^π sin θ dθ = 2`.
3. **Known answer (angular, off centre)**: `s = 1`, `r = 2` gives `2 / max 1 2 = 1`.
4. **Known answer (shell theorem at the origin)**: at `x = 0` the theorem gives
   `∫ f(|y|)/|y| dy = 4π ∫₀^∞ r f(r) dr`, the radial formula for `⟨1/r⟩`.
5. **Known answer (hydrogen-like repulsion)**: for `ζ = 1` the repulsion is `5/8` Hartree.
6. **Known answer (helium)**: for `Z = 2`, `ζ = 27/16` the derived trial energy is `−729/256`.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.AM56RepulsionTest

open MeasureTheory Set Real
open scoped ENNReal

/-- Test 2: the centre case of the angular integral. -/
example : ∫ θ in (0 : ℝ)..π, sin θ / √((0 : ℝ) ^ 2 - 2 * 0 * (1 * cos θ) + 1 ^ 2) = 2 := by
  rw [coulomb_angular_average 0 1 le_rfl one_pos (by norm_num)]
  norm_num

/-- Test 3: an off-centre point inside the shell. -/
example : ∫ θ in (0 : ℝ)..π, sin θ / √((1 : ℝ) ^ 2 - 2 * 1 * (2 * cos θ) + 2 ^ 2) = 1 := by
  rw [coulomb_angular_average 1 2 zero_le_one two_pos (by norm_num)]
  norm_num

/-- Test 4: at the origin the shell theorem is the radial formula for `∫ f(|y|)/|y|`. -/
example (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ r, 0 ≤ f r) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f ‖y‖ / ‖y‖) =
      ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * f r) := by
  have h := newton_shell_theorem f hf hf0 0
  simp only [zero_sub, norm_neg, norm_zero] at h
  rw [h]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  rw [max_eq_right hr0.le]
  congr 1
  field_simp

/-- Test 5: the repulsion of two hydrogen 1s electrons is `5/8` Hartree. -/
example : ∫ x, ∫ y, hydrogenic1s 1 x ^ 2 * hydrogenic1s 1 y ^ 2 / ‖x - y‖ = 5 / 8 := by
  rw [helium_electron_repulsion 1 one_pos]
  norm_num

/-- Test 6: helium at the optimal charge, every term derived. -/
example : 2 * (1 / 2 * ∫ x, ‖fderiv ℝ (hydrogenic1s (27 / 16)) x‖ ^ 2) +
    2 * (∫ x, hydrogenic1s (27 / 16) x ^ 2 * (-2 / ‖x‖)) +
    (∫ x, ∫ y, hydrogenic1s (27 / 16) x ^ 2 * hydrogenic1s (27 / 16) y ^ 2 / ‖x - y‖) =
      -(729 / 256) := by
  rw [helium_trial_energy_derived 2 (27 / 16) (by norm_num)]
  exact helium_effective_charge.1

end Coelestis.AMOPhysics.AM56RepulsionTest
