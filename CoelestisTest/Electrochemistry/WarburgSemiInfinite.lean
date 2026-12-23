import Coelestis.Electrochemistry.WarburgSemiInfinite

/-!
# Warburg impedance: tests

Non-vacuity: `D = 1`, `ω = 2` satisfy the hypotheses; the Warburg profile with surface flux
`j̃ = 1` then satisfies the diffusion equation, the flux condition and the boundedness bound
together (so it lies in the uniqueness class of `warburg_unique`).
Known answers: at `D = 1`, `ω = 2` the decay constant is `k = 1 + i` (since `√(2/2) = 1`), the
dispersion relation reads `k² = 2i`, and the concentration impedance is `1/(D k) = (1 − i)/2`.
-/

set_option autoImplicit false

namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Complex

/-- Non-vacuity: the profile at `D = 1`, `ω = 2`, `j̃ = 1` meets every condition at once. -/
example :
    (∀ x : ℝ, I * (2 : ℝ) * warburgProfile 1 2 1 x =
        (1 : ℝ) * deriv (deriv (warburgProfile 1 2 1)) x) ∧
      -((1 : ℝ) : ℂ) * deriv (warburgProfile 1 2 1) 0 = 1 ∧
      ∀ x : ℝ, 0 ≤ x →
        ‖warburgProfile 1 2 1 x‖ ≤ ‖(1 : ℂ) / (((1 : ℝ) : ℂ) * warburgK 1 2)‖ :=
  ⟨fun x => warburg_profile_diffusion one_pos two_pos 1 x,
    warburg_profile_flux one_pos two_pos 1,
    warburg_profile_bounded one_pos two_pos 1⟩

/-- Known answer: `k = 1 + i` at `D = 1`, `ω = 2`. -/
example : warburgK 1 2 = 1 + I := by
  have h : Real.sqrt (2 / (2 * 1)) = 1 := by norm_num
  simp [warburgK, h]

/-- Known answer: `k² = 2i` at `D = 1`, `ω = 2`, from the dispersion relation. -/
example : warburgK 1 2 ^ 2 = 2 * I := by
  have h := warburgK_sq (D := 1) (ω := 2) one_pos two_pos
  push_cast at h
  linear_combination h

/-- Known answer: the concentration impedance at `D = 1`, `ω = 2` is `(1 − i)/2`. -/
example : 1 / (((1 : ℝ) : ℂ) * warburgK 1 2) = (1 - I) / 2 := by
  rw [warburg_impedance one_pos two_pos]
  have h : Real.sqrt (2 * 1 * 2) = 2 := by
    rw [show (2 : ℝ) * 1 * 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h]
  push_cast
  ring

end CoelestisTest.Electrochemistry
