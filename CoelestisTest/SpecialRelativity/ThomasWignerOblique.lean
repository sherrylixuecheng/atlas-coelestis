import Coelestis.SpecialRelativity.ThomasWignerOblique

/-!
# Tests for SR-24 (extension of SR-11) · Thomas–Wigner rotation for oblique boosts

1. **The hypotheses can hold together** (the statements are not vacuous): `v₁ = 3/5`, `v₂ = 1/2`
   and `φ = 1` satisfy them, and the theorems then give a decomposition `R(θ) B(w)` with
   `|w| < 1`.
2. **Known answer, collinear boosts** (`φ = 0`): the rotation is the identity and the velocity
   is the collinear sum `(v₁ + v₂)/(1 + v₁v₂)` of SR-02.
3. **Known answer, perpendicular boosts** (`φ = π/2`, `v₁ = v₂ = 3/5`): the arctan argument is
   `1/9` and `cos (2 arctan (1/9)) = 40/41`, the value SR-11 gives for the same speeds.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity.ThomasWignerObliqueTest

open Coelestis.SpecialRelativity

private theorem threeFifths_abs_lt : |(3 / 5 : ℝ)| < 1 := by norm_num [abs_of_pos]

private theorem half_abs_lt : |(1 / 2 : ℝ)| < 1 := by norm_num [abs_of_pos]

/-- Test 1: the hypotheses hold together for `v₁ = 3/5`, `v₂ = 1/2`, `φ = 1`. -/
example : ∃ θ wx wy : ℝ, wx ^ 2 + wy ^ 2 < 1 ∧
    planeBoost (1 / 2 * Real.cos 1) (1 / 2 * Real.sin 1) * planeBoostX (3 / 5) =
      planeRotation θ * planeBoost wx wy :=
  ⟨_, _, _, (thomasWigner_oblique_velocity (φ := 1) threeFifths_abs_lt half_abs_lt).1,
    thomasWigner_oblique_decomposition threeFifths_abs_lt half_abs_lt⟩

/-- Test 2: collinear boosts compose to the boost with the relativistic velocity sum, with no
rotation. -/
example {v₁ v₂ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    planeBoost v₂ 0 * planeBoostX v₁ =
      planeRotation 0 * planeBoost ((v₁ + v₂) / (1 + v₁ * v₂)) 0 := by
  have h := thomasWigner_oblique_decomposition (φ := 0) hv₁ hv₂
  simpa using h

/-- Known answer: `γ(3/5) = 5/4`. -/
private theorem planeGamma_threeFifths' : planeGamma (3 / 5) 0 = 5 / 4 := by
  have hsq : Real.sqrt (16 / 25) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold planeGamma
  norm_num [hsq]

/-- Test 3a: for `v₁ = v₂ = 3/5` and `φ = π/2` the half-angle tangent is `1/9`. -/
example : planeGamma (3 / 5) 0 * planeGamma (3 / 5) 0 * (3 / 5) * (3 / 5) * Real.sin (Real.pi / 2) /
      (1 + planeGamma (3 / 5) 0 * planeGamma (3 / 5) 0 * (1 + 3 / 5 * (3 / 5) * Real.cos (Real.pi / 2)) +
        planeGamma (3 / 5) 0 + planeGamma (3 / 5) 0) = 1 / 9 := by
  rw [planeGamma_threeFifths', Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

/-- Test 3b: `cos (2 arctan (1/9)) = 40/41`, matching the SR-11 test value for `v₁ = v₂ = 3/5`. -/
example : Real.cos (2 * Real.arctan (1 / 9)) = 40 / 41 := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  norm_num

end Coelestis.SpecialRelativity.ThomasWignerObliqueTest
