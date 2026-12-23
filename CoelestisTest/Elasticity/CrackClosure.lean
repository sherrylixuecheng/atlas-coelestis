import Coelestis.Elasticity.CrackClosure

/-!
# Tests for EA-15 · Irwin: `G = K² / E'` by crack closure

1. **The hypotheses can hold together**: `Δa = 1 > 0` satisfies the only hypothesis.
2. **Known answer (fields)**: at `r = 1 / (2π)` the stress is `σ_yy = K / √1 = K`; at `r = 2π` the
   opening with `K = 1`, `E' = 8` is `Δu_y = (8 / 8) √1 = 1`.
3. **Known answer (modulus)**: `E = 200`, `ν = 1/2` gives `E' = 200` in plane stress and
   `E' = 200 / (3/4) = 800/3` in plane strain.
4. **Known answer (integral)**: `∫₀² √((2 − x)/x) dx = π`.
5. **Known answer (closure)**: `K = 2`, `E' = 4` gives `G = 1` for `Δa = 1`; plane strain with
   `K = 1`, `E = 3`, `ν = 1/2` gives `G = (3/4)/3 = 1/4`.
-/

namespace Coelestis.Elasticity.Test

open Real Coelestis.Elasticity

/-- Test 1: the hypothesis `0 < Δa` of `crackClosureRate_eq` holds for `Δa = 1`. -/
example : (0 : ℝ) < 1 := one_pos

/-- Test 2: the near-tip stress at `r = 1/(2π)` equals `K`. -/
example (K : ℝ) : modeIStress K (1 / (2 * π)) = K := by
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [modeIStress, mul_one_div_cancel hπ, sqrt_one, div_one]

/-- Test 2: the crack opening at `r = 2π` with `K = 1`, `E' = 8` equals `1`. -/
example : modeIOpening 1 8 (2 * π) = 1 := by
  simp [modeIOpening]

/-- Test 3: effective moduli for `E = 200`, `ν = 1/2`. -/
example : irwinModulus 200 (1 / 2) .planeStress = 200 ∧
    irwinModulus 200 (1 / 2) .planeStrain = 800 / 3 := by
  constructor <;> norm_num [irwinModulus]

/-- Test 4: `∫₀² √((2 − x)/x) dx = π`. -/
example : ∫ x in (0 : ℝ)..2, √((2 - x) / x) = π := by
  rw [integral_sqrt_sub_div_self two_pos]; ring

/-- Test 5: `K = 2`, `E' = 4`, `Δa = 1` gives `G = 1`. -/
example : crackClosureRate 2 4 1 = 1 := by
  rw [crackClosureRate_eq one_pos]; norm_num

/-- Test 5: plane strain `K = 1`, `E = 3`, `ν = 1/2`, `Δa = 1/10` gives `G = 1/4`. -/
example : crackClosureRate 1 (irwinModulus 3 (1 / 2) .planeStrain) (1 / 10) = 1 / 4 := by
  rw [crackClosureRate_planeStrain (by norm_num)]; norm_num

section Westergaard

/-!
## EA-15.6–EA-15.10 · Westergaard crack: tests

Non-vacuity: with crack half-length `a = 1` the hypothesis `0 < a` holds, and each of the three
"off the crack" cases (`z = i`, `z = 2`, `z = −2`) is inhabited, so the holomorphy results apply on
both sides of the overlapping cuts; `x = 0` lies on the open crack and `x = 2` ahead of the tip.
Known answers (branch `√(z − 1) √(z + 1)`): the root is `√3` at `z = 2`, `i` at the crack centre
`z = 0` (upper-side value), and squares to `−2` at `z = i`; `Z(2) = 2σ/√3` and `K_I = σ √π` for
`a = 1`.
-/

open Complex Filter Topology

/-- Non-vacuity: `Z` is holomorphic at `i` (above the crack), at `2` (right of the right tip) and
at `−2` (left of the left tip, on the overlap of the two principal cuts). -/
example (σ : ℝ) :
    DifferentiableAt ℂ (westergaardZ σ 1) I ∧ DifferentiableAt ℂ (westergaardZ σ 1) (2 : ℝ) ∧
      DifferentiableAt ℂ (westergaardZ σ 1) (-2 : ℝ) :=
  ⟨westergaardZ_differentiableAt σ one_pos (Or.inl (by simp)),
    westergaardZ_differentiableAt σ one_pos (Or.inr (Or.inl (by norm_num))),
    westergaardZ_differentiableAt σ one_pos (Or.inr (Or.inr (by norm_num)))⟩

/-- Non-vacuity of the crack-face, far-field and stress-intensity results for `a = 1`. -/
example (σ : ℝ) :
    (westergaardZ σ 1 (0 : ℝ)).re = 0 ∧
      Tendsto (fun x : ℝ => (westergaardZ σ 1 x).re) atTop (𝓝 σ) ∧
      Tendsto (fun x : ℝ => √(2 * Real.pi * (x - 1)) * (westergaardZ σ 1 x).re) (𝓝[>] 1)
        (𝓝 (σ * √(Real.pi * 1))) :=
  ⟨westergaard_crack_faces σ (by norm_num) (by norm_num), westergaard_farField σ one_pos,
    westergaard_stressIntensity σ one_pos⟩

/-- Known answer: ahead of the tip, `√(2 − 1) √(2 + 1) = √3`. -/
example : westergaardRoot 1 (2 : ℝ) = (√3 : ℂ) := by
  rw [westergaardRoot_ahead one_pos (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Known answer: at the crack centre the branch takes the upper-side value `i`. -/
example : westergaardRoot 1 (0 : ℝ) = I := by
  rw [westergaardRoot_crack (by norm_num : -(1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-- Known answer: `(√(z² − 1))² = −2` at `z = i`. -/
example : (westergaardRoot 1 I) ^ 2 = -2 := by
  rw [westergaardRoot_sq]
  norm_num

/-- Known answer: `Z(2) = 2σ / √3` for `a = 1`. -/
example (σ : ℝ) : westergaardZ σ 1 (2 : ℝ) = ((σ * 2 / √3 : ℝ) : ℂ) := by
  rw [westergaardZ_ahead σ one_pos (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Known answer: for `a = 1` the stress intensity factor is `σ √π`. -/
example (σ : ℝ) :
    Tendsto (fun x : ℝ => √(2 * Real.pi * (x - 1)) * (westergaardZ σ 1 x).re) (𝓝[>] 1)
      (𝓝 (σ * √Real.pi)) := by
  simpa using westergaard_stressIntensity σ one_pos

end Westergaard

end Coelestis.Elasticity.Test
