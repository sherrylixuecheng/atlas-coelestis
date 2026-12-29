import Coelestis.GeneralRelativity.GravitationalRedshiftShapiro

/-!
# Tests for GR-20 · Gravitational redshift and the Shapiro time delay

1. **The hypotheses can hold together** (GR-20.1): in flat `1 + 1` spacetime (`g_tt = −1`,
   `q(v, v) = v²`) the light ray `t = s`, `x = s` is a future-directed null curve; its travel
   time is `1`.
2. **Known answer** (GR-20.2): `g_tt(e) = −1`, `g_tt(r) = −4`, crests one unit apart at the
   emitter and a constant travel time `3`; the receiver sees them `2` proper units apart, and
   `1/(1 · √(1/4)) = 2`.
3. **Known answer** (GR-20.3/20.4): `M = 1`, `rE = 4`, `rR = 8` gives ratio `√(2/3) < 1`.
4. **Known answer** (GR-20.5): for `M = 0` the light-cone speed is exactly `1`.
5. **Known answer** (GR-20.6): `b = 1`, `x₁ = 0`, `x₂ = 3/4` gives one-way time `3/4 + 2M ln 2`;
   for `M = 0` the travel time is the flat length `x₁ + x₂`.
6. **The hypotheses can hold together** (GR-20.7): `M = 1`, `b = 1`, `r₁ = r₂ = 2`.
-/

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-- Test 1: flat-space light ray as a witness for GR-20.1. -/
private theorem flat_null_travelTime :
    (fun s : ℝ => s) 1 - (fun s : ℝ => s) 0 =
      ∫ s in (0 : ℝ)..1,
        √((fun _ (v : ℝ) => v ^ 2) ((fun s : ℝ => s) s) ((fun _ => (1 : ℝ)) s) /
          -(fun _ : ℝ => (-1 : ℝ)) ((fun s : ℝ => s) s)) :=
  static_null_travelTime (fun _ : ℝ => (-1 : ℝ)) (fun _ v => v ^ 2) (fun s => s) (fun _ => 1)
    (fun s => s) (fun _ => 1) (fun _ _ => by norm_num) (fun s _ => hasDerivAt_id' s)
    intervalIntegrable_const (fun _ _ => by norm_num) (fun _ _ => zero_le_one)

/-- Test 1: the travel time is `1`. -/
example : ∫ _ in (0 : ℝ)..1, √(((1 : ℝ) ^ 2) / -(-1 : ℝ)) = 1 := by norm_num

private theorem sqrt_four : √(-(-4 : ℝ)) = 2 := by
  rw [neg_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Test 2: the emitter hypothesis holds for crests at `t = k` when `g_tt(e) = −1`, `νE = 1`. -/
private theorem emit_witness (k : ℕ) :
    staticProperTime (-1) ((k + 1 : ℕ) : ℝ) - staticProperTime (-1) (k : ℝ) = 1 / 1 := by
  simp [staticProperTime]

/-- Test 2: direct computation of the receiver spacing is `2`. -/
private theorem receiver_spacing (k : ℕ) :
    staticProperTime (-4) (((k + 1 : ℕ) : ℝ) + 3) - staticProperTime (-4) ((k : ℝ) + 3) = 2 := by
  simp only [staticProperTime, sqrt_four]
  push_cast; ring

/-- Test 2: GR-20.2 gives the same value. -/
private theorem receiver_spacing_formula (k : ℕ) :
    staticProperTime (-4) (((k + 1 : ℕ) : ℝ) + 3) - staticProperTime (-4) ((k : ℝ) + 3) =
      1 / (1 * √((-1) / (-4) : ℝ)) :=
  static_redshift (-1) (-4) 1 3 (fun k => (k : ℝ)) (fun k => (k : ℝ) + 3) (by norm_num)
    (by norm_num) one_pos emit_witness (fun _ => rfl) k

/-- Test 2: `1/(1 · √(1/4)) = 2`. -/
example : (1 : ℝ) / (1 * √((-1) / (-4) : ℝ)) = 2 := by
  rw [show ((-1) / (-4) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Test 3: the Schwarzschild ratio for `M = 1`, `rE = 4`, `rR = 8` is `√(2/3)`. -/
example : ((1 : ℝ) - 2 * 1 / 4) / (1 - 2 * 1 / 8) = 2 / 3 := by norm_num

/-- Test 3: and it is below `1`. -/
example : √(((1 : ℝ) - 2 * 1 / 4) / (1 - 2 * 1 / 8)) < 1 :=
  schwarzschild_redshift_lt_one 1 4 8 one_pos (by norm_num) (by norm_num)

/-- Test 4: no mass, no correction. -/
example : √((1 + 2 * (0 : ℝ) / 5) / (1 - 2 * 0 / 5)) - (1 + 2 * 0 / 5) = 0 := by norm_num

/-- Test 4: GR-20.5 is applicable at `M = 1`, `r = 4`. -/
example : √((1 + 2 * (1 : ℝ) / 4) / (1 - 2 * 1 / 4)) - (1 + 2 * 1 / 4) ≤ 8 * 1 ^ 2 / 4 ^ 2 :=
  (weakField_lightCone_firstOrder 1 4 zero_le_one (by norm_num) (by norm_num)).2

/-- Test 5: one-way time for `b = 1`, `x₁ = 0`, `x₂ = 3/4` is `3/4 + 2M ln 2`. -/
private theorem shapiroOneWay_example (M : ℝ) :
    shapiroOneWay M 1 0 (3 / 4) = 3 / 4 + 2 * M * Real.log 2 := by
  rw [shapiroOneWay_eq M 1 0 (3 / 4) one_pos]
  have h : √((3 / 4 : ℝ) ^ 2 + 1 ^ 2) = 5 / 4 := by
    rw [show ((3 / 4 : ℝ) ^ 2 + 1 ^ 2) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  norm_num

/-- Test 5: without mass the travel time is the flat length. -/
example (b x₁ x₂ : ℝ) (hb : 0 < b) : shapiroOneWay 0 b x₁ x₂ = x₁ + x₂ := by
  rw [shapiroOneWay_eq 0 b x₁ x₂ hb]; ring

/-- Test 6: GR-20.7 instantiated at `M = 1`, `b = 1`, `r₁ = r₂ = 2`. -/
example : |shapiroExcess 1 1 (√(2 ^ 2 - 1 ^ 2)) (√(2 ^ 2 - 1 ^ 2)) -
    4 * 1 * Real.log (4 * 2 * 2 / 1 ^ 2)| ≤ 4 * 1 * (1 ^ 2 / 2 ^ 2 + 1 ^ 2 / 2 ^ 2) :=
  shapiro_delay 1 1 2 2 zero_le_one one_pos (by norm_num) (by norm_num)

-- ==== appended: R-GR09-GR20-NE07 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### Tests for GR-20.8–GR-20.13 (Schwarzschild in isotropic coordinates)

8. **Known answers** (GR-20.8): at `M = 2`, `ρ = 1` (`M/(2ρ) = 1`, the horizon) the areal radius
   is `4 = 2M` and the lapse is `0`; for `M = 0` everything is flat.
9. **The hypotheses can hold together** (GR-20.9–GR-20.12): `M = 1`, `ρ = b = r₁ = r₂ = 4`
   satisfies `0 ≤ M`, `4M ≤ b ≤ r₁, r₂`; the light-cone speed there is `(9/8)³/(7/8) = 729/448`,
   within `3/16` of `1 + 2M/ρ = 3/2`.
10. **Known answer** (GR-20.13): for `M = 0`, the ray `t = s`, `x = s`, `y = 1` is null and takes
   coordinate time `1 = shapiroOneWayIsotropic 0 1 0 1`.
Written by Claude Opus 5.5 medium.
-/

/-- Test 8: the isotropic horizon `ρ = M/2` maps to `r = 2M`, where the lapse vanishes. -/
example : isotropicArealRadius 2 1 = 4 ∧ isotropicLapse 2 1 = 0 := by
  norm_num [isotropicArealRadius, isotropicLapse]

/-- Test 9a: the light-cone speed at `M = 1`, `ρ = 4` and its first-order bound. -/
example : isotropicSpeed 1 4 = 729 / 448 ∧ isotropicSpeed 1 4 - (1 + 2 * 1 / 4) ≤ 3 * 1 ^ 2 / 4 ^ 2 := by
  obtain ⟨h1, -, h3⟩ := isotropicSpeed_firstOrder 1 4 zero_le_one (by norm_num) (by norm_num)
  refine ⟨?_, h3⟩
  rw [h1]
  norm_num

/-- Test 9b: the Shapiro bound applies at `M = 1`, `b = r₁ = r₂ = 4`. -/
example : |shapiroExcessIsotropic 1 4 (√(4 ^ 2 - 4 ^ 2)) (√(4 ^ 2 - 4 ^ 2)) -
      4 * 1 * Real.log (4 * 4 * 4 / 4 ^ 2)| ≤
    4 * 1 * (4 ^ 2 / 4 ^ 2 + 4 ^ 2 / 4 ^ 2) + 6 * Real.pi * 1 ^ 2 / 4 :=
  shapiro_delay_schwarzschild 1 4 4 4 zero_le_one (by norm_num) (by norm_num) le_rfl le_rfl

/-- Test 8b: for `M = 0` the isotropic travel time is the flat one. -/
example (b x₁ x₂ : ℝ) : shapiroOneWayIsotropic 0 b x₁ x₂ = x₁ + x₂ := by
  simp [shapiroOneWayIsotropic, isotropicSpeed, isotropicConformal, isotropicLapse, add_comm]

/-- Test 10: a flat null ray along the line `y = 1` and its travel time via GR-20.13. -/
example : (fun s : ℝ => s) 1 - (fun s : ℝ => s) 0 = shapiroOneWayIsotropic 0 1 0 1 :=
  isotropic_null_travelTime 0 1 0 1 le_rfl one_pos (by norm_num) (fun s => s) (fun _ => 1)
    (fun s _ => hasDerivAt_id' s) intervalIntegrable_const
    (fun s _ => by simp [isotropicLapse, isotropicConformal]) (fun _ _ => zero_le_one)
    (by norm_num)

end Coelestis.GeneralRelativity.Test
