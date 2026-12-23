import Coelestis.SpecialRelativity.ThomasWigner

/-!
# Tests for SR-11 · Thomas–Wigner rotation from two perpendicular boosts

1. **The hypotheses can hold together** (the statements are not vacuous): `v₁ = v₂ = 3/5` are
   speeds below light, and a decomposition `B(v₂ŷ) B(v₁x̂) = R(θ) B(w)` with `|w| < 1` exists for
   them, so the hypotheses of SR-11.2 and SR-11.3 are satisfiable.
2. **Known answers**: `γ(3/5) = 5/4`; the composite velocity is `w = (3/5, 12/25)` with
   `γ_w = 25/16 = γ₁γ₂`; the Thomas–Wigner angle has `cos θ = 40/41` and `sin θ = 9/41` (a
   Pythagorean triple, `40² + 9² = 41²`); the boost at rest and the rotation by `0` are the identity.
3. For these speeds the rotation is not the identity (SR-11.3), while for `v₂ = 0` it is.
-/

namespace Coelestis.SpecialRelativity.Test

open Coelestis.SpecialRelativity

private theorem threeFifths_lt : |(3 / 5 : ℝ)| < 1 := by norm_num [abs_of_pos]

private theorem zeroSpeed_lt : |(0 : ℝ)| < 1 := by norm_num

/-- Known answer: `γ(3/5) = 5/4` along either axis. -/
private theorem planeGamma_threeFifths : planeGamma (3 / 5) 0 = 5 / 4 ∧ planeGamma 0 (3 / 5) = 5 / 4 := by
  have hsq : Real.sqrt (16 / 25) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor <;> (unfold planeGamma; norm_num [hsq])

/-- Known answer: the Lorentz factor of the composite velocity `(3/5, 12/25)` is `25/16 = γ₁ γ₂`. -/
example : planeGamma (3 / 5) (12 / 25) = 25 / 16 := by
  have hsq : Real.sqrt (256 / 625) = 16 / 25 := by
    rw [show (256 / 625 : ℝ) = (16 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold planeGamma; norm_num [hsq]

/-- The composite velocity from SR-11 is `(3/5, 12/25)`, consistent with the value above. -/
example : (3 / 5 : ℝ) / planeGamma (3 / 5) 0 = 12 / 25 := by
  rw [planeGamma_threeFifths.1]; norm_num

/-- Test 1: the hypotheses of SR-11.2 and SR-11.3 hold together for `v₁ = v₂ = 3/5`. -/
example : ∃ θ wx wy : ℝ, wx ^ 2 + wy ^ 2 < 1 ∧
    planeBoostY (3 / 5) * planeBoostX (3 / 5) = planeRotation θ * planeBoost wx wy := by
  obtain ⟨θ, -, -, h⟩ := thomasWigner_decomposition threeFifths_lt threeFifths_lt
  exact ⟨θ, _, _, (thomasWigner_composite_velocity threeFifths_lt threeFifths_lt).1, h⟩

/-- Known answer: for `v₁ = v₂ = 3/5` the Thomas–Wigner angle has `cos θ = 40/41`,
`sin θ = 9/41`. -/
example : ∃ θ : ℝ, Real.cos θ = 40 / 41 ∧ Real.sin θ = 9 / 41 ∧
    planeBoostY (3 / 5) * planeBoostX (3 / 5) = planeRotation θ * planeBoost (3 / 5) (12 / 25) := by
  obtain ⟨θ, hcos, hsin, h⟩ := thomasWigner_decomposition threeFifths_lt threeFifths_lt
  obtain ⟨hx, hy⟩ := planeGamma_threeFifths
  rw [hx, hy] at hcos hsin
  rw [hx] at h
  refine ⟨θ, by rw [hcos]; norm_num, by rw [hsin]; norm_num, by convert h using 3; norm_num⟩

/-- Known answer: the boost at rest is the identity. -/
example : planeBoost 0 0 = 1 := by
  have hg : planeGamma 0 0 = 1 := by simp [planeGamma]
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeBoost, hg]

/-- Known answer: the rotation by `0` is the identity. -/
example : planeRotation 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeRotation]

/-- Test 3: for `v₁ = v₂ = 3/5` the rotation in any decomposition is not the identity. -/
example {θ wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 < 1)
    (h : planeBoostY (3 / 5) * planeBoostX (3 / 5) = planeRotation θ * planeBoost wx wy) :
    planeRotation θ ≠ 1 := by
  rw [Ne, thomasWigner_rotation_eq_one_iff threeFifths_lt threeFifths_lt hw h]; norm_num

/-- Test 3: when the second boost is trivial (`v₂ = 0`) there is no rotation. -/
example {θ wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 < 1)
    (h : planeBoostY 0 * planeBoostX (3 / 5) = planeRotation θ * planeBoost wx wy) :
    planeRotation θ = 1 := by
  rw [thomasWigner_rotation_eq_one_iff threeFifths_lt zeroSpeed_lt hw h]; ring

end Coelestis.SpecialRelativity.Test
