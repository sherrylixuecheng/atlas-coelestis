import Coelestis.Electromagnetism.FraunhoferDiffraction

/-!
# Uniform paraxial error for the scalar spherical-wave kernel (EL-10 supplement)

At positive axial distance the exact propagation distance differs from its
quadratic paraxial approximation by at most the fourth power of the transverse
displacement divided by eight axial-distance cubes. In the normalized
scalar spherical-wave kernel the amplitude error is also controlled by the
squared displacement divided by twice the squared axial distance.
The pointwise bound is independent of the slowly varying aperture field.
The boundary integral and its obliquity factors are separate.
-/

namespace Coelestis.Electromagnetism

set_option autoImplicit false


/-- Exact error of the quadratic distance approximation, bounded by its
leading fourth-order term for every transverse displacement. -/
theorem paraxial_distance_error (z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    let d := Real.sqrt (z ^ 2 + s)
    0 ≤ z + s / (2 * z) - d ∧
      z + s / (2 * z) - d ≤ s ^ 2 / (8 * z ^ 3) := by
  let d := Real.sqrt (z ^ 2 + s)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = z ^ 2 + s := Real.sq_sqrt (by positivity)
  have hdz : z ≤ d := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hz hd0)]
  have hSum : 0 < d + z := by positivity
  have hGap : (d - z) * (d + z) = s := by nlinarith
  have hExact :
      z + s / (2 * z) - d = s ^ 2 / (2 * z * (d + z) ^ 2) := by
    rw [← hGap]
    field_simp [hz.ne', hSum.ne']
    <;> ring
  change 0 ≤ z + s / (2 * z) - d ∧ z + s / (2 * z) - d ≤ _
  rw [hExact]
  refine ⟨by positivity, div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_⟩
  have hSq : (2 * z) ^ 2 ≤ (d + z) ^ 2 :=
    (sq_le_sq₀ (by positivity) hSum.le).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hSq (show 0 ≤ 2 * z by positivity)]

/-- In the normalized spherical propagation amplitude, replacing the exact
distance in the denominator by the axial distance has a quadratic error. -/
theorem paraxial_amplitude_error (z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    0 ≤ 1 - z / Real.sqrt (z ^ 2 + s) ∧
      1 - z / Real.sqrt (z ^ 2 + s) ≤ s / (2 * z ^ 2) := by
  let d := Real.sqrt (z ^ 2 + s)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = z ^ 2 + s := Real.sq_sqrt (by positivity)
  have hdz : z ≤ d := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hz hd0)]
  have hd : 0 < d := hz.trans_le hdz
  have hsum : 0 < d + z := by positivity
  have hGap : (d - z) * (d + z) = s := by nlinarith
  have hEq : 1 - z / d = s / (d * (d + z)) := by
    rw [← hGap]
    field_simp [hd.ne', hsum.ne']
    <;> ring
  change 0 ≤ 1 - z / d ∧ 1 - z / d ≤ _
  rw [hEq]
  refine ⟨by positivity, div_le_div_of_nonneg_left hs (by positivity) ?_⟩
  have hProd := mul_le_mul hdz (show 2 * z ≤ d + z by linarith) (by positivity) hd.le
  nlinarith

/-- Complex phase error between the spherical wave and the Fresnel kernel. -/
theorem paraxial_phase_error (k z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    ‖diffractionPhase (k * Real.sqrt (z ^ 2 + s)) -
      diffractionPhase (k * (z + s / (2 * z)))‖ ≤
      |k| * (s ^ 2 / (8 * z ^ 3)) := by
  let a := k * Real.sqrt (z ^ 2 + s)
  let b := k * (z + s / (2 * z))
  have hFactor : diffractionPhase b - diffractionPhase a =
      diffractionPhase a * (diffractionPhase (b - a) - 1) := by
    have hMul : diffractionPhase a * diffractionPhase (b - a) = diffractionPhase b := by
      unfold diffractionPhase
      rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, add_sub_cancel]
    rw [mul_sub, hMul, mul_one]
  have hPhase : ‖diffractionPhase a‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  change ‖diffractionPhase a - diffractionPhase b‖ ≤ _
  rw [norm_sub_rev, hFactor, norm_mul, hPhase, one_mul]
  apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x := b - a)).trans
  obtain ⟨hNonneg, hBound⟩ := paraxial_distance_error z s hz hs
  have heq : b - a = k * (z + s / (2 * z) - Real.sqrt (z ^ 2 + s)) := by
    dsimp [a, b]
    ring
  rw [Real.norm_eq_abs, heq, abs_mul, abs_of_nonneg hNonneg]
  exact mul_le_mul_of_nonneg_left hBound (abs_nonneg k)
end Coelestis.Electromagnetism
