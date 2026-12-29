import Coelestis.MaterialsResponse.DrudeDielectric

/-!
# Tests for MR-03 · Drude dielectric function and reflectivity

1. **The hypotheses can hold together**: with `ω_p = 2`, `ω = 1`, `γ = 0`, `ε = −3` and
   `n = i√3` satisfies `n² = ε`, so `drude_total_reflection` applies and gives `R = 1`.
2. **Known answers**: `ε(ω = 1; ω_p = 2, γ = 0) = −3`; `ε(ω = 2; ω_p = 1, γ = 0) = 3/4`;
   `R(n = 3) = ((3 − 1)/(3 + 1))² = 1/4`; with damping, `ε(ω = 1; ω_p = 1, γ = 1) = (1 + i)/2`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse Complex

/-- Known answer: `ε = 1 − 4/1 = −3` below the plasma edge. -/
private theorem epsilon_below : drudeEpsilon 2 0 1 = -3 := by
  rw [drudeEpsilon_lossless]; norm_num

/-- Known answer: `ε = 1 − 1/4 = 3/4` above the plasma edge. -/
private theorem epsilon_above : drudeEpsilon 1 0 2 = 3 / 4 := by
  rw [drudeEpsilon_lossless]; norm_num

/-- Known answer with damping: `ε = 1 − 1/(1 + i) = (1 + i)/2`. -/
private theorem epsilon_damped : drudeEpsilon 1 1 1 = (1 + I) / 2 := by
  unfold drudeEpsilon
  have h : (1 : ℂ) + I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  push_cast
  field_simp
  ring_nf
  simp

/-- Test 1: `n = i√3` is a refractive index for `ε = −3`, and the reflectivity is one. -/
private theorem total_reflection_witness :
    ((Real.sqrt 3 : ℂ) * I) ^ 2 = drudeEpsilon 2 0 1 ∧
      normalReflectivity ((Real.sqrt 3 : ℂ) * I) = 1 := by
  have hsq : ((Real.sqrt 3 : ℂ) * I) ^ 2 = drudeEpsilon 2 0 1 := by
    rw [epsilon_below, mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast; ring
  exact ⟨hsq, drude_total_reflection (by norm_num) (by norm_num) hsq⟩

/-- Known answer: `R(3) = 1/4`. -/
private theorem reflectivity_three : normalReflectivity 3 = 1 / 4 := by
  unfold normalReflectivity
  rw [Complex.normSq_div]
  norm_num [Complex.normSq_apply]

/-- Test 2: the above-plasma branch exists for `ω_p = 1`, `ω = 2`. -/
private theorem partial_reflection_witness :
    ∃ n : ℂ, n ^ 2 = drudeEpsilon 1 0 2 ∧ 0 < n.re ∧
      0 < normalReflectivity n ∧ normalReflectivity n < 1 :=
  (drude_partial_reflection_above_plasma (by norm_num) (by norm_num)).2

end Coelestis.MaterialsResponse.Test

/-! ### MR-37 restore tests (Claude Opus 5.5 medium, 2026-12-25)

4. **Hypotheses hold together**: `v₀ = −1/(1 − i)` solves the damped equation of motion with
   `e = m = γ = ω = E₀ = 1`, so `drude_epsilon_of_equation_of_motion` applies with
   `n = ε₀ = ω_p = 1`.
5. **Known answer**: `σ(ω = 1; n = e = τ = m = 1) = 1/(1 − i) = (1 + i)/2`, and the MR-03 link gives
   `1 + iσ = (1 + i)/2 = ε(ω = 1; ω_p = 1, γ = 1)`. -/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse Complex

private theorem one_sub_I_ne_zero' : (1 : ℂ) - I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

/-- Test 4: the harmonic solution exists and the derivation applies. -/
private theorem eom_witness :
    1 + I * (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 /
        (((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - I * ((1 : ℝ) : ℂ)))) / (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
      drudeEpsilon 1 1 1 := by
  have hMotion := (drude_damped_ac_ansatz_iff (e := 1) (m := 1) (γ := 1) one_ne_zero 1 1
    (-1 / (1 - I))).mpr (by push_cast; field_simp [one_sub_I_ne_zero'])
  exact (drude_epsilon_of_equation_of_motion (n := 1) (ε₀ := 1) (ωp := 1) one_ne_zero
    one_ne_zero one_ne_zero (by norm_num) hMotion).2

/-- Test 5: known answer `σ = (1 + i)/2` and the MR-03 link. -/
private theorem sigma_known : drudeSigma 1 1 1 1 1 = (1 + I) / 2 := by
  unfold drudeSigma drudeSigma0
  have h : (1 : ℂ) - I ≠ 0 := one_sub_I_ne_zero'
  push_cast
  rw [div_eq_div_iff (by simpa using h) two_ne_zero]
  ring_nf
  rw [I_sq]
  ring

private theorem link_known : drudeEpsilon 1 1 1 = 1 + I * ((1 + I) / 2) / (1 * 1) := by
  have h := drudeEpsilon_eq_drudeSigma (n := 1) (e := 1) (m := 1) (τ := 1) (ε₀ := 1) (ωp := 1)
    (ω := 1) one_ne_zero one_ne_zero one_ne_zero one_ne_zero (by norm_num)
  rw [inv_one, sigma_known] at h
  simpa using h

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Known answer (MR-37.8): with `n = e = τ = m = ε₀ = 1` and `ω = 1`, `σ(1) = 1/(1 − i)` and
`1 + iσ/(ε₀ω) = (1 + i)/2`, the damped value `ε(1; ω_p = 1, γ = 1)` computed above. -/
private theorem epsilon_from_sigma_known :
    1 + I * drudeSigma 1 1 1 1 1 / ((1 : ℝ) * (1 : ℝ) : ℂ) = (1 + I) / 2 := by
  rw [drudeEpsilon_eq_one_add_I_mul_sigma (ωp := 1) one_ne_zero one_ne_zero one_ne_zero
    one_ne_zero (by norm_num)]
  rw [inv_one]
  exact epsilon_damped

/-- Non-vacuity (MR-37.9): the harmonic Drude amplitude `v₀ = −1/(1 − i)` (all parameters `1`,
`E₀ = 1`) satisfies the equation-of-motion hypothesis, and the total current is
`−i ε(1) = −i(1 + i)/2`. -/
private theorem totalCurrent_witness :
    -(I * (1 : ℝ) * (1 : ℝ)) * 1 + -(((1 : ℝ) : ℂ) * (1 : ℝ)) * (-((1 : ℝ) * (1 : ℝ) * 1) /
        ((1 : ℝ) * (1 - I * (1 : ℝ) * (1 : ℝ)))) =
      -(I * (1 : ℝ) * (1 : ℝ)) * ((1 + I) / 2 * 1) := by
  have hM := (drude_ac_ansatz_iff (e := 1) (m := 1) (τ := 1) one_ne_zero one_ne_zero 1 1
    (-((1 : ℝ) * (1 : ℝ) * 1) / ((1 : ℝ) * (1 - I * (1 : ℝ) * (1 : ℝ))))).2 rfl
  have h := drude_totalCurrent_of_motion (n := 1) (ωp := 1) (ε₀ := 1) one_ne_zero one_ne_zero
    one_ne_zero one_ne_zero (by norm_num) 1 _ hM
  rw [h, inv_one, epsilon_damped]

end Coelestis.MaterialsResponse.Test
