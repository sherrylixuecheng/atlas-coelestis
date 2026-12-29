import Coelestis.MaterialsResponse.StonerWohlfarthAstroidCriticalPoints
import Stoodfast.Materials.Magnetism

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-! Known answers. -/

example : swEnergy 0 0 0 = 0 := by
  norm_num [swEnergy]

-- The reversed anisotropy field along the easy axis, `(h_x, h_y) = (-1, 0)`, is the astroid
-- cusp: the parallel state `θ = 0` is a degenerate critical point there.
example : swTorque (-1) 0 0 = 0 ∧ swStiffness (-1) 0 0 = 0 :=
  (sw_degenerate_iff (-1) 0 0).mpr ⟨by norm_num, by norm_num⟩

example : swStiffness (-1) 0 0 = 0 := by
  norm_num [swStiffness]

-- A field of reduced size `√2` along the diagonal lies outside the astroid, so every critical
-- point is nondegenerate.
example (θ : ℝ) (hT : swTorque 1 1 θ = 0) : swStiffness 1 1 θ ≠ 0 :=
  sw_critical_nondegenerate_off_astroid (by norm_num) hT

-- Physical energy `K sin²θ - μ₀ Mₛ H cos(θ - ψ)` with `K = 1`, `μ₀ Mₛ H = 2`, `ψ = 0`
-- corresponds to the reduced field `(1, 0)`.
example (θ : ℝ) :
    2 * 1 * swEnergy 1 0 θ = 1 * Real.sin θ ^ 2 - 2 * 1 * 1 * Real.cos (θ - 0) :=
  sw_energy_reduced (K := 1) (μ₀ := 2) (Mₛ := 1) (H := 1) (ψ := 0) (by norm_num) (by norm_num) θ

/-! Non-vacuity: `θ = π/4` is an oblique point of the astroid. -/

private theorem oblique_pi_div_four : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  positivity

example : ¬ IsLocalMin (swEnergy (-Real.cos (Real.pi / 4) ^ 3) (Real.sin (Real.pi / 4) ^ 3))
    (Real.pi / 4) :=
  sw_astroid_not_isLocalMin _ oblique_pi_div_four

example : ¬ IsLocalMax (swEnergy (-Real.cos (Real.pi / 4) ^ 3) (Real.sin (Real.pi / 4) ^ 3))
    (Real.pi / 4) :=
  sw_astroid_not_isLocalMax _ oblique_pi_div_four

end Coelestis.MaterialsResponse

-- ==== appended: R-DF18-MR13-16-44 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace Coelestis.MaterialsResponse

open Stoodfast.Materials.Magnetism

/-! Switching field along the metastable branch. Known answer: at `ψ = π/4` the switching
field is half the anisotropy field, `H_sw = K/(μ₀ Mₛ)`; with `K = μ₀ = Mₛ = 1` it is `1`. -/

private theorem switchingField_pi_div_four : switchingField 1 1 1 (Real.pi / 4) = 1 := by
  have hc : Real.cos (Real.pi / 4) = (2 : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [Real.cos_pi_div_four, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := by positivity
    field_simp
    linarith
  have hs : Real.sin (Real.pi / 4) = (2 : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, hc]
  have hthird : ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hsum : (2 : ℝ) ^ (-(1 / 3) : ℝ) + (2 : ℝ) ^ (-(1 / 3) : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← two_mul]
    conv_lhs => rw [show (2 : ℝ) * 2 ^ (-(1 / 3) : ℝ) = 2 ^ (1 : ℝ) * 2 ^ (-(1 / 3) : ℝ) by
      rw [Real.rpow_one]]
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hpow : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  unfold switchingField
  rw [hc, hs, hthird, hsum, hpow]
  norm_num

example : switchingField 1 1 1 (Real.pi / 4) = 1 := switchingField_pi_div_four

private theorem pi_div_four_mem : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

/-! Non-vacuity: below the switching field a second-quadrant (metastable) minimum exists. -/

example : ∃ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, IsLocalMin (energy 1 1 1 (1 / 2) (Real.pi / 4)) θ :=
  sw_metastable_minimum_of_lt_switchingField one_pos one_pos pi_div_four_mem (by norm_num)
    (by rw [switchingField_pi_div_four]; norm_num)

/-! At and above `H_sw = 1` it is gone. -/

example : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
    ¬ IsLocalMin (energy 1 1 1 1 (Real.pi / 4)) θ :=
  sw_no_metastable_minimum_of_switchingField_le one_pos one_pos one_pos pi_div_four_mem
    (by rw [switchingField_pi_div_four])

example : IsLeast {H : ℝ | 0 < H ∧
    ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ¬ IsLocalMin (energy 1 1 1 H (Real.pi / 4)) θ} 1 := by
  have := sw_switchingField_isLeast (K := 1) (μ₀ := 1) (Mₛ := 1) one_pos one_pos one_pos
    pi_div_four_mem
  rwa [switchingField_pi_div_four] at this

end Coelestis.MaterialsResponse
