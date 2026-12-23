import Coelestis.Elasticity.RayleighSurfaceWave

/-!
# Tests for the Rayleigh surface-wave speed (EA-?? · proposed)

Known answers at the endpoints, `R(0) = −16(1 − κ²)` and `R(1) = 1`; the exact roots for Poisson
ratio `ν = 0` (`κ² = 1/2`, `ξ = 3 − √5`) and `ν = 1/4` (`κ² = 1/3`, `ξ = 2 − 2/√3`), which the
uniqueness theorem identifies as the Rayleigh root; and a joint witness for the speed ordering.
Catalogue id: EA-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.RayleighSurfaceWaveTest

open Coelestis.Elasticity

/-- Known answer: `R(1) = 1` for every `κ²`. -/
example (κ2 : ℝ) : rayleighCubic κ2 1 = 1 := by
  unfold rayleighCubic
  ring

/-- Known answer: `R(0) = −16(1 − κ²)`. -/
example (κ2 : ℝ) : rayleighCubic κ2 0 = -16 * (1 - κ2) := by
  unfold rayleighCubic
  ring

/-- `ν = 0`: `κ² = 1/2` lies in `(0, 1)`. -/
private theorem kappa2_nu_zero_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.mem_Ioo]
  constructor <;> norm_num

/-- `ν = 0`: `ξ = 3 − √5` is a root of `R` with `κ² = 1/2` (`R = (ξ − 2)(ξ² − 6ξ + 4)`). -/
private theorem root_nu_zero : rayleighCubic (1 / 2) (3 - Real.sqrt 5) = 0 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold rayleighCubic
  linear_combination (1 - Real.sqrt 5) * hs

/-- `ν = 0`: `3 − √5 ∈ (0, 1)`. -/
private theorem root_nu_zero_mem : 3 - Real.sqrt 5 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [Set.mem_Ioo]
  constructor <;> nlinarith [hs, hs0]

/-- `ν = 0`: every root of `R` in `(0, 1)` equals `3 − √5`. -/
example (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hR : rayleighCubic (1 / 2) ξ = 0) :
    ξ = 3 - Real.sqrt 5 :=
  (rayleigh_existsUnique_root (1 / 2) kappa2_nu_zero_mem).unique ⟨hξ, hR⟩
    ⟨root_nu_zero_mem, root_nu_zero⟩

/-- `ν = 0`: the exact root also satisfies the unsquared secular equation. -/
example : (2 - (3 - Real.sqrt 5)) ^ 2
    = 4 * Real.sqrt ((1 - (3 - Real.sqrt 5)) * (1 - 1 / 2 * (3 - Real.sqrt 5))) :=
  (rayleigh_secular_iff (1 / 2) _ kappa2_nu_zero_mem root_nu_zero_mem).mp root_nu_zero

/-- `ν = 1/4`: `κ² = 1/3` lies in `(0, 1)`. -/
private theorem kappa2_nu_quarter_mem : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.mem_Ioo]
  constructor <;> norm_num

/-- `2 / √3 = (2/3) √3`. -/
private lemma two_div_sqrt_three : 2 / Real.sqrt 3 = 2 / 3 * Real.sqrt 3 := by
  have hu : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu0 : Real.sqrt 3 ≠ 0 := by positivity
  rw [div_eq_iff hu0]
  linear_combination (-2 / 3) * hu

/-- `ν = 1/4`: `ξ = 2 − 2/√3` is a root of `R` with `κ² = 1/3`. -/
private theorem root_nu_quarter : rayleighCubic (1 / 3) (2 - 2 / Real.sqrt 3) = 0 := by
  have hu : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [two_div_sqrt_three]
  unfold rayleighCubic
  linear_combination (-8 / 27 * Real.sqrt 3 - 8 / 9) * hu

/-- `ν = 1/4`: `2 − 2/√3 ∈ (0, 1)`. -/
private theorem root_nu_quarter_mem : 2 - 2 / Real.sqrt 3 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hu : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [two_div_sqrt_three]
  rw [Set.mem_Ioo]
  constructor <;> nlinarith [hu, hu0]

/-- `ν = 1/4`: every root of `R` in `(0, 1)` equals `2 − 2/√3`. -/
example (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hR : rayleighCubic (1 / 3) ξ = 0) :
    ξ = 2 - 2 / Real.sqrt 3 :=
  (rayleigh_existsUnique_root (1 / 3) kappa2_nu_quarter_mem).unique ⟨hξ, hR⟩
    ⟨root_nu_quarter_mem, root_nu_quarter⟩

/-- Non-vacuity of the speed ordering: `κ = 1/2`, `c_L = 1`, `c_T = 1/2`. -/
example : (1 / 2 : ℝ) < 1 ∧ ∃! cR : ℝ, 0 < cR ∧ cR < 1 / 2 ∧
    rayleighCubic ((1 / 2) ^ 2) (cR ^ 2 / (1 / 2) ^ 2) = 0 :=
  rayleigh_speed_order (1 / 2) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Coelestis.Elasticity.RayleighSurfaceWaveTest
