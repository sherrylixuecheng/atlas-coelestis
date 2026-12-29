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

-- ==== appended: R-FL09-EA23-EA63 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Tests for EA-63.4–EA-63.7 (secular equation from the Navier equations)

Poisson solid `λ = μ = ρ = 1` (`ν = 1/4`, `κ² = 1/3`, `c_T = 1`), wavenumber `k = 1`.

1. **Non-vacuity and known answer**: the speed `c = √(2 − 2/√3)` (`c² = ξ = 2 − 2/√3`, the exact
   `ν = 1/4` Rayleigh root) carries a nonzero decaying potential field that solves the Navier
   equations with a traction-free surface.
2. **Known answer**: every speed with that property has `c² = 2 − 2/√3`, so `c_R ≈ 0.9194 c_T`.
3. **Known answer, negative**: `c = 1/2` carries no such wave (`R(1/4) ≠ 0` for `κ² = 1/3`).
4. **Non-vacuity of EA-63.4**: with `λ = 1`, `μ = 1`, `ρ = 1`, `c² = 1/2`, the rates `a² = 5/6`,
   `b² = 1/2` satisfy the hypotheses (here with `a = 1/√(6/5)` kept symbolic as a square root).
-/

namespace Coelestis.Elasticity.RayleighSurfaceWaveTest

open Coelestis.Elasticity

/-- `0 < 2 − 2/√3 < 1`, the Poisson-solid Rayleigh root. -/
private theorem xi_quarter_bounds : 0 < 2 - 2 / Real.sqrt 3 ∧ 2 - 2 / Real.sqrt 3 < 1 :=
  root_nu_quarter_mem

private theorem c_quarter_pos : 0 < Real.sqrt (2 - 2 / Real.sqrt 3) :=
  Real.sqrt_pos.2 xi_quarter_bounds.1

private theorem c_quarter_lt : Real.sqrt (2 - 2 / Real.sqrt 3) < Real.sqrt (1 / 1) := by
  rw [div_one]
  exact Real.sqrt_lt_sqrt xi_quarter_bounds.1.le xi_quarter_bounds.2

/-- Test 1: the Poisson-solid Rayleigh speed carries a surface wave. -/
example : ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
    PlaneNavierHalfSpace 1 1 1
      (rayleighU 1 (Real.sqrt (2 - 2 / Real.sqrt 3))
        (Real.sqrt (1 - 1 * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / (1 + 2 * 1)))
        (Real.sqrt (1 - 1 * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / 1)) A B)
      (rayleighW 1 (Real.sqrt (2 - 2 / Real.sqrt 3))
        (Real.sqrt (1 - 1 * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / (1 + 2 * 1)))
        (Real.sqrt (1 - 1 * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / 1)) A B) ∧
    TractionFreeSurface 1 1
      (rayleighU 1 (Real.sqrt (2 - 2 / Real.sqrt 3))
        (Real.sqrt (1 - 1 * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / (1 + 2 * 1)))
        (Real.sqrt (1 - 1 * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / 1)) A B)
      (rayleighW 1 (Real.sqrt (2 - 2 / Real.sqrt 3))
        (Real.sqrt (1 - 1 * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / (1 + 2 * 1)))
        (Real.sqrt (1 - 1 * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / 1)) A B) := by
  refine (rayleigh_surface_wave_iff 1 1 1 1 _ one_pos one_pos (by norm_num) one_pos
    c_quarter_pos c_quarter_lt).2 ?_
  have e1 : (1 : ℝ) / (1 + 2 * 1) = 1 / 3 := by norm_num
  have e2 : (1 : ℝ) * Real.sqrt (2 - 2 / Real.sqrt 3) ^ 2 / 1 = 2 - 2 / Real.sqrt 3 := by
    rw [Real.sq_sqrt xi_quarter_bounds.1.le]; ring
  rw [e1, e2]
  exact root_nu_quarter

/-- Test 2: every speed carrying a Poisson-solid surface wave has `c² = 2 − 2/√3`. -/
example (c : ℝ) (hc0 : 0 < c) (hcT : c < Real.sqrt (1 / 1))
    (hex : ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      PlaneNavierHalfSpace 1 1 1
        (rayleighU 1 c (Real.sqrt (1 - 1 * c ^ 2 / (1 + 2 * 1))) (Real.sqrt (1 - 1 * c ^ 2 / 1)) A B)
        (rayleighW 1 c (Real.sqrt (1 - 1 * c ^ 2 / (1 + 2 * 1))) (Real.sqrt (1 - 1 * c ^ 2 / 1)) A B) ∧
      TractionFreeSurface 1 1
        (rayleighU 1 c (Real.sqrt (1 - 1 * c ^ 2 / (1 + 2 * 1))) (Real.sqrt (1 - 1 * c ^ 2 / 1)) A B)
        (rayleighW 1 c (Real.sqrt (1 - 1 * c ^ 2 / (1 + 2 * 1))) (Real.sqrt (1 - 1 * c ^ 2 / 1)) A B)) :
    c ^ 2 = 2 - 2 / Real.sqrt 3 := by
  have hR := (rayleigh_surface_wave_iff 1 1 1 1 c one_pos one_pos (by norm_num) one_pos hc0 hcT).1 hex
  have hc2 : c ^ 2 < 1 := by
    have := (Real.lt_sqrt hc0.le).1 hcT
    rwa [div_one] at this
  have hmem : c ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, hc2⟩
  have e1 : (1 : ℝ) / (1 + 2 * 1) = 1 / 3 := by norm_num
  have e2 : (1 : ℝ) * c ^ 2 / 1 = c ^ 2 := by ring
  rw [e1, e2] at hR
  exact (rayleigh_existsUnique_root (1 / 3) kappa2_nu_quarter_mem).unique ⟨hmem, hR⟩
    ⟨root_nu_quarter_mem, root_nu_quarter⟩

/-- Test 3: `c = 1/2` carries no Poisson-solid surface wave. -/
example : ¬ ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
    PlaneNavierHalfSpace 1 1 1
      (rayleighU 1 (1 / 2) (Real.sqrt (1 - 1 * (1 / 2) ^ 2 / (1 + 2 * 1)))
        (Real.sqrt (1 - 1 * (1 / 2) ^ 2 / 1)) A B)
      (rayleighW 1 (1 / 2) (Real.sqrt (1 - 1 * (1 / 2) ^ 2 / (1 + 2 * 1)))
        (Real.sqrt (1 - 1 * (1 / 2) ^ 2 / 1)) A B) ∧
    TractionFreeSurface 1 1
      (rayleighU 1 (1 / 2) (Real.sqrt (1 - 1 * (1 / 2) ^ 2 / (1 + 2 * 1)))
        (Real.sqrt (1 - 1 * (1 / 2) ^ 2 / 1)) A B)
      (rayleighW 1 (1 / 2) (Real.sqrt (1 - 1 * (1 / 2) ^ 2 / (1 + 2 * 1)))
        (Real.sqrt (1 - 1 * (1 / 2) ^ 2 / 1)) A B) := by
  have hlt : (1 / 2 : ℝ) < Real.sqrt (1 / 1) := by
    rw [div_one, Real.sqrt_one]; norm_num
  rw [rayleigh_surface_wave_iff 1 1 1 1 (1 / 2) one_pos one_pos (by norm_num) one_pos
    (by norm_num) hlt]
  unfold rayleighCubic
  norm_num

/-- Test 4: the hypotheses of EA-63.4 hold together (`c² = 1/2`, `a² = 5/6`, `b² = 1/2`). -/
example (A B : ℝ) :
    PlaneNavierHalfSpace 1 1 1
      (rayleighU 1 (Real.sqrt (1 / 2)) (Real.sqrt (5 / 6)) (Real.sqrt (1 / 2)) A B)
      (rayleighW 1 (Real.sqrt (1 / 2)) (Real.sqrt (5 / 6)) (Real.sqrt (1 / 2)) A B) := by
  apply rayleigh_ansatz_navier
  · rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num

end Coelestis.Elasticity.RayleighSurfaceWaveTest
