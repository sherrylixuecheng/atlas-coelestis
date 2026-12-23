import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-!
# EA-63 · Rayleigh surface-wave speed from the secular equation (EA-?? · proposed)

Setting and assumptions: a homogeneous isotropic linear-elastic half-space with longitudinal
speed `c_L > 0` and transverse speed `c_T = κ c_L`, `0 < κ < 1`, so `κ² ∈ (0, 1)`. Write
`ξ = c_R² / c_T²` for the squared surface-wave speed in units of `c_T²`.
Version: assumption-based. The traction-free condition for a wave decaying into the solid,
`(2 − ξ)² = 4 √((1 − ξ)(1 − κ² ξ))` for `0 < ξ < 1`, is the starting point; its derivation from
the half-space wave equations is a separate proposition and is not proved here. The squared
(rationalized) form is the cubic `R(ξ) = ξ³ − 8ξ² + 8(3 − 2κ²)ξ − 16(1 − κ²)`.
Results: (i) `R` has exactly one root in `(0, 1)`; (ii) on `(0, 1)` a root of `R` is the same as
a solution of the unsquared secular equation; (iii) with `c_T = κ c_L` there is exactly one
speed `c_R` with `0 < c_R < c_T` and `R(c_R² / c_T²) = 0`, and `c_T < c_L`.
The hypothesis `0 < κ²` is the physical range; the algebra below only uses `κ² < 1`.
Proof sketch: `R(0) = −16(1 − κ²) < 0 < 1 = R(1)` gives a root by the intermediate value
theorem. Uniqueness is strict concavity (`R'' = 6ξ − 16 < 0` on `(0, 1)`) in divided-difference
form: for roots `r₁ < r₂ < 1`, `(r₂ − r₁)((1 − r₂)(1 − r₁)(7 − r₁ − r₂) + 1)
= (1 − r₁)R(r₂) − (1 − r₂)R(r₁) = 0`, impossible. Squaring uses
`(2 − ξ)⁴ − 16(1 − ξ)(1 − κ²ξ) = ξ R(ξ)` with `ξ > 0` and both sides nonnegative.
Not covered: the derivation of the secular equation from the Navier equations with a
traction-free surface, the displacement field, roots outside `(0, 1)` (leaky waves), and
anisotropic or layered media.
Source: Lord Rayleigh, "On waves propagated along the plane surface of an elastic solid",
Proc. London Math. Soc. s1-17 (1885) 4–11, DOI 10.1112/plms/s1-17.1.4.
Catalogue id: EA-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Squared Rayleigh function `R(ξ) = ξ³ − 8ξ² + 8(3 − 2κ²)ξ − 16(1 − κ²)`. The argument `κ2`
stands for `κ² = c_T² / c_L²` and `ξ` for `c_R² / c_T²`. -/
noncomputable def rayleighCubic (κ2 ξ : ℝ) : ℝ :=
  ξ ^ 3 - 8 * ξ ^ 2 + 8 * (3 - 2 * κ2) * ξ - 16 * (1 - κ2)

/-- Two roots `r₁ < r₂` of `R` in `(0, 1)` are impossible: strict concavity of `R` on `(0, 1)`,
written as the divided-difference identity with the third node `1`, where `R(1) = 1`. -/
private lemma rayleighCubic_no_two_roots (κ2 r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    (hr₂ : r₂ < 1) (hR₁ : rayleighCubic κ2 r₁ = 0) (hR₂ : rayleighCubic κ2 r₂ = 0) : False := by
  unfold rayleighCubic at hR₁ hR₂
  have hKey : (r₂ - r₁) * ((1 - r₂) * (1 - r₁) * (7 - r₁ - r₂) + 1) = 0 := by
    linear_combination (1 - r₁) * hR₂ - (1 - r₂) * hR₁
  have hd : 0 < r₂ - r₁ := by linarith
  have hBr : 0 < (1 - r₂) * (1 - r₁) * (7 - r₁ - r₂) := by
    have h2 : 0 < 1 - r₂ := by linarith
    have h3 : 0 < 1 - r₁ := by linarith
    have h4 : 0 < 7 - r₁ - r₂ := by linarith
    exact mul_pos (mul_pos h2 h3) h4
  have hPos : 0 < (r₂ - r₁) * ((1 - r₂) * (1 - r₁) * (7 - r₁ - r₂) + 1) :=
    mul_pos hd (by linarith)
  linarith

/-- (i) For `κ² ∈ (0, 1)` the squared Rayleigh function has exactly one root in `(0, 1)`. -/
theorem rayleigh_existsUnique_root (κ2 : ℝ) (hκ : κ2 ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! ξ : ℝ, ξ ∈ Set.Ioo (0 : ℝ) 1 ∧ rayleighCubic κ2 ξ = 0 := by
  have hCont : ContinuousOn (rayleighCubic κ2) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun ξ : ℝ =>
      ξ ^ 3 - 8 * ξ ^ 2 + 8 * (3 - 2 * κ2) * ξ - 16 * (1 - κ2)).continuousOn
  have hR0 : rayleighCubic κ2 0 = -16 * (1 - κ2) := by
    unfold rayleighCubic
    ring
  have hR1 : rayleighCubic κ2 1 = 1 := by
    unfold rayleighCubic
    ring
  have hZero : (0 : ℝ) ∈ Set.Ioo (rayleighCubic κ2 0) (rayleighCubic κ2 1) := by
    rw [hR0, hR1]
    exact ⟨by linarith [hκ.2], one_pos⟩
  obtain ⟨ξ, hξ, hRξ⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hCont hZero
  refine ⟨ξ, ⟨hξ, hRξ⟩, ?_⟩
  rintro η ⟨hη, hRη⟩
  rcases lt_trichotomy η ξ with hlt | heq | hgt
  · exact (rayleighCubic_no_two_roots κ2 η ξ hη.1 hlt hξ.2 hRη hRξ).elim
  · exact heq
  · exact (rayleighCubic_no_two_roots κ2 ξ η hξ.1 hgt hη.2 hRξ hRη).elim

/-- (ii) On `(0, 1)`, a root of the squared Rayleigh function is exactly a solution of the
unsquared secular equation `(2 − ξ)² = 4 √((1 − ξ)(1 − κ² ξ))`. -/
theorem rayleigh_secular_iff (κ2 ξ : ℝ) (hκ : κ2 ∈ Set.Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    rayleighCubic κ2 ξ = 0 ↔ (2 - ξ) ^ 2 = 4 * Real.sqrt ((1 - ξ) * (1 - κ2 * ξ)) := by
  obtain ⟨_, hκ1⟩ := hκ
  obtain ⟨hξ0, hξ1⟩ := hξ
  have hP : 0 ≤ (1 - ξ) * (1 - κ2 * ξ) := by
    have h1 : 0 ≤ 1 - ξ := by linarith
    have h2 : 0 ≤ 1 - κ2 * ξ := by nlinarith [mul_lt_mul_of_pos_right hκ1 hξ0]
    exact mul_nonneg h1 h2
  have hSq : Real.sqrt ((1 - ξ) * (1 - κ2 * ξ)) ^ 2 = (1 - ξ) * (1 - κ2 * ξ) :=
    Real.sq_sqrt hP
  have hId : (2 - ξ) ^ 4 - 16 * ((1 - ξ) * (1 - κ2 * ξ)) = ξ * rayleighCubic κ2 ξ := by
    unfold rayleighCubic
    ring
  constructor
  · intro hR
    have hFour : ((2 - ξ) ^ 2) ^ 2 = (4 * Real.sqrt ((1 - ξ) * (1 - κ2 * ξ))) ^ 2 := by
      linear_combination hId + ξ * hR - 16 * hSq
    exact (pow_left_inj₀ (sq_nonneg _) (by positivity) two_ne_zero).mp hFour
  · intro hEq
    have hFour : ((2 - ξ) ^ 2) ^ 2 = (4 * Real.sqrt ((1 - ξ) * (1 - κ2 * ξ))) ^ 2 := by
      rw [hEq]
    have hProd : ξ * rayleighCubic κ2 ξ = 0 := by
      linear_combination hFour - hId + 16 * hSq
    rcases mul_eq_zero.mp hProd with h | h
    · linarith
    · exact h

/-- (iii) With `c_T = κ c_L`, `0 < κ < 1`, `c_L > 0`: `c_T < c_L`, and there is exactly one speed
`c_R` with `0 < c_R < c_T` whose ratio `ξ = c_R² / c_T²` is a root of the squared Rayleigh
function; hence `0 < c_R < c_T < c_L`. -/
theorem rayleigh_speed_order (κ cL cT : ℝ) (hκpos : 0 < κ) (hκlt : κ < 1) (hcL : 0 < cL)
    (hcT : cT = κ * cL) :
    cT < cL ∧ ∃! cR : ℝ, 0 < cR ∧ cR < cT ∧ rayleighCubic (κ ^ 2) (cR ^ 2 / cT ^ 2) = 0 := by
  have hcTpos : 0 < cT := by
    rw [hcT]
    exact mul_pos hκpos hcL
  have hcT0 : cT ≠ 0 := hcTpos.ne'
  have hκ2 : κ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hκpos 2, by nlinarith⟩
  refine ⟨by rw [hcT]; nlinarith [mul_lt_mul_of_pos_right hκlt hcL], ?_⟩
  obtain ⟨ξ, ⟨hξ, hRξ⟩, hUniq⟩ := rayleigh_existsUnique_root (κ ^ 2) hκ2
  have hsξ : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ.1
  have hsξ1 : Real.sqrt ξ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hξ.2
  have hRatio : (cT * Real.sqrt ξ) ^ 2 / cT ^ 2 = ξ := by
    rw [mul_pow, Real.sq_sqrt hξ.1.le]
    exact mul_div_cancel_left₀ ξ (pow_ne_zero 2 hcT0)
  refine ⟨cT * Real.sqrt ξ, ⟨mul_pos hcTpos hsξ, ?_, by rw [hRatio]; exact hRξ⟩, ?_⟩
  · calc cT * Real.sqrt ξ < cT * 1 := mul_lt_mul_of_pos_left hsξ1 hcTpos
      _ = cT := mul_one cT
  · rintro y ⟨hy0, hyT, hRy⟩
    have hyRatio : y ^ 2 / cT ^ 2 = (y / cT) ^ 2 := (div_pow y cT 2).symm
    have hq0 : 0 < y / cT := div_pos hy0 hcTpos
    have hq1 : y / cT < 1 := (div_lt_one hcTpos).mpr hyT
    have hMem : y ^ 2 / cT ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hyRatio]
      exact ⟨pow_pos hq0 2, by nlinarith⟩
    have hEq : y ^ 2 / cT ^ 2 = ξ := hUniq _ ⟨hMem, hRy⟩
    rw [← hEq, hyRatio, Real.sqrt_sq hq0.le]
    exact (mul_div_cancel₀ y hcT0).symm

end Coelestis.Elasticity
