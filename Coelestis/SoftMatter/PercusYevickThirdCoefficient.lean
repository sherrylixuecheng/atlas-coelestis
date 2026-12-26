import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# PS-35 · Third density coefficient of the Percus–Yevick inverse compressibility

Theory: hard spheres at packing fraction `η`. The Percus–Yevick compressibility route gives
`(1 + 2η)²/(1 - η)⁴`.

Results. (1) Its expansion is `1 + 8η + 30η² + 76η³ + o(η³)`. (2) A function that agrees with it
for all small positive `η` must have the cubic coefficient `76`. (3) With the literature value of
the fourth virial coefficient, `B₄/B₂³ = 2707/4480 + 219√2/(2240π) - 4131 arccos(1/3)/(4480π)`
(Boltzmann; Lyberg, arXiv:cond-mat/0410080), which enters as a definition, the true cubic
coefficient `4 · 64 · B₄/B₂³` is below `76`. So the identity is a property of the closure.

Proof idea: exact polynomial remainder; continuity at zero; `cos (6/5) > 1/3` and `π < 3.1416`.
Catalogue id: PS-35. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.SoftMatter

/-- The cubic Taylor quotient of the Percus–Yevick inverse compressibility tends to `76`. -/
theorem percusYevick_cubic_coefficient :
    Tendsto (fun η : ℝ => ((1 + 2 * η) ^ 2 / (1 - η) ^ 4 - (1 + 8 * η + 30 * η ^ 2)) / η ^ 3)
      (𝓝[>] 0) (𝓝 76) := by
  have hCont : ContinuousAt
      (fun η : ℝ => (76 - 149 * η + 112 * η ^ 2 - 30 * η ^ 3) / (1 - η) ^ 4) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have hLimit : Tendsto
      (fun η : ℝ => (76 - 149 * η + 112 * η ^ 2 - 30 * η ^ 3) / (1 - η) ^ 4) (𝓝[>] 0) (𝓝 76) := by
    have h := hCont.tendsto
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  apply hLimit.congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η hη
  have h₀ : η ≠ 0 := hη.1.ne'
  have h₁ : (1 - η) ≠ 0 := by linarith [hη.2]
  have h₄ : (1 - η) ^ 4 ≠ 0 := pow_ne_zero 4 h₁
  have h₃ : η ^ 3 ≠ 0 := pow_ne_zero 3 h₀
  rw [div_sub' h₄, div_div, div_eq_div_iff h₄ (mul_ne_zero h₄ h₃)]
  ring

/-- Any function with cubic coefficient `c` that equals the Percus–Yevick form at all small
positive packing fractions has `c = 76`. -/
theorem percusYevick_forces_cubic_coefficient {Z : ℝ → ℝ} {c : ℝ}
    (hExpansion : Tendsto (fun η : ℝ => (Z η - (1 + 8 * η + 30 * η ^ 2)) / η ^ 3)
      (𝓝[>] 0) (𝓝 c))
    (hEq : ∀ᶠ η in 𝓝[>] (0 : ℝ), Z η = (1 + 2 * η) ^ 2 / (1 - η) ^ 4) : c = 76 := by
  apply tendsto_nhds_unique hExpansion
  apply percusYevick_cubic_coefficient.congr'
  filter_upwards [hEq] with η hη
  rw [hη]

/-- Literature value of `B₄/B₂³` for three-dimensional hard spheres. -/
noncomputable def hardSphereFourthVirialRatio : ℝ :=
  2707 / 4480 + 219 * Real.sqrt 2 / (2240 * Real.pi) -
    4131 * Real.arccos (1 / 3) / (4480 * Real.pi)

private theorem six_fifths_lt_arccos : (6 / 5 : ℝ) < Real.arccos (1 / 3) := by
  have hHalf : (41 / 50 : ℝ) ≤ Real.cos (3 / 5) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := 3 / 5)
    norm_num at h ⊢
    linarith
  have hCos : (1 / 3 : ℝ) < Real.cos (6 / 5) := by
    rw [show (6 / 5 : ℝ) = 2 * (3 / 5) by norm_num, Real.cos_two_mul]
    nlinarith
  have h := Real.arccos_lt_arccos (by norm_num) hCos (Real.cos_le_one _)
  rwa [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h

/-- The true cubic coefficient `4 B₄/v³ = 256 B₄/B₂³` is below the Percus–Yevick value `76`. -/
theorem hardSphere_cubic_coefficient_lt : 256 * hardSphereFourthVirialRatio < 76 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hπUp : Real.pi < 3.1416 := Real.pi_lt_d4
  have hRoot : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hArc := six_fifths_lt_arccos
  have hCombine : 256 * hardSphereFourthVirialRatio * (4480 * Real.pi) =
      256 * (2707 * Real.pi + 438 * Real.sqrt 2 - 4131 * Real.arccos (1 / 3)) := by
    unfold hardSphereFourthVirialRatio
    field_simp <;> ring
  have hBound : 256 * hardSphereFourthVirialRatio * (4480 * Real.pi) < 76 * (4480 * Real.pi) := by
    rw [hCombine]
    norm_num at hπUp hRoot
    linarith
  exact lt_of_mul_lt_mul_right hBound (by positivity)

end Coelestis.SoftMatter
