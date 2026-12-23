import Coelestis.Plasma.Alfven

/-!
# PL-07 · Alfvén-wave checks

A direct shear-wave witness along the field (`μ₀ = ρ₀ = 1`, `B₀ = k = ẑ`, `ω = 1`,
`δb = −δv`), the known Alfvén velocity for `μ₀ = 1`, `ρ₀ = 4`, `B₀ = 2ẑ`, and the absence of
a nonzero-frequency wave for propagation perpendicular to the field.
-/

namespace Coelestis.Plasma.Test
open Complex

/-- The unit vector along `z`. -/
private noncomputable abbrev alfvenEz : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
/-- The unit vector along `x`. -/
private noncomputable abbrev alfvenEx : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Direct witness, independent of the proofs: with `μ₀ = ρ₀ = 1`, `B₀ = k = ẑ`, `ω = 1`,
the shear wave `δv = x̂`, `δb = −x̂`, `δp = 0` solves the amplitude equations. -/
example : AlfvenMode 1 1 1 alfvenEz alfvenEz ![1, 0, 0] ![-1, 0, 0] 0 := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]

/-- Known answer: `μ₀ = 1`, `ρ₀ = 4`, `B₀ = 2 ẑ` give `v_A = ẑ`. -/
example : alfvenVelocity 1 4 ((2 : ℝ) • alfvenEz) = alfvenEz := by
  have h : Real.sqrt (1 * 4) = 2 := by
    rw [show (1 * 4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [alfvenVelocity, h, smul_smul]; norm_num

/-- Propagation across the field (`k ⊥ B₀`) gives no wave at nonzero frequency. -/
example : ¬ ∃ (δv δb : Fin 3 → ℂ) (δp : ℂ), (δv ≠ 0 ∨ δb ≠ 0) ∧
    AlfvenMode 1 1 1 alfvenEz alfvenEx δv δb δp := by
  rw [alfven_dispersion _ _ _ _ _ one_pos one_pos]
  simp [alfvenVelocity, EuclideanSpace.inner_single_left]

end Coelestis.Plasma.Test
