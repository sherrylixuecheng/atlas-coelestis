import Coelestis.ParticlePhysics.YangMillsSectorNormalForm

/-!
# Tests for PP-13: orthogonal normal form of a constant abelian field

The block form itself is antisymmetric, so it witnesses the hypothesis of the normal-form theorem;
known answers: `Σ F² = 4` for `b = c = 1`, and the Seeley–DeWitt density `½ · 2² = 2` of a sector
with no field and `e = 2`.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics.YangMillsSectorNormalForm

open Matrix Coelestis.ParticlePhysics

/-- The block form is antisymmetric. -/
theorem twoPlaneBlock_antisymm (b c : ℝ) : (twoPlaneBlock b c)ᵀ = -twoPlaneBlock b c := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [twoPlaneBlock]

/-- The normal-form hypotheses hold for a block matrix with `b = 1`, `c = 2`. -/
example : ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * Q = 1 ∧ ∃ b c : ℝ,
    Qᵀ * twoPlaneBlock 1 2 * Q = twoPlaneBlock b c :=
  antisymm_normal_form _ (twoPlaneBlock_antisymm 1 2)

example : ∑ μ, ∑ ν, twoPlaneBlock 1 1 μ ν ^ 2 = 4 := by
  rw [sumSq_twoPlaneBlock]; norm_num

/-- No field, `e = 2`: `½ · 4 = 2`. -/
example : seeleyDeWittA2 (fun μ ν => diagonal fun _ : Fin 1 => -Complex.I * ((0 : Matrix (Fin 4)
    (Fin 4) ℝ) μ ν : ℂ)) (diagonal fun _ => ((2 : ℝ) : ℂ)) = 2 := by
  rw [sector_seeleyDeWittA2]
  norm_num

end CoelestisTest.ParticlePhysics.YangMillsSectorNormalForm
