import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

/-!
# PP-13 · The rotation unitary of `L²(ℝⁿ)`

Shared, fully proved definition and lemmas for PP-13 (rotation covariance of the sector operator
`-D² - e`), imported by both `Coelestis.ParticlePhysics.YangMillsRotationCovariance` and its
`CoelestisStatements` twin.

They live here because the contract definition `rotationL2` carries proofs:
`rotation_measurePreserving` and `rotation_comp_rotation` are embedded in its
`Lp.compMeasurePreservingₗ` maps and inverse laws. The comparator compares such embedded proofs
constant by constant, so they and their proof closure must be one copy on both sides. Names,
statements and the definition are unchanged from the reviewed statement file.

Contents (setting: `ℝⁿ = Fin n → ℝ` with Lebesgue measure, `Q` orthogonal, `Qᵀ Q = 1`):

* `rotation_measurePreserving`: `x ↦ Qx` preserves Lebesgue measure (since `|det Q| = 1`).
* `rotation_comp_rotation`: composing the `L²` pullbacks by `Q₂` and then `Q₁` is the identity
  when `Q₂ Q₁ = 1`.
* `rotationL2`: `(Uψ)(x) = ψ(Qx)` as a linear isometry equivalence of `L²(ℝⁿ)` with inverse the
  rotation by `Qᵀ`.

Catalogue: PP-13 (the steps PP-13.41–PP-13.42 use `rotationL2`).
-/

namespace Coelestis.ParticlePhysics

open Matrix MeasureTheory

variable {n : ℕ}

private lemma det_orthogonal_sq (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    |Q.det| = 1 := by
  have h := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h2 : |Q.det| ^ 2 = 1 := by rw [sq_abs, sq]; exact h
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h2

/-- An orthogonal rotation preserves Lebesgue measure on `ℝⁿ`. -/
theorem rotation_measurePreserving (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun x : Fin n → ℝ => Q *ᵥ x) volume volume := by
  have hDet : Q.det ≠ 0 := by
    intro h0; have := det_orthogonal_sq Q hQ; rw [h0] at this; simp at this
  refine ⟨(Q.mulVecLin).continuous_of_finiteDimensional.measurable, ?_⟩
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hDet
  have hAbs : |(Q.det)⁻¹| = 1 := by rw [abs_inv, det_orthogonal_sq Q hQ, inv_one]
  rw [hAbs, ENNReal.ofReal_one, one_smul] at h
  exact h

/-- Rotating by `Q₂` and then by `Q₁` on `L²` is the identity when `Q₂ Q₁ = 1`. -/
theorem rotation_comp_rotation (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : MeasurePreserving (fun x : Fin n → ℝ => Q₁ *ᵥ x) volume volume)
    (h₂ : MeasurePreserving (fun x : Fin n → ℝ => Q₂ *ᵥ x) volume volume) (hId : Q₂ * Q₁ = 1)
    (g : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    Lp.compMeasurePreserving _ h₁ (Lp.compMeasurePreserving _ h₂ g) = g := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ h₁).trans ?_)
  refine (h₁.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g h₂)).trans ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply, Matrix.mulVec_mulVec, hId, Matrix.one_mulVec]

/-- **The unitary of a rotation** on `L²(ℝⁿ)`: `(Uψ)(x) = ψ(Qx)`, a linear isometry equivalence
  with inverse the rotation by `Qᵀ`. -/
noncomputable def rotationL2 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    Lp ℂ 2 (volume : Measure (Fin n → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  have hQ' : Qᵀᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hQ
  { toLinearEquiv := LinearEquiv.ofLinearMap
      (Lp.compMeasurePreservingₗ ℂ _ (rotation_measurePreserving Q hQ))
      (Lp.compMeasurePreservingₗ ℂ _ (rotation_measurePreserving Qᵀ hQ'))
      (LinearMap.ext fun g => rotation_comp_rotation Q Qᵀ _ _ hQ g)
      (LinearMap.ext fun g => rotation_comp_rotation Qᵀ Q _ _ (mul_eq_one_comm.mp hQ) g)
    norm_map' := fun g => Lp.norm_compMeasurePreserving g _ }

end Coelestis.ParticlePhysics
