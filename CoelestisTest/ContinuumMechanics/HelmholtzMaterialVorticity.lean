import Coelestis.ContinuumMechanics.HelmholtzMaterialVorticity

/-!
# Tests for FL-07 · material transport of vorticity

**Witness.** A simple shear flow `u = (y, 0, 0)` has the constant, nonzero, nilpotent velocity
gradient `A = E₀₁`. The stretching equation `ω' = A ω` is solved by `ω(t) = (2 + 3t, 3, 5)`,
and the inverse deformation gradient `K(t) = exp(−tA) = I − tA` obeys `K' = −K A`. Both
hypotheses hold with genuinely time-dependent `K` and `ω`.

**Known answer.** The pulled-back vorticity `K(t) ω(t)` is constant and equals `ω(0) = (2, 3, 5)`.

For `helmholtz_preserves_zero_vorticity`, the hypotheses `ω(s) = 0` together with the stretching
equation force `ω ≡ 0`, so its vorticity is necessarily zero; `K`, `A` and the left inverse
`B = I + tA` are the non-trivial shear data.
-/

namespace Coelestis.ContinuumMechanics.HelmholtzMaterialVorticityTest

open Coelestis.ContinuumMechanics

/-- Inverse deformation gradient of simple shear, `K(t) = I − t E₀₁`. -/
private def Kt (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -t, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Constant velocity gradient of simple shear `u = (y, 0, 0)`. -/
private def At (_ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]

/-- Stretched vorticity `ω(t) = (I + tA) (2, 3, 5)`. -/
private def ωt (t : ℝ) : Fin 3 → ℝ := ![2 + 3 * t, 3, 5]

private lemma hK : ∀ t i j, HasDerivAt (fun s => Kt s i j) (-(Kt t * At t) i j) t := by
  intro t i j
  fin_cases i <;> fin_cases j <;>
    simp [Kt, At, Matrix.mul_apply, Fin.sum_univ_three, hasDerivAt_neg, hasDerivAt_const]

private lemma hω : ∀ t j, HasDerivAt (fun s => ωt s j) ((At t).mulVec (ωt t) j) t := by
  intro t j
  fin_cases j <;> simp [ωt, At, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hasDerivAt_const]
  simpa using ((hasDerivAt_id t).const_mul 3).const_add 2

/-- **Witness and known answer.** At `t = 2` the stretched vorticity is `(8, 3, 5)`, yet its
pull-back is the initial vorticity `(2, 3, 5)`. -/
example : ωt 2 = ![8, 3, 5] ∧ (Kt 2).mulVec (ωt 2) = ![2, 3, 5] := by
  constructor
  · ext i; fin_cases i <;> norm_num [ωt]
  · rw [helmholtz_material_vorticity Kt At ωt hK hω 0 2]
    ext i; fin_cases i <;> simp [Kt, ωt, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Left inverse of `K(2)`: `B = I + 2A`. -/
private def B2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 2, 0], ![0, 1, 0], ![0, 0, 1]]

private lemma B2_inv : B2 * Kt 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B2, Kt, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Witness (zero vorticity).** Under the same shear, the non-identity left inverse `B2`
satisfies `hinv`; a particle irrotational at `s = 0` stays irrotational at `t = 2`. (The
hypotheses force `ω ≡ 0`, so the conclusion itself is necessarily the zero vector.) -/
example : B2 * Kt 2 = 1 ∧ B2 ≠ 1 ∧ (fun (_ : ℝ) (_ : Fin 3) => (0 : ℝ)) 2 = 0 := by
  refine ⟨B2_inv, ?_, ?_⟩
  · intro h; have := congrFun (congrFun h 0) 1; simp [B2] at this
  · refine helmholtz_preserves_zero_vorticity Kt At (fun _ _ => 0) hK ?_ 0 2 B2 B2_inv rfl
    intro t j; simpa [Matrix.mulVec, dotProduct] using hasDerivAt_const t (0 : ℝ)

end Coelestis.ContinuumMechanics.HelmholtzMaterialVorticityTest
