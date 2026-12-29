import Coelestis.GeneralRelativity.NullCutVariableGraphAreaAssembly

/-! # GR-27 · A tilted cut of a flat null hyperplane -/

set_option autoImplicit false

open Matrix Coelestis.GeneralRelativity

private noncomputable def flatFamily : ((Fin 2 → ℝ) × ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![
    ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ,
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ),
    (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ),
    ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ]

private def flatMetric (_ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

private noncomputable def tiltedTime (y : Fin 2 → ℝ) : ℝ := y 0 + 2

/-- A cut-time derivative of one adds the affine generator to the first cut
tangent. Its Minkowski Gram matrix still equals the two-dimensional identity. -/
example :
    fderiv ℝ tiltedTime 0 (Pi.single 0 1) = 1 ∧
    nullCutGraphMetric flatMetric (fun y => flatFamily (y, tiltedTime y)) 0 = 1 := by
  let k : Fin 4 → ℝ := ![1, 0, 0, 1]
  let E : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 1, 0; 0, 1; 0, 0]
  let proj : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have ht : HasFDerivAt tiltedTime proj 0 := by
    change HasFDerivAt (fun y => proj y + 2) proj 0
    exact proj.hasFDerivAt.add_const (2 : ℝ)
  have hFlow : HasDerivAt (fun r => flatFamily (0, r)) k (tiltedTime 0) := by
    have hPath : HasDerivAt (fun r : ℝ => ((0 : Fin 2 → ℝ), r)) (0, 1) (tiltedTime 0) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hK : flatFamily (0, 1) = k := by
      funext a
      fin_cases a <;> simp [flatFamily, k]
    rw [← hK]
    exact flatFamily.hasFDerivAt.comp_hasDerivAt _ hPath
  have hScreen : generatorScreenJacobian flatFamily (0, tiltedTime 0) = E := by
    ext a A
    simp only [generatorScreenJacobian, Matrix.of_apply, ContinuousLinearMap.fderiv]
    fin_cases a <;> fin_cases A <;> simp [flatFamily, E, Matrix.cons_val]
  have hSymm : (flatMetric (flatFamily (0, tiltedTime 0)))ᵀ =
      flatMetric (flatFamily (0, tiltedTime 0)) := by simp [flatMetric]
  have hNull : k ⬝ᵥ (flatMetric (flatFamily (0, tiltedTime 0)) *ᵥ k) = 0 := by
    norm_num [flatMetric, k, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four, Matrix.cons_val]
  have hOrth (A : Fin 2) :
      k ⬝ᵥ (flatMetric (flatFamily (0, tiltedTime 0)) *ᵥ
        (generatorScreenJacobian flatFamily (0, tiltedTime 0))ᵀ A) = 0 := by
    rw [hScreen]
    fin_cases A <;> norm_num [flatMetric, k, E, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, Fin.sum_univ_four, Matrix.cons_val]
  refine ⟨by rw [ht.fderiv]; simp [proj], ?_⟩
  rw [null_cut_graph_metric_eq_screen flatFamily tiltedTime 0 flatMetric k
    flatFamily.differentiableAt ht.differentiableAt hFlow hSymm hNull hOrth, hScreen]
  ext A B
  fin_cases A <;> fin_cases B <;> norm_num [flatMetric, E, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_four, Matrix.cons_val]
