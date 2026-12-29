import Coelestis.GeneralRelativity.NullCutAtlasGraphAreaAssembly

/-! # GR-27 · A tilted null cut in two ambient coordinate systems -/

set_option autoImplicit false

open Filter Matrix Coelestis.GeneralRelativity
open scoped Topology

private noncomputable def family : ((Fin 1 → ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![
    ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ,
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ),
    ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ]

private noncomputable def time : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private noncomputable def cut₁ : (Fin 1 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  family.comp ((ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).prod time)

private def P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 1]

private noncomputable def transition : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.mulVecLin P).toContinuousLinearMap

private def flat (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]

private noncomputable def scaledFlat (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1 / 4, 1]

/-- The cut-time slope is one and the actual Gram metric is the identity in
both charts, even though the second ambient chart doubles a coordinate. -/
example : fderiv ℝ time 0 (Pi.single 0 1) = 1 ∧
    nullCutGraphMetric flat cut₁ 0 = 1 ∧
    nullCutGraphMetric scaledFlat (transition ∘ cut₁) 0 = 1 := by
  have hMetric : flat (cut₁ 0) = Pᵀ * scaledFlat (transition (cut₁ 0)) * P := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [flat, scaledFlat, P, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three, Matrix.cons_val]
  have hChart :
      nullCutGraphMetric scaledFlat (transition ∘ cut₁) 0 = nullCutGraphMetric flat cut₁ 0 :=
    null_cut_graph_metric_ambient_chart_invariant cut₁.differentiableAt transition.hasFDerivAt
      Filter.EventuallyEq.rfl hMetric
  have hGram : nullCutGraphMetric flat cut₁ 0 = 1 := by
    unfold nullCutGraphMetric
    simp only [ContinuousLinearMap.fderiv]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [cut₁, family, time, flat, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.cons_val, Fin.sum_univ_three, Matrix.one_apply, Function.swap]
  refine ⟨?_, hGram, hChart.trans hGram⟩
  simp [ContinuousLinearMap.fderiv, time]
