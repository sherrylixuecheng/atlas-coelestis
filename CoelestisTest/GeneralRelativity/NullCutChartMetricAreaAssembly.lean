import Coelestis.GeneralRelativity.NullCutChartMetricAreaAssembly

/-! # GR-27 · Orientation-reversing label dilation with non-unit Jacobian -/

set_option autoImplicit false

open Filter Matrix Coelestis.GeneralRelativity
open scoped Topology

private noncomputable def lineChart : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, 0]

private noncomputable def reverseDilation : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  (-2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

private def flatMetric (_ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- The transition has signed Jacobian −2 and doubles the cut density. -/
example : reverseDilation.det = -2 ∧
    Real.sqrt (nullCutGraphMetric flatMetric (lineChart ∘ reverseDilation) 0).det = 2 := by
  have hMatrix : LinearMap.toMatrix' reverseDilation.toLinearMap = !![-2] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [LinearMap.toMatrix'_apply, reverseDilation]
  have hDet : reverseDilation.det = -2 := by
    change LinearMap.det reverseDilation.toLinearMap = -2
    rw [← LinearMap.det_toMatrix', hMatrix, Matrix.det_fin_one]; rfl
  have hMetric : nullCutGraphMetric flatMetric lineChart (reverseDilation 0) = 1 := by
    unfold nullCutGraphMetric
    simp only [ContinuousLinearMap.fderiv, flatMetric, Matrix.mul_one]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [lineChart, Matrix.mul_apply, Matrix.cons_val, Fin.sum_univ_two, Matrix.one_apply,
      Function.swap]
  have hFactor : (lineChart ∘ reverseDilation) =ᶠ[𝓝 (0 : Fin 1 → ℝ)]
      lineChart ∘ reverseDilation := Filter.EventuallyEq.rfl
  refine ⟨hDet, ?_⟩
  rw [null_cut_chart_density_reparam flatMetric hFactor lineChart.differentiableAt
    reverseDilation.differentiableAt, ContinuousLinearMap.fderiv, hDet, hMetric]
  norm_num
