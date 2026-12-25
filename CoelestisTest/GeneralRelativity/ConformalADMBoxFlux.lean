import Coelestis.GeneralRelativity.ConformalADMBoxFlux

/-! Tests for the conformally Euclidean ADM integrand and box flux (GR-16). -/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.GeneralRelativity.ConformalADMBoxFluxTest

open Coelestis.GeneralRelativity

/-- The nonconstant conformal factor `u(x) = x₀²`. -/
def uSq (x : Fin 3 → ℝ) : ℝ := x 0 * x 0

lemma uSq_hasFDerivAt (x : Fin 3 → ℝ) :
    HasFDerivAt uSq (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
      x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
  (hasFDerivAt_apply 0 x).mul (hasFDerivAt_apply 0 x)

/-- Known answer: `∂ᵢ (x₀²) = 2 x₀ δᵢ₀`. -/
lemma partial_uSq (i : Fin 3) :
    conformalPartial uSq i = fun x => if i = 0 then 2 * x 0 else 0 := by
  funext x
  rw [conformalPartial, (uSq_hasFDerivAt x).fderiv]
  fin_cases i <;> simp
  ring

lemma partial_linear (x : Fin 3 → ℝ) : conformalPartial (fun y => 2 * y 0) 0 x = 2 := by
  rw [conformalPartial, ((hasFDerivAt_apply 0 x).const_mul (2 : ℝ)).fderiv]
  simp

lemma partial_const (i : Fin 3) (x : Fin 3 → ℝ) :
    conformalPartial (fun _ => (0 : ℝ)) i x = 0 := by
  simp [conformalPartial]

/-- Known answer: `Δ (x₀²) = 2`. -/
lemma laplacian_uSq (x : Fin 3 → ℝ) : conformalLaplacian uSq x = 2 := by
  simp only [conformalLaplacian, partial_uSq, Fin.sum_univ_three]
  simp [partial_linear, partial_const]

/-- Known answer: a nonzero value of the coordinate derivative, `∂₀ u (3,0,0) = 6`. -/
example : conformalPartial uSq 0 ![3, 0, 0] = 6 := by
  rw [partial_uSq]
  norm_num

lemma uSq_differentiable : Differentiable ℝ uSq := fun x => (uSq_hasFDerivAt x).differentiableAt

/-- Witness of the ADM integrand for `u = x₀²`, direction `0`:
`-8 u³ ∂₀u = -8 x₀⁶ · 2x₀ = -16 x₀⁷`. -/
example (x : Fin 3 → ℝ) :
    (∑ j, conformalPartial (conformalMetricComponent uSq 0 j) j x) -
      ∑ j, conformalPartial (conformalMetricComponent uSq j j) 0 x = -16 * x 0 ^ 7 := by
  rw [conformal_adm_integrand uSq x (uSq_differentiable x) 0, partial_uSq]
  simp [uSq]
  ring

/-- Witness of the box divergence theorem for `u = x₀²` on the unit cube: the
gradient flux equals `∫ Δu = 2 · vol([0,1]³) = 2`. -/
example : conformalBoxFlux (conformalPartial uSq) 0 1 = 2 := by
  have hDiff : ∀ i, Differentiable ℝ (conformalPartial uSq i) := by
    intro i
    rw [partial_uSq]
    fin_cases i <;> simp
    fun_prop
  have hInt : IntegrableOn (conformalLaplacian uSq) (Icc 0 1) := by
    rw [show conformalLaplacian uSq = fun _ => 2 from funext laplacian_uSq]
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  rw [conformal_box_gradient_flux uSq 0 1 zero_le_one hDiff hInt]
  simp [laplacian_uSq, measureReal_def, Real.volume_Icc_pi]

/-- The nonconstant harmonic factor `u(x) = 1 + x₀`, whose Laplacian vanishes. -/
def uLin (x : Fin 3 → ℝ) : ℝ := 1 + x 0

lemma partial_uLin (i : Fin 3) :
    conformalPartial uLin i = fun _ => if i = 0 then 1 else 0 := by
  funext x
  have h : HasFDerivAt uLin
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
    (hasFDerivAt_apply 0 x).const_add 1
  rw [conformalPartial, h.fderiv]
  fin_cases i <;> simp

lemma laplacian_uLin (x : Fin 3 → ℝ) : conformalLaplacian uLin x = 0 := by
  simp only [conformalLaplacian, partial_uLin]
  simp [conformalPartial]

/-- Witness of the linearized mass limit with the nonconstant harmonic factor
`1 + x₀`. Its source mass is zero; a superharmonic factor with integrable,
nonzero Laplacian (such as a smoothed Newtonian potential) would need the full
three-dimensional calculus of its second derivatives, beyond this test. -/
example : 0 ≤ -(∫ x, conformalLaplacian uLin x) / (2 * Real.pi) ∧
    Tendsto (fun n : ℕ =>
      -conformalBoxFlux (conformalPartial uLin) (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) /
        (2 * Real.pi)) atTop (𝓝 (-(∫ x, conformalLaplacian uLin x) / (2 * Real.pi))) := by
  have hLap : conformalLaplacian uLin = 0 := funext laplacian_uLin
  refine conformal_linearized_mass_limit uLin ?_ ?_ ?_
  · intro i
    rw [partial_uLin]
    exact differentiable_const _
  · rw [hLap]
    exact integrable_zero _ _ _
  · intro x
    rw [laplacian_uLin]

end Coelestis.GeneralRelativity.ConformalADMBoxFluxTest
