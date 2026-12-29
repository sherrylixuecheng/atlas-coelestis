import CoelestisStatements.Plasma.GradShafranovOpenRegion

/-! The cubic axial flux has a degenerate critical plane and no open flat patch. -/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set

private def cubicFlux (q : ℝ × ℝ) : ℝ := q.2 ^ 3

private def positiveRadius : Set (Fin 3 → ℝ) := {x | 0 < cylRadius x}

private theorem positive_radius_open : IsOpen positiveRadius :=
  isOpen_lt continuous_const (Real.continuous_sqrt.comp (by fun_prop))

private theorem cubic_nonflat :
    ∀ x ∈ positiveRadius, ∀ ε > 0, Metric.ball x ε ⊆ positiveRadius →
      ∃ y ∈ Metric.ball x ε, cubicFlux (cylRadius y, y 2) ≠ cubicFlux (cylRadius x, x 2) := by
  intro x _ ε hε _
  let y := Function.update x 2 (x 2 + ε / 2)
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases hi : i = 2
    · subst i
      simpa [y, abs_of_pos hε] using (show ε / 2 < ε by linarith)
    · simpa [y, Function.update_of_ne hi] using hε
  · have hStrict : StrictMono (fun z : ℝ => z ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
    simpa [cubicFlux, y] using (hStrict (show x 2 < x 2 + ε / 2 by linarith)).ne'

private theorem cubic_fderiv :
    fderiv ℝ cubicFlux = fun z => (3 * z.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  funext z
  unfold cubicFlux
  rw [fderiv_fun_pow 3 (by fun_prop), fderiv_snd]
  norm_num

private theorem cubic_residual (q : ℝ × ℝ) :
    gradShafranovResidual cubicFlux 0 0 1 q = 6 * q.2 := by
  have hRadial : fluxDerivR cubicFlux = 0 := by
    funext z
    simp [fluxDerivR, cubic_fderiv]
  have hAxial : fluxDerivZ cubicFlux = fun z => 3 * z.2 ^ 2 := by
    funext z
    simp [fluxDerivZ, cubic_fderiv]
  unfold gradShafranovResidual
  rw [hRadial, hAxial, gradShafranovOperator]
  simp only [fluxDerivR, fluxDerivZ, fderiv_zero, zero_apply, Pi.zero_apply]
  rw [fderiv_const_mul (by fun_prop), fderiv_fun_pow 2 (by fun_prop), fderiv_snd]
  norm_num
  ring

example :
    let x : Fin 3 → ℝ := ![1, 0, 0]
    x ∈ positiveRadius ∧
      fluxDerivR cubicFlux (cylRadius x, x 2) = 0 ∧
      fluxDerivZ cubicFlux (cylRadius x, x 2) = 0 ∧
      gradShafranovResidual cubicFlux 0 0 1 (cylRadius x, x 2) = 0 ∧
      x ∈ closure {y ∈ positiveRadius |
        fluxDerivR cubicFlux (cylRadius y, y 2) ≠ 0 ∨ fluxDerivZ cubicFlux (cylRadius y, y 2) ≠ 0} := by
  let x : Fin 3 → ℝ := ![1, 0, 0]
  have hRadius : x ∈ positiveRadius := by norm_num [positiveRadius, cylRadius, x]
  have hψ : Differentiable ℝ cubicFlux := by unfold cubicFlux; fun_prop
  refine ⟨hRadius, ?_, ?_, by norm_num [cubic_residual, x],
    gradShafranov_regular_points_dense cubicFlux positiveRadius positive_radius_open hψ
      (fun _ hy => hy) cubic_nonflat hRadius⟩
  · norm_num [fluxDerivR, cubic_fderiv, x]
  · norm_num [fluxDerivZ, cubic_fderiv, x]

example :
    ¬ ∀ x ∈ positiveRadius, ∀ i, crossProduct
      ((1 : ℝ)⁻¹ • partialCurl3 (axisymField cubicFlux 0) x) (axisymField cubicFlux 0 x) i =
        partialDeriv3 (fun _ : Fin 3 → ℝ => 0) x i := by
  have hψ : ContDiff ℝ 2 cubicFlux := by unfold cubicFlux; fun_prop
  intro hBalance
  have hResidual := (gradShafranov_cartesian_iff_on_open_region cubicFlux 0 0 1
    positiveRadius positive_radius_open hψ contDiff_const contDiff_const zero_lt_one
    (fun _ hy => hy) cubic_nonflat).mp hBalance
  let x : Fin 3 → ℝ := ![1, 0, 1]
  have hx : x ∈ positiveRadius := by norm_num [positiveRadius, cylRadius, x]
  have h := hResidual x hx
  norm_num [cubic_residual, x] at h

end Coelestis.Plasma
