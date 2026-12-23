import Coelestis.Electromagnetism.KirchhoffBoxGreenIdentity

/-! EL-10 checks for an axis vector and the zero Green current of constant fields. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Set MeasureTheory

example (i : Fin 3) : kirchhoffBoxAxis (n := 2) i i = 1 := by
  simp [kirchhoffBoxAxis]

example :
    (∫ _ in Icc (0 : Fin 3 → ℝ) 1, (0 : ℂ)) =
      ∑ i : Fin 3, ((∫ _ in Icc ((0 : Fin 3 → ℝ) ∘ i.succAbove)
        ((1 : Fin 3 → ℝ) ∘ i.succAbove), (0 : ℂ)) -
        ∫ _ in Icc ((0 : Fin 3 → ℝ) ∘ i.succAbove)
          ((1 : Fin 3 → ℝ) ∘ i.succAbove), (0 : ℂ)) := by
  have h := kirchhoff_box_green_identity (n := 2) 0 1
    (fun i => by simp) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun x => hasFDerivAt_const (1 : ℂ) x)
    (fun x => hasFDerivAt_const (0 : ℂ) x)
    (fun _ x => by simpa using hasFDerivAt_const (0 : ℂ) x)
    (fun _ x => by simpa using hasFDerivAt_const (0 : ℂ) x)
    (by simp)
  simpa using h

/-! ### Non-degenerate witness: a plane wave against a linear field

`u(x) = e^{i k x₀}` with `k = 1` and `g(x) = x₁` on the unit cube. Here `Δg = 0` and
`Δu = -u`, so the volume side is `∫ x₁ e^{i x₀}`, which is non-zero; the flux of `u ∂g - g ∂u`
crosses the faces `x₀ = 0, 1` and `x₁ = 0, 1`. -/

/-- The phase `x ↦ i x₀`. -/
private noncomputable def phase : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0))

/-- The linear field `x ↦ x₁`. -/
private noncomputable def lin : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)

private noncomputable def wave : (Fin 3 → ℝ) → ℂ := fun x => Complex.exp (phase x)

private noncomputable def dwave (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.exp (phase x) • phase

private noncomputable def ddwave (i : Fin 3) (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  phase (kirchhoffBoxAxis i) • Complex.exp (phase x) • phase

/-- Known answer: the second derivatives of the wave sum to `-u`, i.e. `Δu + u = 0`. -/
example (x : Fin 3 → ℝ) : (∑ i, ddwave i x (kirchhoffBoxAxis i)) = -wave x := by
  simp [ddwave, wave, phase, kirchhoffBoxAxis, Fin.sum_univ_three, Pi.single_apply]
  linear_combination Complex.exp (Complex.I * ((x 0 : ℝ) : ℂ)) * Complex.I_sq

private theorem wave_hasFDerivAt (x : Fin 3 → ℝ) : HasFDerivAt wave (dwave x) x :=
  phase.hasFDerivAt.cexp

private theorem dwave_hasFDerivAt (i : Fin 3) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y => dwave y (kirchhoffBoxAxis i)) (ddwave i x) x := by
  have h := (phase.hasFDerivAt (x := x)).cexp.mul_const (phase (kirchhoffBoxAxis i))
  unfold ddwave
  convert h using 1
  · funext y
    simp [dwave]

private theorem ddwave_apply (i : Fin 3) (x v : Fin 3 → ℝ) :
    ddwave i x v = phase (kirchhoffBoxAxis i) * (Complex.exp (phase x) * phase v) := rfl

private theorem integrand_continuous :
    Continuous (fun x : Fin 3 → ℝ =>
      wave x * (∑ i, (0 : (Fin 3 → ℝ) →L[ℝ] ℂ) (kirchhoffBoxAxis i)) -
        lin x * (∑ i, ddwave i x (kirchhoffBoxAxis i))) := by
  simp only [ddwave_apply]
  exact ((Complex.continuous_exp.comp phase.continuous).mul continuous_const).sub
    (lin.continuous.mul (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Complex.continuous_exp.comp phase.continuous).mul continuous_const)))

/-- Green's identity on the unit cube for the plane wave and the linear field. -/
example :
    let flux := fun i x => wave x * lin (kirchhoffBoxAxis i) - lin x * dwave x (kirchhoffBoxAxis i)
    (∫ x in Icc (0 : Fin 3 → ℝ) 1, wave x * (∑ i, (0 : (Fin 3 → ℝ) →L[ℝ] ℂ) (kirchhoffBoxAxis i)) -
        lin x * (∑ i, ddwave i x (kirchhoffBoxAxis i))) =
      ∑ i : Fin 3,
        ((∫ z in Icc ((0 : Fin 3 → ℝ) ∘ i.succAbove) ((1 : Fin 3 → ℝ) ∘ i.succAbove),
            flux i (Fin.insertNth i ((1 : Fin 3 → ℝ) i) z)) -
         ∫ z in Icc ((0 : Fin 3 → ℝ) ∘ i.succAbove) ((1 : Fin 3 → ℝ) ∘ i.succAbove),
            flux i (Fin.insertNth i ((0 : Fin 3 → ℝ) i) z)) :=
  kirchhoff_box_green_identity (n := 2) 0 1 (fun i => by simp) wave lin dwave (fun _ => lin)
    ddwave (fun _ _ => 0) wave_hasFDerivAt (fun x => lin.hasFDerivAt)
    dwave_hasFDerivAt (fun _ x => hasFDerivAt_const _ x)
    integrand_continuous.integrableOn_Icc

end Coelestis.Electromagnetism
