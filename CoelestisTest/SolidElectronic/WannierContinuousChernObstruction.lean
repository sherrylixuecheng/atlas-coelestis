import Coelestis.SolidElectronic.WannierContinuousChernObstruction

/-! # Constant unit section on a square cell. -/
set_option autoImplicit false
namespace Coelestis.SolidElectronic

open MeasureTheory Set

example : (∫ k in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), berryConnectionCurl
    (berrySectionConnection (fun _ : Unit => fun _ => 1) (1, 0))
    (berrySectionConnection (fun _ : Unit => fun _ => 1) (0, 1)) k) = 0 := by
  apply berry_periodic_section_curvature_zero
  · exact ⟨by norm_num, by norm_num⟩
  · intro i
    exact contDiff_const
  · intros
    rfl
  · intros
    rfl

/-- A non-constant periodic section on the unit cell:
`u(k) = (cos(2π kₓ) e^{2πi k_y}, sin(2π kₓ))`, smooth and equal on opposite edges. By hand its
connection is `Aₓ = 0`, `A_y = 2π cos²(2π kₓ)`, so the Berry curvature `−4π² sin(4π kₓ)` is not
identically zero; the theorem's vanishing total flux is a cancellation over the cell. -/
private noncomputable def twistSection : Fin 2 → ℝ × ℝ → ℂ :=
  ![fun k => (Real.cos (2 * Real.pi * k.1) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k.2),
    fun k => (Real.sin (2 * Real.pi * k.1) : ℂ)]

example : (∫ k in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), berryConnectionCurl
    (berrySectionConnection twistSection (1, 0))
    (berrySectionConnection twistSection (0, 1)) k) = 0 := by
  apply berry_periodic_section_curvature_zero
  · exact ⟨by norm_num, by norm_num⟩
  · intro i
    fin_cases i
    · show ContDiff ℝ 2 (fun k : ℝ × ℝ => ((Real.cos (2 * Real.pi * k.1) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k.2))
      exact (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))).mul
        (((Complex.contDiff_exp : ContDiff ℂ 2 Complex.exp).restrict_scalars ℝ).comp
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
    · show ContDiff ℝ 2 (fun k : ℝ × ℝ => ((Real.sin (2 * Real.pi * k.1) : ℝ) : ℂ))
      exact Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  · intro i y
    fin_cases i <;> simp [twistSection]
  · intro i x
    fin_cases i <;> simp [twistSection]

end Coelestis.SolidElectronic
