import Coelestis.Plasma.LorentzianVelocityScattering

/-!
# Nonzero exponential density history

A unit-width mode with unit wave number and coupling and density
exp(−t) gives a concrete scattering integral at velocity one. The
same history satisfies the hypotheses of velocity L¹ convergence.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.Plasma

example :
    lorentzianScatteringProfile (fun _ => 0) (fun s => Complex.exp (-s)) 1 1 1 1 =
      (-1 / (Complex.I - 1)) * (-(1 : ℂ) / Complex.I * lorentzianEquilibriumDerivative 1 1) := by
  have hPhase (s : ℝ) : Complex.exp (Complex.I * 1 * s * 1) * Complex.exp (-s) =
      Complex.exp ((Complex.I - 1) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hIntegral : (∫ s : ℝ in Ioi (0 : ℝ),
      Complex.exp (Complex.I * 1 * s * 1) * Complex.exp (-s)) = -1 / (Complex.I - 1) := by
    calc
      _ = ∫ s : ℝ in Ioi (0 : ℝ), Complex.exp ((Complex.I - 1) * (s : ℂ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ => hPhase s
      _ = _ := by
        rw [integral_exp_mul_complex_Ioi (by simp : (Complex.I - 1).re < 0)]
        simp
  unfold lorentzianScatteringProfile
  change (0 : ℂ) + (∫ s : ℝ in Ioi (0 : ℝ),
    Complex.exp (Complex.I * 1 * s * 1) * Complex.exp (-s)) * _ = _
  rw [hIntegral]
  simp

example :
    let ρ : ℝ → ℂ := fun s => Complex.exp (-s)
    Tendsto (fun t : ℝ => ∫ v : ℝ,
      ‖Complex.exp (Complex.I * 1 * t * v) *
        lorentzianKineticMode (fun _ => 0) ρ 1 1 1 t v -
          lorentzianScatteringProfile (fun _ => 0) ρ 1 1 1 v‖) atTop (𝓝 0) := by
  let ρ : ℝ → ℂ := fun s => Complex.exp (-s)
  have hc : Continuous ρ := by unfold ρ; fun_prop
  have hInt : IntegrableOn ρ (Ioi 0) := by
    simpa [ρ] using integrableOn_exp_mul_complex_Ioi (by simp : (-1 : ℂ).re < 0) 0
  exact (lorentzian_velocity_scattering (fun _ => 0) ρ 1 1 1 (by norm_num) hc
    (by simp) hInt).2.2

end Coelestis.Plasma
