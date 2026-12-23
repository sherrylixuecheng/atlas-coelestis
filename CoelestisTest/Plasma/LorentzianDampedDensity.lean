import Coelestis.Plasma.LorentzianDampedDensity

/-! Tests for PL-61 (damped charge density for an equilibrium-shaped Lorentzian perturbation;
module docstring says PL-08).

Gap: no nonzero solution of the linearized kinetic equation is constructed. The headline
theorem is applied with nonzero width, wave number and plasma frequency (`w = k = ω = 1`)
to the zero distribution with amplitude `C = 0`, which discharges every hypothesis; the
Volterra step is also checked on zero data and through its value at `t = 0`. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Coelestis.Elasticity MeasureTheory

/-- Known answer: the normalized Lorentzian of width 1 has peak value `1/π`. -/
example : pnLorentzianSlope 1 0 = ((Real.pi⁻¹ : ℝ) : ℂ) := by
  simp [pnLorentzianSlope]

/-- Known answer: the Lorentzian equilibrium has zero slope at zero velocity. -/
example : lorentzianEquilibriumDerivative 1 0 = 0 := by
  simp [lorentzianEquilibriumDerivative]

/-- `lorentzian_kinetic_density_damping` at `w = k = ω = 1`, `C = 0`, `t = 2`, with every
hypothesis discharged for the zero distribution. -/
example :=
  lorentzian_kinetic_density_damping (fun _ _ => (0 : ℂ)) 1 1 1 0
    one_pos one_ne_zero one_ne_zero
    (fun v => by simp)
    (by simp only [integral_zero]; exact continuous_const)
    (fun v s _ => by simpa using hasDerivAt_const s (0 : ℂ))
    (fun t _ => by simp)
    (fun t _ => by simp)
    2 (by norm_num)

example (t : ℝ) (ht : 0 ≤ t) :
    (0 : ℂ) = (Real.exp (-1 * t) : ℂ) * 0 * (Real.cos (1 * t) : ℂ) :=
  lorentzian_volterra_density (fun _ => 0) 1 1 0 continuous_const (by norm_num)
    (fun _ _ => by simp) t ht

/-- Known answer: any solution of the Volterra law starts at its amplitude. -/
example (ρ : ℝ → ℂ) (a ω : ℝ) (C : ℂ) (hCont : Continuous ρ) (hω : ω ≠ 0)
    (hLaw : ∀ t : ℝ, 0 ≤ t → ρ t = (Real.exp (-a * t) : ℂ) * C +
        ∫ s in (0 : ℝ)..t, (-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
          (Real.exp (-a * (t - s)) : ℂ) * ρ s) :
    ρ 0 = C := by
  simpa using lorentzian_volterra_density ρ a ω C hCont hω hLaw 0 le_rfl

end CoelestisTest.Plasma
