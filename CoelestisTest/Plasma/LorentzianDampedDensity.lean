import Coelestis.Plasma.LorentzianDampedDensity

/-! Zero data and a zero initial time check for PL-08. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma

example (t : ℝ) (ht : 0 ≤ t) :
    (0 : ℂ) = (Real.exp (-1 * t) : ℂ) * 0 * (Real.cos (1 * t) : ℂ) :=
  lorentzian_volterra_density (fun _ => 0) 1 1 0 continuous_const (by norm_num)
    (fun _ _ => by simp) t ht

example (ρ : ℝ → ℂ) (a ω : ℝ) (C : ℂ) (hCont : Continuous ρ) (hω : ω ≠ 0)
    (hLaw : ∀ t : ℝ, 0 ≤ t → ρ t = (Real.exp (-a * t) : ℂ) * C +
        ∫ s in (0 : ℝ)..t, (-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
          (Real.exp (-a * (t - s)) : ℂ) * ρ s) :
    ρ 0 = C := by
  simpa using lorentzian_volterra_density ρ a ω C hCont hω hLaw 0 le_rfl

end CoelestisTest.Plasma
