import CoelestisStatements.ContinuumMechanics.RayleighBenardModeDecay
import CoelestisStatements.ContinuumMechanics.RayleighBenardProfileDecay

/-!
# Critical fundamental-mode evolution (FL-20 supplement)

At the free–free neutral curve the linear two-amplitude equations conserve
the weighted combination `W + Pr * a * T`. The difference `W - a * T`
decays with rate `(Pr + 1) * a`. These formulas give the stationary
component and the transient component of the fundamental vertical sine
projection at the minimizing horizontal wavenumber. The result assumes a
solution of the projected evolution equations and is restricted to its
fundamental mode.

Background: Rayleigh (1916), DOI 10.1080/14786441608635602.
-/

namespace Coelestis.ContinuumMechanics

set_option autoImplicit false

/-- On the neutral curve the modal system has one conserved combination and
one exponentially decaying combination. -/
theorem rayleigh_benard_critical_mode_evolution
    (a Pr : ℝ) (W T : ℝ → ℝ) (hW : Continuous W) (hT : Continuous T)
    (hWD : ∀ t > 0, HasDerivAt W (-(Pr * a) * W t + Pr * a ^ 2 * T t) t)
    (hTD : ∀ t > 0, HasDerivAt T (-a * T t + W t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    W t + Pr * a * T t = W 0 + Pr * a * T 0 ∧
      W t - a * T t = (W 0 - a * T 0) * Real.exp (-((Pr + 1) * a) * t) := by
  sorry

/-- The fundamental projected mode at the free–free critical wavenumber
obeys the exact conserved and transient formulas. -/
theorem rayleigh_benard_critical_fundamental_evolution (Pr : ℝ) (w θ : ℝ → ℝ → ℝ)
    (hEvol : RayleighBenardProjectedEvolution (Real.pi / Real.sqrt 2) Pr
      (27 * Real.pi ^ 4 / 4) w θ)
    (t : ℝ) (ht : 0 ≤ t) :
    let a := (Real.pi / Real.sqrt 2) ^ 2 + Real.pi ^ 2
    let W := fun s => rayleighSineCoefficient 1 (w s)
    let T := fun s => rayleighSineCoefficient 1 (θ s)
    W t + Pr * a * T t = W 0 + Pr * a * T 0 ∧
      W t - a * T t = (W 0 - a * T 0) * Real.exp (-((Pr + 1) * a) * t) := by
  sorry

end Coelestis.ContinuumMechanics
