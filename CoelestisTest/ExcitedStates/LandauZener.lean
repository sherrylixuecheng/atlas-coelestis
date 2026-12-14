import Coelestis.ExcitedStates.LandauZener

/-!
# Tests for ES-09 · Landau–Zener probability

The uncoupled sweep with ℏ = α = 1 has a quadratic phase and unit survival
probability. A synthetic phase-corrected amplitude with nonzero coupling
checks the factor of two in the probability exponent and the absolute sweep
rate for a reversed sweep.
-/

open Filter
open scoped Topology

namespace Coelestis.ExcitedStates.Test

/-- The uncoupled first diabatic channel evolves by a pure phase and survives with probability 1. -/
example : Tendsto
    (fun t : ℝ => Complex.normSq (Complex.exp (((-t ^ 2 / 4 : ℝ) : ℂ) * Complex.I)))
    atTop (𝓝 1) := by
  let phase (t : ℝ) := -t ^ 2 / 4
  let amplitude (t : ℝ) := Complex.exp ((phase t : ℂ) * Complex.I)
  have hScattering : Tendsto
      (fun t => Complex.exp (((-phase t : ℝ) : ℂ) * Complex.I) * amplitude t)
      atTop (𝓝 ((Real.exp (-Real.pi * landauZenerParameter 1 1 0) : ℝ) : ℂ)) := by
    simp [amplitude, ← Complex.exp_add, landauZenerParameter]
  simpa [amplitude, phase] using
    landauZener_survival_probability (coupling := 0) (by norm_num : 0 < (1 : ℝ))
      (by norm_num : (1 : ℝ) ≠ 0) amplitude phase hScattering

/-- A synthetic outgoing coefficient exp(−π/2) at V = ℏ = 1, α = −2 yields exp(−π). -/
example : Tendsto (fun _ : ℝ => Complex.normSq ((Real.exp (-Real.pi / 2) : ℝ) : ℂ))
    atTop (𝓝 (Real.exp (-Real.pi))) := by
  let amplitude : ℝ → ℂ := fun _ => ((Real.exp (-Real.pi / 2) : ℝ) : ℂ)
  have hScattering : Tendsto
      (fun t => Complex.exp ((0 : ℂ) * Complex.I) * amplitude t)
      atTop (𝓝 ((Real.exp (-Real.pi * landauZenerParameter 1 (-2) 1) : ℝ) : ℂ)) := by
    simp [amplitude, landauZenerParameter, abs_neg, div_eq_mul_inv]
  convert landauZener_survival_probability (by norm_num : 0 < (1 : ℝ))
    (by norm_num : (-2 : ℝ) ≠ 0) amplitude (fun _ => 0) hScattering using 3
  norm_num
  ring

end Coelestis.ExcitedStates.Test
