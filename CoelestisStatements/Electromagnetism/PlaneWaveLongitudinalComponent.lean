import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Longitudinal component of a vacuum plane wave (EL-49)

For a smooth electric profile E(phase), each spatial derivative contributes
its corresponding wave-covector coefficient. Gauss's vacuum equation then
makes the longitudinal profile constant. One zero longitudinal datum
eliminates this constant and yields transversality at every phase.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

/-- Vacuum divergence fixes the longitudinal component of a plane wave across phases. -/
theorem plane_wave_longitudinal_constant {n : ℕ} (k : Fin n → ℝ)
    (E : Fin n → ℝ → ℝ) (hE : ∀ i, Differentiable ℝ (E i))
    (hGauss : ∀ z : ℝ, (∑ i, deriv (fun t : ℝ => E i (z + k i * t)) 0) = 0) :
    ∀ z z' : ℝ, (∑ i, k i * E i z) = ∑ i, k i * E i z'  := by
  sorry

end Coelestis.Electromagnetism
