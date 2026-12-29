import PhyslibAlpha.ClassicalFieldTheory.WaveEquation.Kirchhoff.Propagator
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# EL-16 · Classical three-dimensional Kirchhoff Cauchy evolution

For arbitrary complex displacement of class (C^3) and velocity of class (C^2) on
three-dimensional Euclidean space and a positive speed, Physlib's normalized
spherical-mean Kirchhoff formula is jointly (C^2). It assumes the prescribed initial
displacement and velocity and satisfies the wave equation pointwise for all real times.
The proof uses compact parameter integration, spatial localization and smoothing.
-/

set_option autoImplicit false

open WaveEquation.Kirchhoff
open scoped Laplacian

namespace Coelestis.Electromagnetism

/-- The three-dimensional Kirchhoff evolution is a classical solution for arbitrary (C^3)
displacement and (C^2) velocity. -/
theorem kirchhoff_classical_cauchy_problem {c : ℝ} (hc : 0 < c) {a b : Space 3 → ℂ}
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (Function.uncurry (waveEvolution c a b)) ∧
      (∀ x, waveEvolution c a b 0 x = a x) ∧
      (∀ x, HasDerivAt (fun t => waveEvolution c a b t x) (b x) 0) ∧
      ∀ t x, HasDerivAt (fun τ => deriv (fun s => waveEvolution c a b s x) τ)
        ((c : ℂ) ^ 2 * Δ (waveEvolution c a b t) x) t := by
  sorry

end Coelestis.Electromagnetism
