import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# AM-82.1 · Continuity does not ensure a finite Cauchy boundary value

The strictly positive density below is continuous on the real line. On the symmetric
band `[-1, 1]` the constant part cancels in the real Cauchy integral at zero. The
one-sided logarithmic increment gives an unbounded negative real part as the
imaginary regulator decreases to zero.

This is a counterexample to dropping the integrable-secant hypothesis from
`fano_band_boundary_dini` while retaining only continuity. The density difference
is one-sided, so the symmetry of the band alone does not remove the singularity.

Catalogue: AM-82.1 (counterexample to a strengthening of AM-28). Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Positive density with a one-sided logarithmic increment at zero. -/
noncomputable def fanoLogCuspDensity (u : ℝ) : ℝ :=
  if 0 < u then 1 + (1 - Real.log (min u 1))⁻¹ else 1

/-- A continuous positive spectral density can lack a finite Cauchy boundary
value at an interior point of a compact band. -/
theorem fano_continuous_density_no_boundary :
    Continuous fanoLogCuspDensity ∧ (∀ u : ℝ, 0 < fanoLogCuspDensity u) ∧
      ¬ ∃ L : ℂ, Tendsto
        (fun r : ℝ => ∫ u in (-1 : ℝ)..1, (fanoLogCuspDensity u : ℂ) / ((r : ℂ) * I - u))
        (𝓝[>] 0) (𝓝 L) := by
  sorry

end Coelestis.AMOPhysics
