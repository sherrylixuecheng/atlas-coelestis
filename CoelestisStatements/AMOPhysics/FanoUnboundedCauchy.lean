import CoelestisStatements.AMOPhysics.FanoConditionalPV

/-!
# AM-28 · Cauchy boundary values with an unbounded continuum

The continuum is a measurable subset of the energy line containing a
finite core around the observation energy. A continuous spectral
density has a symmetric principal value on the core and is integrable
on the remainder of the continuum. The unbounded contribution
converges to the ordinary real tail integral by dominated convergence
away from the observation energy. For the imaginary part, continuity
suffices on a symmetric core and the integrable tail contributes zero.

Catalogue: AM-28. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Add the ordinary separated tail to the finite-core Cauchy boundary value. -/
theorem fano_unbounded_cauchy_boundary (a b x P : ℝ) (Ω : Set ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hΩ : MeasurableSet Ω) (hcore : Ioc a b ⊆ Ω)
    (hg : Continuous g) (htail : IntegrableOn g (Ω \ Ioc a b))
    (hPV : fanoFiniteBandPV a b x g P) :
    Tendsto (fun r : ℝ => ∫ u in Ω, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u))
      (𝓝[>] 0) (𝓝 (((P + ∫ u in Ω \ Ioc a b, g u / (x - u) : ℝ) : ℂ) -
        ((Real.pi * g x : ℝ) : ℂ) * I)) := by
  sorry

/-- The imaginary boundary value with continuous core data and an integrable tail. -/
theorem fano_unbounded_cauchy_imag_limit (x D : ℝ) (Ω : Set ℝ) (g : ℝ → ℝ)
    (hD : 0 < D) (hΩ : MeasurableSet Ω) (hcore : Ioc (x - D) (x + D) ⊆ Ω)
    (hg : Continuous g) (htail : IntegrableOn g (Ω \ Ioc (x - D) (x + D))) :
    Tendsto (fun r : ℝ => -((∫ u in Ω, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u)).im))
      (𝓝[>] 0) (𝓝 (Real.pi * g x)) := by
  sorry

end Coelestis.AMOPhysics
