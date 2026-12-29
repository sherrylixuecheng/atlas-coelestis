import CoelestisStatements.Response.RosenfeldKuboResponse
import CoelestisStatements.AMOPhysics.FanoBandBoundary

/-!
# RS-14 · Complex detector-band boundary of the switched microscopic response

Use the actual complex quadrature trace of a finite Hamiltonian with
Hermitian dipoles. A continuous real detector weights the trace on a finite
band containing both frequencies of each transition. Assume a common
bounded secant slope at those frequencies. After the infinite-window limit,
the positive-switch response tested on the band converges to the two
phase-sensitive complex boundary values. They combine the real
pole-deleted band principal value and the signed point mass. The proof
transports the AM-52 scalar Cauchy boundary through conjugation and the
finite spectral sum. The pole-deleted limit uses the subtracted detector
and the logarithmic antiderivative of the constant contribution.

Catalogue ID RS-14. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BigOperators ComplexConjugate

namespace Coelestis.Response

open Coelestis.AMOPhysics

/-- The equal-radius pole-deleted detector integral has the AM-52 shift
with denominator c − ω. -/
theorem rosenfeld_bandShift_pole_deleted
    (a b c L : ℝ) (φ : ℝ → ℝ) (ha : a < c) (hb : c < b)
    (hφ : Continuous φ) (hL : 0 ≤ L)
    (hSecant : ∀ ω ∈ Icc a b, |φ ω - φ c| ≤ L * |c - ω|) :
    Tendsto (fun ε : ℝ =>
      (∫ ω in a..c - ε, φ ω / (c - ω)) +
        ∫ ω in c + ε..b, φ ω / (c - ω)) (𝓝[>] (0 : ℝ))
      (𝓝 (fanoBandShift a b c φ)) := by
  sorry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive-switch limit of the actual complex long-window trace,
integrated against a real detector on the band. Both transition frequencies
use the principal value with denominator c − ω. -/
theorem rosenfeld_switched_trace_band_boundary
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (hμ : ∀ j, (μ j).IsHermitian) (hm : ∀ j, (m j).IsHermitian)
    (a b L : ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) (hL : 0 ≤ L)
    (hPoles : ∀ n ≠ g, e n - e g ∈ Ioo a b ∧ -(e n - e g) ∈ Ioo a b)
    (hSecant : ∀ n ≠ g, ∀ ω ∈ Icc a b,
      |φ ω - φ (e n - e g)| ≤ L * |e n - e g - ω| ∧
        |φ ω - φ (-(e n - e g))| ≤ L * |-(e n - e g) - ω|) :
    (∀ η > 0, ∀ ω : ℝ,
      Tendsto (rosenfeldSwitchedTrace e μ m g η ω) atTop
        (𝓝 (rosenfeldDampedTrace e μ m g η ω))) ∧
    Tendsto (fun η => ∫ ω in a..b, (φ ω : ℂ) * rosenfeldDampedTrace e μ m g η ω)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ n ∈ Finset.univ.erase g,
        let q : ℂ := ∑ j, μ j g n * m j n g
        let d := e n - e g
        q * ((fanoBandShift a b d φ : ℂ) + (Real.pi * φ d : ℝ) * Complex.I) -
          conj q * ((fanoBandShift a b (-d) φ : ℂ) + (Real.pi * φ (-d) : ℝ) * Complex.I))) := by
  sorry

end Coelestis.Response
