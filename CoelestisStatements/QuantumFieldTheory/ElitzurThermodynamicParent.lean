import CoelestisStatements.QuantumFieldTheory.HiggsElitzurRadialMode
import CoelestisStatements.QuantumFieldTheory.HaarGaugeSourceRemoval
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# QF-29 · Radial matter thermodynamic accumulation and source removal

The common configuration space has a compact metric component and countably
many real radial coordinates. Uniform finite first-moment bounds for each
coordinate give tightness by Markov's inequality on a compact product box.
For embedded finite-volume radial Higgs laws this produces actual weak
thermodynamic accumulation states at each requested source. The existing
volume-uniform extensive-source estimate passes to every such state. Along
sources tending to zero it forces the expectation of every bounded continuous
Haar-centred observable to vanish, including at every subsequent weak
accumulation state. The embedding, coordinate moment bounds and identification
with the finite-volume laws are explicit inputs.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Sitewise first-moment bounds control the weak closure of a family of laws
on a compact component times a countable real product. -/
theorem elitzur_radial_moment_weak_compact {I : Type*}
    (states : I → ProbabilityMeasure (K × (ℕ → ℝ))) (C : ℕ → ℝ≥0)
    (hMoment : ∀ i k, (∫⁻ x, ENNReal.ofReal |x.2 k| ∂(states i : Measure (K × (ℕ → ℝ)))) ≤ C k) :
    IsCompact (closure (range states)) := by
  sorry

/-- The embedded finite-volume radial Higgs laws have weak accumulation states
at each fixed source. Every choice of those states has vanishing Haar-centred
expectations as the sources go to zero. Its weakly convergent subsequences
produce zero-source accumulation states with the same vanishing property. -/
theorem radial_higgs_elitzur_thermodynamic_parent {g : GaugeGroup}
    [MulAction g.image (K × (ℕ → ℝ))]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hLam : ∀ n, 0 < lam n) (hSource : Tendsto h atTop (𝓝 0))
    (embed : ∀ n, Configuration g (L n) × (Site (L n) → RadialHiggsValue g) → K × (ℕ → ℝ))
    (hEmbed : ∀ n a p, embed n (higgsLocalTransform (v n) a p) = a • embed n p)
    (hMeas : ∀ n, Measurable (embed n))
    (states : ℕ → ℕ → ProbabilityMeasure (K × (ℕ → ℝ)))
    (hLaw : ∀ j n (A : (K × (ℕ → ℝ)) →ᵇ ℝ),
      (∫ x, A x ∂(states j n : Measure (K × (ℕ → ℝ)))) =
        higgsSourcedExpectation ν (radialHiggsMeasure ν τ) (β n) (h j)
          (radialHiggsAction (κ n) (lam n)) (fun p => wilsonLinkSource p.1) (A ∘ embed n))
    (C : ℕ → ℝ≥0)
    (hMoment : ∀ j n k, (∫⁻ x, ENNReal.ofReal |x.2 k| ∂(states j n : Measure (K × (ℕ → ℝ)))) ≤ C k) :
    let Acc := fun j (ω : ProbabilityMeasure (K × (ℕ → ℝ))) =>
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
        Tendsto (states j ∘ φ) atTop (𝓝 ω)
    (∀ j, ∃ ω, Acc j ω) ∧
    ∀ (ω : ℕ → ProbabilityMeasure (K × (ℕ → ℝ))), (∀ j, Acc j (ω j)) →
      (∀ A : (K × (ℕ → ℝ)) →ᵇ ℝ, (∀ x, (∫ a, A (a • x) ∂ν) = 0) →
        Tendsto (fun j => ∫ x, A x ∂(ω j : Measure (K × (ℕ → ℝ)))) atTop (𝓝 0)) ∧
      (∃ (ω₀ : ProbabilityMeasure (K × (ℕ → ℝ))) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
      ∀ (ω₀ : ProbabilityMeasure (K × (ℕ → ℝ))) (ψ : ℕ → ℕ), StrictMono ψ →
        Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
        ∀ A : (K × (ℕ → ℝ)) →ᵇ ℝ, (∀ x, (∫ a, A (a • x) ∂ν) = 0) →
          (∫ x, A x ∂(ω₀ : Measure (K × (ℕ → ℝ)))) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
