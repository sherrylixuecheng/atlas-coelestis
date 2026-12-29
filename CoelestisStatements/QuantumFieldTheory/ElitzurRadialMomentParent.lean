import CoelestisStatements.QuantumFieldTheory.ElitzurRadialEmbedding

/-!
# QF-29 · Uniform radial Higgs moments without a support cutoff

For the periodic Wilson and radial Higgs Gibbs law, retain a uniformly
positive quartic coefficient and uniformly bounded couplings. The radial
reference is any probability on the real line. Periodic spatial translations
give the same radial first moment at each site. A positive-reference-mass
radial box gives a partition-function lower bound exponential in the volume,
while quartic coercivity absorbs the sum of absolute radii in a corresponding
exponential numerator. The resulting first-moment bound is independent of the
lattice size and applies to the explicit Gibbs pushforwards. This discharges
the moment input of the ordered weak thermodynamic and zero-source result.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

/-- The interacting finite Gibbs laws and their periodic lifts have volume-uniform
first radial moments for an arbitrary probability reference on the real line. -/
theorem radial_higgs_uniform_first_moment {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      (∀ x : Site l,
        (∫⁻ p : RadialHiggsVolume g l, ENNReal.ofReal |radius (p.2 x)|
          ∂(radialHiggsGibbs ν τ β h κ lam)) ≤ C) ∧
      ∀ (v : Site l) (k : ℕ),
        (∫⁻ x : RadialHiggsLiftSpace g, ENNReal.ofReal |x.2 k|
          ∂((radialHiggsGibbs ν τ β h κ lam).map (radialHiggsLift v))) ≤ C := by
  sorry

/-- Ordered source removal for the explicitly lifted interacting periodic laws
with an arbitrary radial probability reference. The limit does not assume
prior moments or a uniform moment estimate for the Gibbs laws. -/
theorem radial_higgs_periodic_source_removal_unbounded {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g),
      (∀ j n, (laws j n : Measure (RadialHiggsLiftSpace g)) =
        (radialHiggsGibbs ν τ (β n) (h j) (κ n) (lam n)).map (radialHiggsLift (v n))) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsLiftSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)), (∀ j, Acc j (ω j)) →
        (∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
          (∀ x, (∫ a, A (radialHiggsLiftRotation a x) ∂ν) = 0) →
          Tendsto (fun j => ∫ x, A x ∂(ω j : Measure (RadialHiggsLiftSpace g))) atTop (𝓝 0)) ∧
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          ∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
            (∀ x, (∫ a, A (radialHiggsLiftRotation a x) ∂ν) = 0) →
              (∫ x, A x ∂(ω₀ : Measure (RadialHiggsLiftSpace g))) = 0 := by
  sorry


end Coelestis.QuantumFieldTheory
