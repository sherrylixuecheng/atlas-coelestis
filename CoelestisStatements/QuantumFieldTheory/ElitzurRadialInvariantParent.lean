import CoelestisStatements.QuantumFieldTheory.ElitzurRadialMomentParent

/-!
# QF-29 · Marked-site invariance of the radial Higgs weak accumulation laws

On the noncompact radial lift, bounded continuous Haar-centred expectations
determine invariance under every rotation at the marked site. Coordinate first
moments pass to the two successive weak limits. The invariant limiting laws
therefore obey the Haar projection identity for integrable observables,
including radius times a Haar-centred bounded continuous angular probe.
QF-29.12–13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

/-- On the radial lift, annihilation of all bounded continuous Haar-centred
probes forces measure invariance under every marked-site rotation. -/
theorem radial_higgs_lift_invariant_of_centered {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (ω : ProbabilityMeasure (RadialHiggsLiftSpace g))
    (hCentered : ∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
      (∀ x, (∫ a, A (radialHiggsLiftRotation a x) ∂ν) = 0) →
        (∫ x, A x ∂(ω : Measure (RadialHiggsLiftSpace g))) = 0) :
    ∀ a : g.image, MeasurePreserving (radialHiggsLiftRotation a)
      (ω : Measure (RadialHiggsLiftSpace g)) (ω : Measure (RadialHiggsLiftSpace g)) := by
  sorry

/-- For the exact finite Gibbs pushforwards, every ordered zero-source accumulation law
has marked-site symmetry and obeys the Haar identity for integrable probes. The product
of a radial coordinate and a Haar-centred angular probe is an integrable example. -/
theorem radial_higgs_periodic_limit_invariant_integrable {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ (laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)) (C : ℝ≥0),
      (∀ j n, (laws j n : Measure (RadialHiggsLiftSpace g)) =
        (radialHiggsGibbs ν τ (β n) (h j) (κ n) (lam n)).map (radialHiggsLift (v n))) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsLiftSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)), (∀ j, Acc j (ω j)) →
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          let μ : Measure (RadialHiggsLiftSpace g) := ω₀
          (∀ b : g.image, MeasurePreserving (radialHiggsLiftRotation b) μ μ) ∧
          (∀ k : ℕ, (∫⁻ x, ENNReal.ofReal |x.2 k| ∂μ) ≤ C) ∧
          (∀ A : RadialHiggsLiftSpace g → ℝ, Integrable A μ →
            (∫ x, A x ∂μ) = (∫ x, (∫ b, A (radialHiggsLiftRotation b x) ∂ν) ∂μ) ∧
              ((∀ᵐ x ∂μ, (∫ b, A (radialHiggsLiftRotation b x) ∂ν) = 0) →
                (∫ x, A x ∂μ) = 0)) ∧
          ∀ (k : ℕ) (P : g.image →ᵇ ℝ),
            let A := fun x : RadialHiggsLiftSpace g => x.2 k *
              (P x.1.1 - ∫ b, P b ∂ν)
            Integrable A μ ∧ (∫ x, A x ∂μ) = 0 ∧
              ((∃ b : g.image, P b ≠ ∫ c, P c ∂ν) → ¬ BddAbove (range A)) := by
  sorry

end Coelestis.QuantumFieldTheory
