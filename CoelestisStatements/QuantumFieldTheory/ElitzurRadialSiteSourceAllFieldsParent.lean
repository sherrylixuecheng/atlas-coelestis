import CoelestisStatements.QuantumFieldTheory.ElitzurRadialUnboundedSourceParent

/-!
# QF-29 · All-site and bare-field limits for the unbounded radial source

The periodic radial Gibbs laws with a linear angular-radial site source have
uniform quadratic radial moments. The existing finite-window gauge comparison
can therefore be used for the same thermodynamic and zero-source selections.
Quadratic moment control also justifies expectations of linear-growth probes.
QF-29.28–31. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

/-- Periodic Gibbs laws with the unbounded linear site source have a volume-uniform
second radial moment. The radial reference itself is an arbitrary probability. -/
theorem radial_higgs_site_source_uniform_second_moment {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      let μ := radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam
      ∀ x : Site l, (∫⁻ p, ENNReal.ofReal (radius (p.2 x) ^ 2) ∂μ) ≤ C := by
  sorry

/-- The two ordered weak selections of the exact lifted periodic Gibbs laws with the unbounded angular-radial site source
give the same selections of their periodic bare-field pushforwards. Each
resulting bare-field law is invariant under every lattice gauge field and
annihilates integrable probes with almost-everywhere zero local Haar average. -/
theorem radial_higgs_unbounded_source_all_fields_limit {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ (laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g))
      (push : ProbabilityMeasure (RadialHiggsAllAnglesSpace g) →
        ProbabilityMeasure (RadialHiggsBareSpace g)),
      (∀ ω, (push ω : Measure (RadialHiggsBareSpace g)) =
        (ω : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) ∧
      (∀ j n, (laws j n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map radialHiggsAllAnglesLift) ∧
      (∀ j n, (push (laws j n) : Measure (RadialHiggsBareSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map radialHiggsBarePeriodic) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      (∀ (j : ℕ) (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (φ : ℕ → ℕ),
        Tendsto (laws j ∘ φ) atTop (𝓝 ω) →
        Tendsto (fun n => push (laws j (φ n))) atTop (𝓝 (push ω))) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (_hω : ∀ j, Acc j (ω j)),
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          let μ := (push ω₀ : Measure (RadialHiggsBareSpace g))
          Tendsto (fun j => push (ω (ψ j))) atTop (𝓝 (push ω₀)) ∧
          (∀ (x : RadialHiggsLatticeSite) (b : g.image),
            MeasurePreserving (radialHiggsAllAnglesRotation x b)
              (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) (ω₀ : Measure (RadialHiggsAllAnglesSpace g))) ∧
          (∀ b : RadialHiggsLatticeSite → g.image, MeasurePreserving (radialHiggsBareGauge b) μ μ) ∧
          ∀ (x : RadialHiggsLatticeSite) (F : RadialHiggsBareSpace g → ℝ),
            Integrable F μ →
            (∀ᵐ p ∂μ, (∫ b, F (radialHiggsBareGauge (radialHiggsSiteField x b) p) ∂ν) = 0) →
            (∫ p, F p ∂μ) = 0 := by
  sorry

/-- Under a uniform square-moment bound, weak convergence transports the
expectation of a continuous real probe, even when the probe is unbounded. -/
theorem weak_expectation_tendsto_of_square_moment {Ω : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [HasOuterApproxClosed Ω]
    (states : ℕ → ProbabilityMeasure Ω) (state : ProbabilityMeasure Ω)
    (hWeak : Tendsto states atTop (𝓝 state)) (F : Ω → ℝ) (hF : Continuous F) (C : ℝ≥0)
    (hSquare : ∀ n, (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂(states n : Measure Ω)) ≤ C) :
    (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂(state : Measure Ω)) ≤ C ∧
    Integrable F (state : Measure Ω) ∧
    Tendsto (fun n => ∫ p, F p ∂(states n : Measure Ω)) atTop
      (𝓝 (∫ p, F p ∂(state : Measure Ω))) := by
  sorry

/-- Local linear radial Higgs order parameter with the angular Haar component removed. -/
noncomputable def radialHiggsBareOrderParameter {g : GaugeGroup} (ν : Measure g.image)
    (x : RadialHiggsLatticeSite) (Q : g.image →ᵇ ℝ) (p : RadialHiggsBareSpace g) : ℝ :=
  (p.2 x).2 * (Q (p.2 x).1 - ∫ b, Q b ∂ν)

/-- Actual finite-volume expectations of the local linear-growth Higgs order
parameter converge along every selected fixed-source bare-field subsequence.
They vanish through the subsequent zero-source limit, and the final expectation
is the limit of the expectations on the second selected subsequence. -/
theorem radial_higgs_unbounded_source_order_parameter_vanishes {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P Q : g.image →ᵇ ℝ) (x : RadialHiggsLatticeSite)
    (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hSource : Tendsto h atTop (𝓝 0))
    (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U)
    (laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsBareSpace g))
    (hLaw : ∀ j n, (laws j n : Measure (RadialHiggsBareSpace g)) =
      (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map
        radialHiggsBarePeriodic)
    (ω : ℕ → ProbabilityMeasure (RadialHiggsBareSpace g)) (φ : ℕ → ℕ → ℕ)
    (hFirst : ∀ j, Tendsto (laws j ∘ φ j) atTop (𝓝 (ω j)))
    (ω₀ : ProbabilityMeasure (RadialHiggsBareSpace g)) (ψ : ℕ → ℕ) (hSub : StrictMono ψ)
    (hSecond : Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) :
    let F := radialHiggsBareOrderParameter ν x Q
    (∀ j, Tendsto (fun n => ∫ p, F (radialHiggsBarePeriodic p)
      ∂(radialHiggsSiteSourcedGibbs (l := L (φ j n)) ν τ P (β (φ j n)) (h j) (κ (φ j n)) (lam (φ j n))))
      atTop (𝓝 (∫ p, F p ∂(ω j : Measure (RadialHiggsBareSpace g))))) ∧
    Tendsto (fun j => ∫ p, F p ∂(ω j : Measure (RadialHiggsBareSpace g))) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ p, F p ∂(ω (ψ j) : Measure (RadialHiggsBareSpace g))) atTop
      (𝓝 (∫ p, F p ∂(ω₀ : Measure (RadialHiggsBareSpace g)))) ∧
    Integrable F (ω₀ : Measure (RadialHiggsBareSpace g)) ∧
    (∫ p, F p ∂(ω₀ : Measure (RadialHiggsBareSpace g))) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
