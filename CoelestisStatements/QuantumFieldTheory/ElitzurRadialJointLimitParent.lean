import CoelestisStatements.QuantumFieldTheory.ElitzurRadialSiteSourceAllFieldsParent

/-!
# QF-29 · Joint large-volume and zero-source limits for the radial site source

Weighted local variation controls unbounded observables directly under the
finite Gibbs law. With uniform quadratic radial moments this gives a linear
source bound for the bare Higgs observable. The same periodic laws admit
all-site invariant bare-field accumulation along joint sequences of increasing
side lengths and vanishing source strengths.
QF-29.32–35. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

/-- Weighted Haar cancellation under an exponential tilt. Both envelopes
may be unbounded, with integrability imposed under the tilted law. -/
theorem haar_gauge_source_weighted_variation_bound {G Ω : Type*} [MeasurableSpace G]
    [MeasurableSpace Ω] (ν : Measure G) [IsProbabilityMeasure ν] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : G → Ω → Ω) (L A B D : Ω → ℝ)
    (hT : Measurable (fun z : G × Ω => T z.1 z.2))
    (hInv : ∀ b, MeasurePreserving (T b) μ μ) (hA : Measurable A)
    (hBound : ∀ p, |A p| ≤ B p) (hCent : ∀ p, (∫ b, A (T b p) ∂ν) = 0)
    (hBinv : ∀ b p, B (T b p) = B p)
    (hDinv : ∀ b p, D (T b p) = D p)
    (hVar : ∀ b p, |L (T b p) - L p| ≤ D p)
    (hW : Integrable (fun p => Real.exp (L p)) μ)
    (hB : Integrable B (μ.tilted L)) (hBD : Integrable (fun p => B p * D p) (μ.tilted L)) :
    |∫ p, A p ∂(μ.tilted L)| ≤ 2 * (∫ p, B p * D p ∂(μ.tilted L)) := by
  sorry

/-- The untruncated bare Higgs order parameter obeys a linear finite-volume
source bound for all periodic side lengths. -/
theorem radial_higgs_unbounded_source_order_parameter_bound {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P Q : g.image →ᵇ ℝ) (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      ∀ x : RadialHiggsLatticeSite,
        |∫ p, radialHiggsBareOrderParameter ν x Q (radialHiggsBarePeriodic p)
          ∂(radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam)| ≤
          4 * |h| * ‖P‖ * ‖Q - BoundedContinuousFunction.const _ (∫ b, Q b ∂ν)‖ * C := by
  sorry

/-- Along any joint sequence of increasing periodic side lengths and vanishing
source strengths, the exact bare-field laws have weak accumulations. Every
bare weak subsequential limit is gauge invariant and obeys local Haar
cancellation. A shared all-angle and bare subsequence is available. -/
theorem radial_higgs_unbounded_source_joint_limit {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ (laws : ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g))
      (push : ProbabilityMeasure (RadialHiggsAllAnglesSpace g) →
        ProbabilityMeasure (RadialHiggsBareSpace g)),
      (∀ ω, (push ω : Measure (RadialHiggsBareSpace g)) =
        (ω : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) ∧
      (∀ n, (laws n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).map
          radialHiggsAllAnglesLift) ∧
      (∀ n, (push (laws n) : Measure (RadialHiggsBareSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).map
          radialHiggsBarePeriodic) ∧
      (∃ (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (laws ∘ φ) atTop (𝓝 ω) ∧
        Tendsto (fun n => push (laws (φ n))) atTop (𝓝 (push ω))) ∧
      (∀ (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (laws ∘ φ) atTop (𝓝 ω) →
        ∀ (x : RadialHiggsLatticeSite) (b : g.image),
          MeasurePreserving (radialHiggsAllAnglesRotation x b)
            (ω : Measure (RadialHiggsAllAnglesSpace g)) (ω : Measure (RadialHiggsAllAnglesSpace g))) ∧
      ∀ (σ : ProbabilityMeasure (RadialHiggsBareSpace g)) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun n => push (laws (φ n))) atTop (𝓝 σ) →
        let μ := (σ : Measure (RadialHiggsBareSpace g))
        (∀ b : RadialHiggsLatticeSite → g.image, MeasurePreserving (radialHiggsBareGauge b) μ μ) ∧
        ∀ (x : RadialHiggsLatticeSite) (F : RadialHiggsBareSpace g → ℝ), Integrable F μ →
          (∀ᵐ p ∂μ, (∫ b, F (radialHiggsBareGauge (radialHiggsSiteField x b) p) ∂ν) = 0) →
          (∫ p, F p ∂μ) = 0 := by
  sorry

/-- The true finite-volume bare Higgs expectations tend to zero along a joint
sequence, and every weak accumulation retains the integrable expectation. -/
theorem radial_higgs_unbounded_source_joint_order_parameter {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P Q : g.image →ᵇ ℝ) (x : RadialHiggsLatticeSite) (L : ℕ → ℕ+)
    (β κ lam h : ℕ → ℝ) (hSource : Tendsto h atTop (𝓝 0))
    (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U)
    (laws : ℕ → ProbabilityMeasure (RadialHiggsBareSpace g))
    (hLaw : ∀ n, (laws n : Measure (RadialHiggsBareSpace g)) =
      (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).map
        radialHiggsBarePeriodic) :
    let F := radialHiggsBareOrderParameter ν x Q
    Tendsto (fun n => ∫ p, F (radialHiggsBarePeriodic p)
        ∂(radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n))) atTop (𝓝 0) ∧
    ∀ (σ : ProbabilityMeasure (RadialHiggsBareSpace g)) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (laws ∘ φ) atTop (𝓝 σ) →
      Integrable F (σ : Measure (RadialHiggsBareSpace g)) ∧
      (∫ p, F p ∂(σ : Measure (RadialHiggsBareSpace g))) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
