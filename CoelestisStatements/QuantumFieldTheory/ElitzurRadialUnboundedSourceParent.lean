import CoelestisStatements.QuantumFieldTheory.ElitzurRadialBareFieldParent

/-!
# QF-29 · An unbounded radial Higgs symmetry-breaking source

The local Gibbs estimate uses an integrable envelope for the log-weight
variation. In the radial model the source is the sum of radius times a
bounded angular probe over all sites. A positive quartic potential and
periodic translation yield a volume-uniform first moment, so the local
Haar-centred expectation vanishes as the source tends to zero.
QF-29.24–27. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

/-- A locally invariant reference measure gives a tilted Haar cancellation
bound controlled by the Gibbs first moment of an invariant oscillation envelope. -/
theorem haar_gauge_source_first_moment_bound {G Ω : Type*} [MeasurableSpace G]
    [MeasurableSpace Ω] (ν : Measure G) [IsProbabilityMeasure ν] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : G → Ω → Ω) (L A D : Ω → ℝ) (M : ℝ)
    (hT : Measurable (fun z : G × Ω => T z.1 z.2))
    (hInv : ∀ b, MeasurePreserving (T b) μ μ) (hA : Measurable A)
    (hBound : ∀ p, |A p| ≤ M) (hCent : ∀ p, (∫ b, A (T b p) ∂ν) = 0)
    (hDpos : ∀ p, 0 ≤ D p) (hDinv : ∀ b p, D (T b p) = D p)
    (hVar : ∀ b p, |L (T b p) - L p| ≤ D p)
    (hW : Integrable (fun p => Real.exp (L p)) μ)
    (hMoment : Integrable D (μ.tilted L)) :
    |∫ p, A p ∂(μ.tilted L)| ≤ 2 * M * (∫ p, D p ∂(μ.tilted L)) := by
  sorry

/-- The same one-site coupling to a bounded angular probe is applied
at every site, with linear growth in the signed radius. -/
noncomputable def radialHiggsSiteSource {g : GaugeGroup} {l : ℕ+}
    (P : g.image →ᵇ ℝ) (p : RadialHiggsVolume g l) : ℝ :=
  ∑ x : Site l, radius (p.2 x) * P (angular (p.2 x))

/-- The radial Higgs Gibbs law with an extensive angular-radial source. -/
noncomputable def radialHiggsSiteSourcedGibbs {g : GaugeGroup} {l : ℕ+}
    (ν : Measure g.image) (τ : Measure ℝ) (P : g.image →ᵇ ℝ)
    (β h κ lam : ℝ) : Measure (RadialHiggsVolume g l) :=
  (higgsMatterMeasure ν (radialHiggsMeasure ν τ)).tilted
    (fun p => -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p)

/-- Even for arbitrary radial probability references, the extensive site source
preserves normalization and volume-uniform absolute first radial moments. -/
theorem radial_higgs_site_source_uniform_first_moment {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      let μ := radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam
      IsProbabilityMeasure μ ∧ ∀ x : Site l,
        Integrable (fun p => |radius (p.2 x)|) μ ∧
        (∫ p, |radius (p.2 x)| ∂μ) ≤ C := by
  sorry

/-- Haar-centred observables have an expectation bounded linearly by the source
strength, uniformly over every periodic volume. -/
theorem radial_higgs_unbounded_site_source_elitzur {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      ∀ (v : Site l) (A : RadialHiggsVolume g l → ℝ) (M : ℝ),
      Measurable A → (∀ p, |A p| ≤ M) →
      (∀ p, (∫ b, A (higgsLocalTransform v b p) ∂ν) = 0) →
      |∫ p, A p ∂(radialHiggsSiteSourcedGibbs ν τ P β h κ lam)| ≤
        4 * M * |h| * ‖P‖ * C := by
  sorry

/-- Exact periodic Gibbs laws with the unbounded site source have ordered weak
accumulation laws on the marked radial lift. Every final accumulation law
annihilates bounded continuous Haar-centred probes and preserves the
represented marked-site rotation. -/
theorem radial_higgs_site_source_ordered_limit {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g),
      (∀ j n, (laws j n : Measure (RadialHiggsLiftSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map
          (radialHiggsLift (v n))) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsLiftSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)) (_hω : ∀ j, Acc j (ω j)),
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          (∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
            (∀ x, (∫ b, A (radialHiggsLiftRotation b x) ∂ν) = 0) →
            (∫ x, A x ∂(ω₀ : Measure (RadialHiggsLiftSpace g))) = 0) ∧
          ∀ b : g.image, MeasurePreserving (radialHiggsLiftRotation b)
            (ω₀ : Measure (RadialHiggsLiftSpace g)) (ω₀ : Measure (RadialHiggsLiftSpace g)) := by
  sorry

end Coelestis.QuantumFieldTheory
