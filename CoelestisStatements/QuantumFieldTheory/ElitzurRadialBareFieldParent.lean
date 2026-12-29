import CoelestisStatements.QuantumFieldTheory.ElitzurRadialProductHaarParent

/-!
# QF-29 · Bare periodic Higgs and link fields in the ordered weak limit

The continuous reconstruction in integer-lattice coordinates undresses each
link, and recovers the original Higgs value as its angle and radius
(the model represents the matrix field by the pair whose value is radius
times angle). This reconstruction recovers actual periodic configurations
and intertwines lattice gauge fields. The same ordered weak selections
then give bare-field laws with Haar projection at each site.
QF-29.20–23. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A positively oriented integer-lattice link and its terminal site. -/
def radialHiggsLinkHead (e : RadialHiggsLatticeSite × Axis) : RadialHiggsLatticeSite :=
  e.1 + Pi.single e.2 1

/-- Bare links and original Higgs values on the integer lattice. -/
abbrev RadialHiggsBareSpace (g : GaugeGroup) :=
  ((RadialHiggsLatticeSite × Axis) → g.image) × (RadialHiggsLatticeSite → g.image × ℝ)

/-- Undress each link by its two endpoint angles, and recombine each Higgs pair. -/
noncomputable def radialHiggsBareReconstruct {g : GaugeGroup}
    (p : RadialHiggsAllAnglesSpace g) : RadialHiggsBareSpace g :=
  (fun e => p.1.1 e.1 * p.1.2 (Encodable.encode e) * (p.1.1 (radialHiggsLinkHead e))⁻¹,
    fun x => (p.1.1 x, p.2 (Encodable.encode x)))

/-- Periodic unfolding directly from the finite-volume bare fields. -/
def radialHiggsBarePeriodic {g : GaugeGroup} {l : ℕ+}
    (p : RadialHiggsVolume g l) : RadialHiggsBareSpace g :=
  (fun e => p.1 (radialHiggsPeriodicSite l e.1, e.2),
    fun x => p.2 (radialHiggsPeriodicSite l x))

/-- The usual lattice gauge transformation on bare links and Higgs values. -/
def radialHiggsBareGauge {g : GaugeGroup} (a : RadialHiggsLatticeSite → g.image)
    (p : RadialHiggsBareSpace g) : RadialHiggsBareSpace g :=
  (fun e => a e.1 * p.1 e * (a (radialHiggsLinkHead e))⁻¹,
    fun x => (a x * (p.2 x).1, (p.2 x).2))

/-- Gauge field supported at a single integer site. -/
noncomputable def radialHiggsSiteField {g : GaugeGroup} (x : RadialHiggsLatticeSite)
    (b : g.image) (y : RadialHiggsLatticeSite) : g.image :=
  if y = x then b else 1

/-- The continuous reconstruction agrees with periodic unfolding of the
original fields at every finite volume. -/
theorem radial_higgs_bare_reconstruction {g : GaugeGroup} :
    Continuous (radialHiggsBareReconstruct (g := g)) ∧
    ∀ (l : ℕ+) (p : RadialHiggsVolume g l),
      radialHiggsBareReconstruct (radialHiggsAllAnglesLift p) = radialHiggsBarePeriodic p := by
  sorry

/-- Under every lattice gauge field the reconstructed bare links and original
Higgs values transform by their respective endpoint and site rotations. -/
theorem radial_higgs_bare_reconstruction_equivariant {g : GaugeGroup}
    (a : RadialHiggsLatticeSite → g.image) (p : RadialHiggsAllAnglesSpace g) :
    radialHiggsBareReconstruct (radialHiggsGaugeFieldRotation a p) =
      radialHiggsBareGauge a (radialHiggsBareReconstruct p) := by
  sorry

/-- Single-site Haar averaging holds for every integrable real bare-field
probe of an invariant law, including Haar-centred local probes. -/
theorem radial_higgs_bare_haar_projection {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    (μ : Measure (RadialHiggsBareSpace g)) [IsProbabilityMeasure μ]
    (x : RadialHiggsLatticeSite)
    (hInv : ∀ b : g.image, MeasurePreserving
      (radialHiggsBareGauge (radialHiggsSiteField x b)) μ μ)
    (F : RadialHiggsBareSpace g → ℝ) (hF : Integrable F μ) :
    (∫ p, F p ∂μ) =
      (∫ p, ∫ b, F (radialHiggsBareGauge (radialHiggsSiteField x b) p) ∂ν ∂μ) := by
  sorry

/-- The two ordered weak selections of the exact lifted periodic Gibbs laws
give the same selections of their periodic bare-field pushforwards. Each
resulting bare-field law is invariant under every lattice gauge field and
annihilates integrable probes with almost-everywhere zero local Haar average. -/
theorem radial_higgs_periodic_bare_limit {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ (laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g))
      (push : ProbabilityMeasure (RadialHiggsAllAnglesSpace g) →
        ProbabilityMeasure (RadialHiggsBareSpace g)),
      (∀ ω, (push ω : Measure (RadialHiggsBareSpace g)) =
        (ω : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) ∧
      (∀ j n, (laws j n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsGibbs (l := L n) ν τ (β n) (h j) (κ n) (lam n)).map radialHiggsAllAnglesLift) ∧
      (∀ j n, (push (laws j n) : Measure (RadialHiggsBareSpace g)) =
        (radialHiggsGibbs (l := L n) ν τ (β n) (h j) (κ n) (lam n)).map radialHiggsBarePeriodic) ∧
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
          (∀ b : RadialHiggsLatticeSite → g.image, MeasurePreserving (radialHiggsBareGauge b) μ μ) ∧
          ∀ (x : RadialHiggsLatticeSite) (F : RadialHiggsBareSpace g → ℝ),
            Integrable F μ →
            (∀ᵐ p ∂μ, (∫ b, F (radialHiggsBareGauge (radialHiggsSiteField x b) p) ∂ν) = 0) →
            (∫ p, F p ∂μ) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
