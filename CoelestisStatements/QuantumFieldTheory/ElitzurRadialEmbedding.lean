import CoelestisStatements.QuantumFieldTheory.ElitzurThermodynamicParent
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Logic.Encodable.Pi

/-!
# QF-29 · Periodically extended radial Higgs configuration laws

A marked torus site supplies one retained gauge phase. Links are expressed
relative to both endpoint matter phases, and the angles at all other sites
are retained. These coordinates and the radii extend periodically to integer
lattice sites; the marked phase is retained separately, so the finite
configuration can be recovered. Rotating the marked site then acts by left
multiplication on just the retained phase.

The finite-volume probability is the exponential tilt of the Wilson and
radial matter product prior. Its pushforward to the common configuration
space has the finite Gibbs integrals required by the thermodynamic argument.
Uniform first moments yield the ordered source-removal result; a bounded
radial prior gives one sufficient moment estimate at arbitrary hopping.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

abbrev RadialHiggsVolume (g : GaugeGroup) (l : ℕ+) :=
  Configuration g l × (Site l → RadialHiggsValue g)

abbrev RadialHiggsLiftCompact (g : GaugeGroup) :=
  g.image × ((ℕ → g.image) × (ℕ → g.image))

abbrev RadialHiggsLiftSpace (g : GaugeGroup) :=
  RadialHiggsLiftCompact g × (ℕ → ℝ)

/-- The integer lattice projects periodically onto the finite torus. -/
def radialHiggsPeriodicSite (l : ℕ+) (x : Axis → ℤ) : Site l := fun a => (x a : ZMod l.val)

/-- The two compact arrays store dressed links and the angles off the marked site.
Natural coordinates encode all integer sites and links. Undecodable indices read
the origin and the origin link. -/
noncomputable def radialHiggsLift {g : GaugeGroup} {l : ℕ+} (v : Site l)
    (p : RadialHiggsVolume g l) : RadialHiggsLiftSpace g :=
  let x := fun n => radialHiggsPeriodicSite l ((Encodable.decode (α := Axis → ℤ) n).getD 0)
  let e := fun n => (Encodable.decode (α := (Axis → ℤ) × Axis) n).getD (0, 0)
  let d := fun n => (radialHiggsPeriodicSite l (e n).1, (e n).2)
  ((angular (p.2 v),
    (fun n => (angular (p.2 (d n).1))⁻¹ * p.1 (d n) *
      angular (p.2 ((d n).1 + Pi.single (d n).2 1)),
    fun n => if x n = v then 1 else angular (p.2 (x n)))),
    fun n => radius (p.2 (x n)))

/-- Local gauge rotation in the periodic lift's retained-phase coordinates. -/
def radialHiggsLiftRotation {g : GaugeGroup} (a : g.image)
    (p : RadialHiggsLiftSpace g) : RadialHiggsLiftSpace g :=
  ((a * p.1.1, p.1.2), p.2)

/-- The periodic coordinate lift is measurable and injective, and intertwines the
local action on configurations and on pushed-forward measures. -/
theorem radial_higgs_lift_intertwines {g : GaugeGroup} {l : ℕ+} (v : Site l) :
    Measurable (radialHiggsLift (g := g) v) ∧ Function.Injective (radialHiggsLift (g := g) v) ∧
    (∀ (a : g.image) (p : RadialHiggsVolume g l), radialHiggsLift v (higgsLocalTransform v a p) =
      radialHiggsLiftRotation a (radialHiggsLift v p)) ∧
    ∀ a (μ : Measure (RadialHiggsVolume g l)),
      (μ.map (higgsLocalTransform v a)).map (radialHiggsLift v) =
        (μ.map (radialHiggsLift v)).map (radialHiggsLiftRotation a) := by
  sorry

/-- The finite-volume radial Higgs Gibbs measure with the extensive link source. -/
noncomputable def radialHiggsGibbs {g : GaugeGroup} {l : ℕ+}
    (ν : Measure g.image) (τ : Measure ℝ) (β h κ lam : ℝ) : Measure (RadialHiggsVolume g l) :=
  (higgsMatterMeasure ν (radialHiggsMeasure ν τ)).tilted
    (fun p => -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * wilsonLinkSource p.1)

/-- The explicit pushed-forward radial Gibbs measure is a probability law with the
prescribed Gibbs integrals. -/
theorem radial_higgs_gibbs_pushforward {g : GaugeGroup} {l : ℕ+} (v : Site l)
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (β h κ lam : ℝ) (hLam : 0 < lam) :
    let law := (radialHiggsGibbs (l := l) ν τ β h κ lam).map (radialHiggsLift v)
    IsProbabilityMeasure law ∧
      ∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
        (∫ x, A x ∂law) = higgsSourcedExpectation ν (radialHiggsMeasure ν τ) β h
          (radialHiggsAction κ lam) (fun p => wilsonLinkSource p.1) (A ∘ radialHiggsLift v) := by
  sorry

/-- Bounded radial prior support controls the radial first moment uniformly for
the actual lifted interacting Gibbs laws. -/
theorem radial_higgs_gibbs_lift_moment_of_prior_bound {g : GaugeGroup} {l : ℕ+}
    (v : Site l) (ν : Measure g.image) [IsProbabilityMeasure ν]
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (β h κ lam : ℝ) (hLam : 0 < lam) (R : ℝ≥0)
    (hPrior : ∀ᵐ r ∂τ, |r| ≤ (R : ℝ)) (k : ℕ) :
    (∫⁻ x : RadialHiggsLiftSpace g, ENNReal.ofReal |x.2 k|
      ∂((radialHiggsGibbs ν τ β h κ lam).map (radialHiggsLift v))) ≤ R := by
  sorry

/-- Thermodynamic accumulation and ordered source removal for the explicit
periodic pushforwards, given uniform finite-volume radial moments. -/
theorem radial_higgs_periodic_lift_source_removal {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hLam : ∀ n, 0 < lam n) (hSource : Tendsto h atTop (𝓝 0))
    (C : ℕ → ℝ≥0)
    (hMoment : ∀ j n k,
      (∫⁻ x : RadialHiggsLiftSpace g, ENNReal.ofReal |x.2 k|
       ∂((radialHiggsGibbs ν τ (β n) (h j) (κ n) (lam n)).map (radialHiggsLift (v n)))) ≤ C k) :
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
