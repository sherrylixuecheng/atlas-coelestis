import CoelestisStatements.QuantumFieldTheory.ElitzurRadialAllSitesParent
import Mathlib.Probability.ProductMeasure

/-!
# QF-29 · Gauge-field invariance and product Haar law of the retained angles

Single-site invariance of one all-angle radial Higgs law extends to every
lattice gauge field acting simultaneously. The original angles then have
product Haar law and are independent of the combined dressed-link and radial
coordinates. The measure identity yields Haar averaging for integrable
real probes. The assertion concerns these coordinates of the ordered weak
limits. It makes no claim of a DLR specification or of uniqueness of a limit.
QF-29.16–19. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open scoped Classical ENNReal NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- Coordinates complementary to the original angle field. -/
abbrev RadialHiggsDressedRadial (g : GaugeGroup) := (ℕ → g.image) × (ℕ → ℝ)

/-- Reassociate the original angle field and its two complementary arrays. -/
noncomputable def radialHiggsAngleBlocks (g : GaugeGroup) :
    RadialHiggsAllAnglesSpace g ≃ᵐ (RadialHiggsLatticeSite → g.image) × RadialHiggsDressedRadial g :=
  MeasurableEquiv.prodAssoc

/-- Simultaneous gauge rotation in the original-angle and dressed-link coordinates. -/
def radialHiggsGaugeFieldRotation {g : GaugeGroup} (a : RadialHiggsLatticeSite → g.image)
    (p : RadialHiggsAllAnglesSpace g) : RadialHiggsAllAnglesSpace g :=
  ((a * p.1.1, p.1.2), p.2)

/-- On a single probability law, invariance at each site implies invariance
under an arbitrary lattice gauge field, including fields of infinite support. -/
theorem radial_higgs_gauge_field_invariant {g : GaugeGroup}
    (μ : Measure (RadialHiggsAllAnglesSpace g)) [IsProbabilityMeasure μ]
    (hSite : ∀ (x : RadialHiggsLatticeSite) (a : g.image),
      MeasurePreserving (radialHiggsAllAnglesRotation x a) μ μ)
    (a : RadialHiggsLatticeSite → g.image) :
    MeasurePreserving (radialHiggsGaugeFieldRotation a) μ μ := by
  sorry

/-- The product Haar factor concerns the undressed Higgs angles and the other
factor is the joint marginal of the dressed links and radii. -/
theorem radial_higgs_angle_product_haar {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (μ : Measure (RadialHiggsAllAnglesSpace g)) [IsProbabilityMeasure μ]
    (hSite : ∀ (x : RadialHiggsLatticeSite) (a : g.image),
      MeasurePreserving (radialHiggsAllAnglesRotation x a) μ μ) :
    let joint := μ.map (radialHiggsAngleBlocks g)
    joint = (Measure.infinitePi (fun _ : RadialHiggsLatticeSite => ν)).prod
      (joint.map Prod.snd) := by
  sorry

/-- The exact Haar decomposition averages integrable probes over their angle
field. In particular, a probe centred almost everywhere in this field vanishes. -/
theorem radial_higgs_integrable_angle_haar {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (μ : Measure (RadialHiggsAllAnglesSpace g)) [IsProbabilityMeasure μ]
    (hSite : ∀ (x : RadialHiggsLatticeSite) (a : g.image),
      MeasurePreserving (radialHiggsAllAnglesRotation x a) μ μ)
    (F : (RadialHiggsLatticeSite → g.image) × RadialHiggsDressedRadial g → ℝ)
    (hF : Integrable F (μ.map (radialHiggsAngleBlocks g))) :
    let joint := μ.map (radialHiggsAngleBlocks g)
    let ρ := joint.map Prod.snd
    let H := Measure.infinitePi (fun _ : RadialHiggsLatticeSite => ν)
    (∫ p, F (radialHiggsAngleBlocks g p) ∂μ) = (∫ r, ∫ a, F (a, r) ∂H ∂ρ) ∧
    ((∀ᵐ r ∂ρ, (∫ a, F (a, r) ∂H) = 0) → (∫ p, F (radialHiggsAngleBlocks g p) ∂μ) = 0) := by
  sorry

/-- A complex integrable probe with a nontrivial gauge covariance multiplier
under any one lattice field rotation has zero expectation. -/
theorem radial_higgs_integrable_gauge_charge_vanishes {g : GaugeGroup}
    (μ : Measure (RadialHiggsAllAnglesSpace g)) [IsProbabilityMeasure μ]
    (hSite : ∀ (x : RadialHiggsLatticeSite) (b : g.image),
      MeasurePreserving (radialHiggsAllAnglesRotation x b) μ μ)
    (a : RadialHiggsLatticeSite → g.image) (c : ℂ) (hc : c ≠ 1)
    (F : RadialHiggsAllAnglesSpace g → ℂ) (hF : Integrable F μ)
    (hCov : ∀ᵐ p ∂μ, F (radialHiggsGaugeFieldRotation a p) = c * F p) :
    (∫ p, F p ∂μ) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
