import StrongCoupling

/-!
# Radial Higgs field values on a compact gauge group

A Higgs field with a radial mode is written in polar form `φ_x = r_x · u_x` with an angular
part `u_x` in the compact gauge group `g.image` and a real radial part `r_x`. (For `SU(2)`
this is the polar decomposition of a fundamental Higgs doublet, `ℂ² ≅ ℝ≥0 × SU(2)`.) The gauge
group acts on the angular part by left multiplication and leaves the radial part unchanged.

This file supplies the value type `RadialHiggsValue g = g.image × ℝ`, its measurable structure,
the action of the gauge group with its joint measurability, and the single-site reference
measure `ν × τ` (Haar on the angular part, an arbitrary probability `τ` on the radius), which
the action preserves. The instances embed proofs, so they live here and are imported by both
the proof and the statement trees.

Used by QF-29 (`QuantumFieldTheory.HiggsElitzurRadialMode`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory YangMills

noncomputable section

namespace CoelestisShared.RadialHiggsField

/-- Value of a radial Higgs field at one site: angular part `u` in the gauge group and radial
part `r`, standing for `φ = r · u`. -/
def RadialHiggsValue (g : GaugeGroup) : Type := g.image × ℝ

variable {g : GaugeGroup}

/-- Angular part of a radial Higgs value. -/
def angular (y : RadialHiggsValue g) : g.image := Prod.fst (α := g.image) (β := ℝ) y

/-- Radial part of a radial Higgs value. -/
def radius (y : RadialHiggsValue g) : ℝ := Prod.snd (α := g.image) (β := ℝ) y

/-- The value with angular part `u` and radius `r`. -/
def mkValue (u : g.image) (r : ℝ) : RadialHiggsValue g := (u, r)

instance radialHiggsMeasurableSpace : MeasurableSpace (RadialHiggsValue g) :=
  inferInstanceAs (MeasurableSpace (g.image × ℝ))

instance radialHiggsTopologicalSpace : TopologicalSpace (RadialHiggsValue g) :=
  inferInstanceAs (TopologicalSpace (g.image × ℝ))

/-- The gauge group rotates the angular part and leaves the radius unchanged. -/
instance radialHiggsMulAction : MulAction g.image (RadialHiggsValue g) where
  smul a y := mkValue (a * angular y) (radius y)
  one_smul y := by
    change mkValue (1 * angular y) (radius y) = y
    simp only [one_mul]
    rfl
  mul_smul a b y := by
    change mkValue (a * b * angular y) (radius y) =
      mkValue (a * angular (mkValue (b * angular y) (radius y)))
        (radius (mkValue (b * angular y) (radius y)))
    simp only [mul_assoc]
    rfl

theorem smul_angular (a : g.image) (y : RadialHiggsValue g) :
    angular (a • y) = a * angular y := rfl

theorem smul_radius (a : g.image) (y : RadialHiggsValue g) :
    radius (a • y) = radius y := rfl

theorem measurable_angular : Measurable (angular (g := g)) := measurable_fst

theorem measurable_radius : Measurable (radius (g := g)) := measurable_snd

theorem continuous_angular : Continuous (angular (g := g)) := continuous_fst

theorem continuous_radius : Continuous (radius (g := g)) := continuous_snd

instance radialHiggsMeasurableSMul₂ : MeasurableSMul₂ g.image (RadialHiggsValue g) where
  measurable_smul := by
    change Measurable (fun p : g.image × (g.image × ℝ) => ((p.1 * p.2.1, p.2.2) : g.image × ℝ))
    exact (measurable_fst.mul measurable_snd.fst).prodMk measurable_snd.snd

/-- Single-site reference measure: `ν` on the angular part times `τ` on the radius. -/
def radialHiggsMeasure (ν : Measure g.image) (τ : Measure ℝ) :
    Measure (RadialHiggsValue g) :=
  ν.prod τ

instance radialHiggsMeasure_isProbability (ν : Measure g.image) [IsProbabilityMeasure ν]
    (τ : Measure ℝ) [IsProbabilityMeasure τ] :
    IsProbabilityMeasure (radialHiggsMeasure ν τ) := by
  exact (inferInstance : IsProbabilityMeasure (ν.prod τ : Measure (g.image × ℝ)))

/-- A left-invariant angular measure makes every gauge rotation preserve the single-site
measure, whatever the radial distribution. -/
theorem radialHiggs_measurePreserving (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ] (a : g.image) :
    MeasurePreserving (fun y : RadialHiggsValue g => a • y)
      (radialHiggsMeasure ν τ) (radialHiggsMeasure ν τ) := by
  have h := (measurePreserving_mul_left ν a).prod (MeasurePreserving.id τ)
  exact h

end CoelestisShared.RadialHiggsField

end
