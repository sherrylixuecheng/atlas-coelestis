import CoelestisStatements.Microstructure.AllenCahnRadialAnnulusForcing
import PDE.Analysis.Fourier.SineSeries.IntervalLp

/-!
# MK-14 · The clipped radial source on interval `L²` classes

An interval coordinate `y` in the unit interval represents the
positive physical radius `a + (b-a)y`. The pointwise clipped radial
forcing gives a uniquely determined operator on real interval `L²`
classes. Its global Lipschitz constant is the explicit scalar
constant already established for the clipped forcing. The construction
uses a compact bound for the zero-state source and domination by its
linear growth bound.

This is the actual radial forcing on the positive interval. The
bounded odd reflection into the Fourier representation and the
classical regularity of its mild solution are separate steps.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal

namespace Coelestis.Microstructure

/-- Real `L²` classes on the positive normalized interval. -/
noncomputable abbrev AllenCahnRealIntervalL2 := Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))

/-- The clipped radial source induces one Lipschitz operator on real
interval equivalence classes under the affine spatial coordinate. -/
theorem allenCahn_annulus_realL2_source_exists_unique (ε m M a b : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M) (hε : 0 < ε)
    (hf : Continuous f) (hfFirst : Continuous (deriv f)) (hfSecond : Continuous (deriv (deriv f))) :
    let L := |m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2
    ∃! N : AllenCahnRealIntervalL2 → AllenCahnRealIntervalL2,
      LipschitzWith L.toNNReal N ∧
      ∀ v, N v =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun y =>
        allenCahnAnnulusClippedSource ε m M f (a + (b - a) * y) (v y) := by
  sorry

end Coelestis.Microstructure
