import CoelestisStatements.CriticalPhenomena.FSSInfraredSpectralLimitAssembly
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Order.UpperLower

/-!
# CP-18 · Convergence of the infrared reference grid

The normalized reference measure is the image of Lebesgue measure on the half-open
unit cube under the coordinate map that multiplies by 2π and takes the angle
class. The finite grids are the momenta in `fssIRGridMomentum` on the even
periodic boxes. A continuous test with support away from zero cancels the
singularity of the reciprocal dispersion. The uniform grid averages of the
weighted test converge to its integral against this reference measure.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bornology Filter MeasureTheory Set Submodule Topology BoundedContinuousFunction
open scoped Pointwise

namespace Coelestis.CriticalPhenomena

/-- The angular image of the cube that supplies one period in each coordinate. -/
noncomputable def fssIRUnitMomentum {d : ℕ} (x : Fin d → ℝ) : Fin d → Real.Angle :=
  fun j => ((2 * Real.pi * x j : ℝ) : Real.Angle)

/-- Reference measure on the momentum torus, defined by pushforward of unit-cube volume. -/
noncomputable def fssIRReferenceMeasure (d : ℕ) [MeasurableSpace Real.Angle] :
    Measure (Fin d → Real.Angle) :=
  Measure.map fssIRUnitMomentum
    (volume.restrict (Set.pi Set.univ fun _ : Fin d => Ico (0 : ℝ) 1))

/-- The pushforward reference measure has total mass one. -/
theorem fss_infrared_reference_isProbabilityMeasure
    (d : ℕ) [MeasurableSpace Real.Angle] [BorelSpace Real.Angle] :
    IsProbabilityMeasure (fssIRReferenceMeasure d) := by
  sorry

/-- The reference integral in the infrared spectral limit is the limit of the
actual finite momentum-grid averages. -/
theorem fss_infrared_reference_grid_tendsto
    {d : ℕ} [MeasurableSpace Real.Angle] [BorelSpace Real.Angle]
    (β : ℝ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (f : (Fin d → Real.Angle) →ᵇ ℝ) (hAway : 0 ∉ tsupport (fun q => f q)) :
    Tendsto (fun n => ∑ p : Fin d → ZMod (fssIVSide (φ n)),
      (f (fssIRGridMomentum p) * (2 / β / fssIRDispersion (fssIRGridMomentum p))) /
        (Fintype.card (Fin d → ZMod (fssIVSide (φ n))) : ℝ))
      atTop (𝓝 (∫ q, f q * (2 / β / fssIRDispersion q) ∂(fssIRReferenceMeasure d))) := by
  sorry

end Coelestis.CriticalPhenomena
