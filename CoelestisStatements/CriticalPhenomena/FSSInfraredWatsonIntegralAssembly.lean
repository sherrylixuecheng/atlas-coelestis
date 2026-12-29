import CoelestisStatements.CriticalPhenomena.FSSInfraredReferenceGridAssembly
import CoelestisStatements.CriticalPhenomena.FSSUniformLongRangeOrder

/-!
# CP-18 · The reciprocal dispersion on the FSS momentum torus

In dimension at least three the reciprocal lattice dispersion is integrable
under the actual FSS momentum reference measure. Continuous cutoffs that
vanish near zero allow each truncated integral to be compared with the
uniform finite-grid inverse-Laplacian bound. Monotone convergence then
controls the full reciprocal dispersion by the same constant.

The Lean dispersion is four times the sum of the coordinate
`1 - cos` terms in FSS (3.2). The reference is normalized cube volume
pushed through the angle map, so this reciprocal integral is one quarter
of the paper's integral after shifting the cube of integration by a
periodic change of coordinates.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology BoundedContinuousFunction
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- The inverse oriented-bond dispersion is integrable, and its reference
integral is bounded by the uniform finite-grid constant. -/
theorem fss_ir_reference_inv_dispersion_integrable
    {d : ℕ} (hd : 3 ≤ d) [MeasurableSpace Real.Angle] [BorelSpace Real.Angle] :
    Integrable (fun q => (fssIRDispersion q)⁻¹) (fssIRReferenceMeasure d) ∧
      (∫ q, (fssIRDispersion q)⁻¹ ∂fssIRReferenceMeasure d) ≤ fssUniConstant d := by
  sorry

end Coelestis.CriticalPhenomena
