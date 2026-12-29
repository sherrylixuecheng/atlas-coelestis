import LiebThirring.Analysis.FundamentalSolutionIntegrability
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# EA-14 · Moving Newtonian derivatives onto compact densities

For a locally Lipschitz compactly supported density in Euclidean three-space,
an almost everywhere directional derivative of the density gives the
corresponding derivative of its inverse-distance potential. The derivative
density is measurable and has compact support.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory

namespace Coelestis.Elasticity

/-- Differentiate an inverse-distance potential by translating its compact density. -/
theorem eshelby_newtonian_density_hasDerivAt (f g : Position → ℝ)
    (hf : LocallyLipschitz f) (hfc : HasCompactSupport f)
    (hg : Measurable g) (hgc : HasCompactSupport g) (x v : Position)
    (hD : ∀ᵐ y ∂(volume : Measure Position), HasDerivAt (fun t : ℝ => f (y + t • v)) (g y) 0) :
    HasDerivAt (fun t : ℝ => ∫ y, f y * ‖x + t • v - y‖⁻¹)
      (∫ y, g y * ‖x - y‖⁻¹) 0 := by
  sorry

end Coelestis.Elasticity
