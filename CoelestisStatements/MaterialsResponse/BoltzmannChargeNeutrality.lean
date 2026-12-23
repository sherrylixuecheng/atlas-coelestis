import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Unique Fermi level from nondegenerate carrier neutrality (MR-25)

In the fully ionized nondegenerate model, electron and hole densities are
nᵢ exp((E−Eᵢ)/θ) and nᵢ exp((Eᵢ−E)/θ), with θ = kBT > 0. Here N is
the donor density minus the acceptor density. Their difference is strictly
increasing. The positive quadratic root for the electron density gives an
explicit unique neutrality level in this model. Arbitrary N need not lie
in the physical nondegenerate, fully ionized regime.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- With Boltzmann carrier populations and fixed net doping, the neutral level is unique. -/
theorem boltzmann_neutrality_fermi_level (Ei N : ℝ) {ni θ : ℝ}
    (hni : 0 < ni) (hθ : 0 < θ) :
    let n := fun E => ni * Real.exp ((E - Ei) / θ)
    let p := fun E => ni * Real.exp (-(E - Ei) / θ)
    let root := (N + Real.sqrt (N ^ 2 + 4 * ni ^ 2)) / 2
    let EF := Ei + θ * Real.log (root / ni)
    n EF - p EF = N ∧ ∀ E, n E - p E = N → E = EF := by
  sorry

end Coelestis.MaterialsResponse
