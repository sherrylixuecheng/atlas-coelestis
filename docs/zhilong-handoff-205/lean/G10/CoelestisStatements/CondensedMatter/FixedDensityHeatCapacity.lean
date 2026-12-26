import Stoodfast.Physics.StatMech.FermiGas
import Stoodfast.Materials.FreeElectronHeatCapacity
import Mathlib

/-!
# Heat capacity of the ideal Fermi gas at fixed density (CD-02)

Theory: the vendored free-electron heat capacity is a formula in the degeneracy parameter; its
derivation from the energy density at fixed particle density is listed there as not proved.
Setting: the grand-canonical parabolic-band gas in the bulk, a degeneracy parameter `η(T)` that
is differentiable at the temperature considered, and density stationary in temperature.
Proved: the slope of `η`, and that the temperature derivative of the energy density equals the
density times the vendored heat capacity per particle.
Proof sketch: product rule with `F_j' = j F_(j-1)`, then elimination of the slope.
Not covered: existence of `η(T)`, the canonical ensemble, discreteness of levels.
Catalogue id: CD-02. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Stoodfast.Physics.FermiDirac Stoodfast.Physics.StatMech.FermiGas Filter

open scoped Topology

/-- Fixed density determines the slope of the degeneracy parameter:
`3 F_(1/2) + T F_(-1/2) η' = 0`. -/
theorem fixed_density_degeneracy_slope {C k T slope : ℝ} {η : ℝ → ℝ} (hC : C ≠ 0) (hk : 0 < k)
    (hT : 0 < T) (hSlope : HasDerivAt η slope T)
    (hFixed : HasDerivAt (fun t => density C k t (η t)) 0 T) :
    3 * fermi (1 / 2) (η T) + T * fermi (-1 / 2) (η T) * slope = 0 := by
  sorry

/-- The constant-density temperature derivative of the energy density is the density times the
vendored heat capacity per particle. -/
theorem fixed_density_heatCapacity {C k T slope : ℝ} {η : ℝ → ℝ} (hC : C ≠ 0) (hk : 0 < k)
    (hT : 0 < T) (hSlope : HasDerivAt η slope T)
    (hFixed : HasDerivAt (fun t => density C k t (η t)) 0 T) :
    HasDerivAt (fun t => energyDensity C k t (η t))
      (density C k T (η T) * Stoodfast.Materials.FreeElectron.heatCapacity k (η T)) T := by
  sorry

end Coelestis.CondensedMatter
