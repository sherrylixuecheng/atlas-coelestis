import Coelestis.CondensedMatter.HaldaneValleyChernIntegerAssembly
import Coelestis.CondensedMatter.HaldaneValleyIndex

/-!
# CD-14 · Exterior finite-grid Chern vanishing

In the gapped exterior region, the explicit periodic occupied-band chart has
zero continuum Berry flux.  This module records the corresponding finite-grid
conclusion when the sampled curvature is certified close to that zero flux and
when the lattice flux is close to the same Riemann sum.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

 theorem haldane_exterior_grid_chern_zero
    (m c : ℝ) (hExterior : 27 * c ^ 2 < m ^ 2)
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ)
    (hRiemannZero : |∑ k, Ω k * ΔA| < Real.pi)
    (hFluxApprox :
      |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi) :
    latticeChernNumber u x y = 0 := by
  have hgap : m ^ 2 ≠ 27 * c ^ 2 := by linarith
  have hidx : haldaneNorthValleyIndex m c = 0 := by
    rw [haldane_north_valley_index m c hgap]
    simp [not_lt_of_ge (le_of_lt hExterior)]
  apply latticeChernNumber_eq_of_riemann_sum_close u x y hLinkX hLinkY Ω ΔA 0
  simpa [hidx] using hRiemannZero
  
end Coelestis.CondensedMatter
