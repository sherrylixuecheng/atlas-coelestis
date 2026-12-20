import Coelestis.CondensedMatter.HaldaneInteriorDiracFlux
import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# CD-14 · Interior valley-to-grid Chern bridge

This theorem keeps the continuum-to-lattice refinement estimate explicit.  If
an interior sampled Berry-curvature sum is within `π/2` of twice the two-valley
Dirac flux, and the lattice link flux is within `π/2` of the same sample, the
finite-grid Chern number is the signed Haldane index.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

 theorem haldane_interior_grid_chern_sign
    (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2)
    (hin : m ^ 2 < 27 * c ^ 2) (hc : c ≠ 0)
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ)
    (hValleyApprox :
      |(∑ k, Ω k * ΔA) -
        2 * (Real.pi * (if 0 < c then (1 : ℝ) else -1))| < Real.pi / 2)
    (hFluxApprox :
      |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi / 2) :
    latticeChernNumber u x y = (if 0 < c then (1 : ℤ) else -1) := by
  let q : ℤ := if 0 < c then 1 else -1
  have hq : (q : ℝ) = if 0 < c then (1 : ℝ) else -1 := by
    simp [q]
  have hNear : |(∑ k, Ω k * ΔA) - 2 * Real.pi * q| < Real.pi := by
    rw [hq]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [abs_lt] at hValleyApprox ⊢
    constructor <;> linarith
  have hFlux : |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi := by
    linarith [hFluxApprox, Real.pi_pos]
  have hchern := latticeChernNumber_eq_of_riemann_sum_close
    u x y hLinkX hLinkY Ω ΔA q hFlux hNear
  simpa [q] using hchern

end Coelestis.CondensedMatter
