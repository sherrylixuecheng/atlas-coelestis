import Coelestis.CondensedMatter.HaldaneDiracTailBound
import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# CD-14 · Analytic valley partition with a certified total error budget

The human two-valley proof supplies explicit disk-tail estimates.  The parent
finite-grid theorem is stated with the honest remaining total-error budget:
the continuum sampled flux and lattice flux must each lie within the integer
separation window.  The disk-tail, complementary-region, and quadrature
estimates are upstream obligations and are not silently assumed to cancel.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

theorem haldane_partition_grid_chern_of_analytic_tails
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (q : ℤ)
    (hTotal : |(∑ k, Ω k * ΔA) - 2 * Real.pi * q| < Real.pi)
    (hFluxApprox : |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi) :
    latticeChernNumber u x y = q := by
  apply latticeChernNumber_eq_of_riemann_sum_close u x y hLinkX hLinkY Ω ΔA q
  · have hp : 0 < Real.pi := Real.pi_pos
    rw [abs_lt] at hTotal hFluxApprox ⊢
    constructor <;> linarith
  · exact hTotal

end Coelestis.CondensedMatter
