import CoelestisStatements.CondensedMatter.TKNNLatticeChern
import Mathlib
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
  sorry
end Coelestis.CondensedMatter
