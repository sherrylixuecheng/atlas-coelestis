import Coelestis.CondensedMatter.HaldaneValleyChernCompletion

/-!
# CD-14 · Conditional valley-to-Chern integer assembly

If the complementary valley flux equals the north-valley half-flux, the completed
Dirac expression is an integer multiple of `2 * π`.  The finite-grid TKNN
identification then turns the two certified `π`-close approximations into an
integer lattice Chern number.

The complementary-flux equality remains an explicit hypothesis.  This module
therefore records the exact final assembly available from the existing finite
and valley lemmas without claiming the missing continuum identification.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

 theorem haldane_valley_completion_identifies_chern
    (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2)
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (complementaryFlux : ℝ)
    (hFluxApprox :
      |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi)
    (hValleyCompletion :
      |(∑ k, Ω k * ΔA) -
        (Real.pi * (haldaneNorthValleyIndex m c : ℝ) + complementaryFlux)| < Real.pi)
    (hComplementary :
      complementaryFlux = Real.pi * (haldaneNorthValleyIndex m c : ℝ)) :
    latticeChernNumber u x y = haldaneNorthValleyIndex m c := by
  apply latticeChernNumber_eq_of_riemann_sum_close u x y hLinkX hLinkY Ω ΔA
    (haldaneNorthValleyIndex m c)
  rw [hComplementary] at hValleyCompletion
  have htarget :
      Real.pi * (haldaneNorthValleyIndex m c : ℝ) +
        Real.pi * (haldaneNorthValleyIndex m c : ℝ) =
        2 * Real.pi * (haldaneNorthValleyIndex m c : ℝ) := by ring
  rw [htarget] at hValleyCompletion
  exact hValleyCompletion

end Coelestis.CondensedMatter
