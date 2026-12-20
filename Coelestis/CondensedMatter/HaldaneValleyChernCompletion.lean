import Coelestis.CondensedMatter.HaldaneDiracValleyAssembly
import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# CD-14 · Valley completion and finite-grid flux

The massive Dirac valleys provide an oriented half-integer contribution.  This
assembly makes the missing complementary contribution explicit.  A sampled
curvature sum that is close to both the lattice Berry flux and the completed
valley expression forces those two quantities to be close.  The complementary
flux is intentionally an explicit input.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

 theorem haldane_valley_completion_flux_close
    (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2)
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (complementaryFlux : ℝ)
    (hFluxApprox :
      |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi)
    (hValleyCompletion :
      |(∑ k, Ω k * ΔA) -
        (Real.pi * (haldaneNorthValleyIndex m c : ℝ) + complementaryFlux)| < Real.pi) :
    |(∑ k, latticeBerryFlux u x y k) -
      (Real.pi * (haldaneNorthValleyIndex m c : ℝ) + complementaryFlux)| <
        2 * Real.pi := by
  have hvalley := haldane_dirac_valley_flux_difference m c hgap
  rw [abs_lt] at hFluxApprox hValleyCompletion ⊢
  constructor <;> linarith

end Coelestis.CondensedMatter
