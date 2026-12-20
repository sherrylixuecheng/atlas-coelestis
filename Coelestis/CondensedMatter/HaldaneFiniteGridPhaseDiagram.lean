import Coelestis.CondensedMatter.HaldaneInteriorGridChern
import Coelestis.CondensedMatter.HaldaneExteriorGridChern

/-!
# CD-14 · finite-grid phase diagram

The interior and exterior finite-grid Chern results are assembled into one
gapped phase statement.  The two refinement certificates are kept explicit:
the exterior branch uses a Riemann sum close to zero, while the interior branch
uses the two-valley Dirac flux.  This theorem does not identify either
certificate from a discretisation scheme.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

theorem haldane_finite_grid_phase_diagram
    (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2) (hc : c ≠ 0)
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ)
    (hExteriorApprox : |∑ k, Ω k * ΔA| < Real.pi)
    (hInteriorApprox :
      |(∑ k, Ω k * ΔA) -
        2 * (Real.pi * (if 0 < c then (1 : ℝ) else -1))| < Real.pi / 2)
    (hFluxExterior :
      |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi)
    (hFluxInterior :
      |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi / 2) :
    (m ^ 2 < 27 * c ^ 2 ∧
        latticeChernNumber u x y = (if 0 < c then (1 : ℤ) else -1)) ∨
      (27 * c ^ 2 < m ^ 2 ∧ latticeChernNumber u x y = 0) := by
  by_cases hin : m ^ 2 < 27 * c ^ 2
  · left
    refine ⟨hin, ?_⟩
    exact haldane_interior_grid_chern_sign m c hgap hin hc u x y
      hLinkX hLinkY Ω ΔA hInteriorApprox hFluxInterior
  · right
    have hout : 27 * c ^ 2 < m ^ 2 := by
      have hle : 27 * c ^ 2 ≤ m ^ 2 := le_of_not_gt hin
      exact lt_of_le_of_ne hle (Ne.symm hgap)
    refine ⟨hout, ?_⟩
    exact haldane_exterior_grid_chern_zero m c hout u x y hLinkX hLinkY Ω ΔA
      hExteriorApprox hFluxExterior

end Coelestis.CondensedMatter
