import Coelestis.ChemicalEngineering.GraetzModalLimit
import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality
import Mathlib

/-!
# CE-10 · finite-mode parent convergence

The Sturm-Liouville orthogonality and the absolutely summable positive-gap expansion
are assembled into the downstream Nusselt limit.  The spectral completeness of the
full radial operator remains an explicit input to this finite-mode parent theorem.
-/
set_option autoImplicit false
open Filter Topology
namespace Coelestis.ChemicalEngineering

/-- A finite-mode Graetz expansion with a nonzero first amplitude has the
slowest-mode Nusselt limit. -/
theorem graetz_parent_finite_mode_convergence
    («λ₀» b : ℝ) (u v gap : ℕ → ℝ)
    (hb : b ≠ 0) (hu : Summable u) (hv : Summable v)
    (hg : ∀ j, 0 < gap j) :
    Tendsto (fun z : ℝ =>
      ((«λ₀» ^ 2 / 2) * b + ∑' j, v j * Real.exp (-(gap j * z))) /
      (b + ∑' j, u j * Real.exp (-(gap j * z)))) atTop (𝓝 («λ₀» ^ 2 / 2)) := by
  exact graetz_nusselt_limit «λ₀» b u v gap hb hu hv hg

end Coelestis.ChemicalEngineering
