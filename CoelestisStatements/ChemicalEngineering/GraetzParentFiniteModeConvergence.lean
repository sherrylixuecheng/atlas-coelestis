import CoelestisStatements.ChemicalEngineering.GraetzModalLimit
import CoelestisStatements.ChemicalEngineering.GraetzSturmOrthogonality
import Mathlib
set_option autoImplicit false
open Filter Topology
namespace Coelestis.ChemicalEngineering
 theorem graetz_parent_finite_mode_convergence
    («λ₀» b : ℝ) (u v gap : ℕ → ℝ)
    (hb : b ≠ 0) (hu : Summable u) (hv : Summable v)
    (hg : ∀ j, 0 < gap j) :
    Tendsto (fun z : ℝ =>
      ((«λ₀» ^ 2 / 2) * b + ∑' j, v j * Real.exp (-(gap j * z))) /
      (b + ∑' j, u j * Real.exp (-(gap j * z)))) atTop (𝓝 («λ₀» ^ 2 / 2)) := by sorry
end Coelestis.ChemicalEngineering
