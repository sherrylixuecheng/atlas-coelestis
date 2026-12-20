import CoelestisStatements.Foundations.MultipleProportions
import Mathlib
set_option autoImplicit false
namespace Coelestis.Foundations
theorem sample_mass_parent_assembly {MA MB w N : ℝ} {m n : ℕ}
    (hMA : 0 < MA) (hN : 0 < N) (hm : 0 < m) :
    w * (N * n * MB) / (N * m * MA) = combiningMass w MA MB m n := by
  exact sample_mass_ratio hMA hN hm
end Coelestis.Foundations
