import Coelestis.Foundations.MultipleProportions
set_option autoImplicit false
namespace Coelestis.Foundations
/-- Human reference: Dalton's stoichiometric mass ratios and atomic combining
weights. -/
theorem sample_mass_parent_assembly {MA MB w N : ℝ} {m n : ℕ}
    (hMA : 0 < MA) (hN : 0 < N) (hm : 0 < m) :
    w * (N * n * MB) / (N * m * MA) = combiningMass w MA MB m n :=
  sample_mass_ratio hMA hN hm
end Coelestis.Foundations
