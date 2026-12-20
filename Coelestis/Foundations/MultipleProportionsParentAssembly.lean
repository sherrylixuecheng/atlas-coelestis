import Coelestis.Foundations.MultipleProportions
set_option autoImplicit false
namespace Coelestis.Foundations
/-- Human reference: Dalton's law of multiple proportions, with the mass-ratio
form used in standard stoichiometry. -/
theorem multiple_proportions_parent_assembly {w MA MB : ℝ} {m₁ n₁ m₂ n₂ : ℕ}
    (hw : 0 < w) (hMA : 0 < MA) (hMB : 0 < MB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₂ : 0 < n₂) :
    combiningMass w MA MB m₁ n₁ / combiningMass w MA MB m₂ n₂ =
      ((n₁ * m₂ : ℕ) : ℝ) / ((n₂ * m₁ : ℕ) : ℝ) :=
  multiple_proportions hw hMA hMB hm₁ hm₂ hn₂
end Coelestis.Foundations
