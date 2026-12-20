import Coelestis.Foundations.MultipleProportions
set_option autoImplicit false
namespace Coelestis.Foundations
/-- Human reference: Dalton's law of multiple proportions in rational mass-ratio form. -/
theorem multiple_proportions_rat_parent_assembly {w MA MB : ℝ} {m₁ n₁ m₂ n₂ : ℕ}
    (hw : 0 < w) (hMA : 0 < MA) (hMB : 0 < MB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₂ : 0 < n₂) :
    ∃ q : ℚ, combiningMass w MA MB m₁ n₁ / combiningMass w MA MB m₂ n₂ = (q : ℝ) ∧
      q.num ∣ ((n₁ * m₂ : ℕ) : ℤ) ∧ (q.den : ℤ) ∣ ((n₂ * m₁ : ℕ) : ℤ) :=
  multiple_proportions_rat hw hMA hMB hm₁ hm₂ hn₂
end Coelestis.Foundations
