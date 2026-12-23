import Coelestis.SoftMatter.MaierSaupeAngularMoments

/-! Concrete checks for the continuum maier–saupe orientational moments model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : (∫ x in (-1 : ℝ)..1, (((3 * x ^ 2 - 1) / 2) ^ 3) / 2) > 0 := by
  rw [maierSaupe_isotropic_moments.2.2]
  norm_num

/-- Known answers for the isotropic state: `⟨P₂⟩ = 0` and `⟨P₂²⟩ = 1/5`. -/
example :
    (∫ x in (-1 : ℝ)..1, ((3 * x ^ 2 - 1) / 2) / 2) = 0 ∧
      (∫ x in (-1 : ℝ)..1, ((3 * x ^ 2 - 1) / 2) ^ 2 / 2) = 1 / 5 :=
  ⟨maierSaupe_isotropic_moments.1, maierSaupe_isotropic_moments.2.1⟩

/-- Known answer: the isotropic variance `⟨P₂²⟩ - ⟨P₂⟩² = 1/5` and third cumulant
`⟨P₂³⟩ - 3⟨P₂²⟩⟨P₂⟩ + 2⟨P₂⟩³ = 2/35`. -/
example :
    let m₁ := ∫ x in (-1 : ℝ)..1, ((3 * x ^ 2 - 1) / 2) / 2
    let m₂ := ∫ x in (-1 : ℝ)..1, ((3 * x ^ 2 - 1) / 2) ^ 2 / 2
    let m₃ := ∫ x in (-1 : ℝ)..1, ((3 * x ^ 2 - 1) / 2) ^ 3 / 2
    m₂ - m₁ ^ 2 = 1 / 5 ∧ m₃ - 3 * m₂ * m₁ + 2 * m₁ ^ 3 = 2 / 35 := by
  obtain ⟨h₁, h₂, h₃⟩ := maierSaupe_isotropic_moments
  dsimp only at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]
  norm_num

end Coelestis.SoftMatter
