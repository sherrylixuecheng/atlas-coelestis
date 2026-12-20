import CoelestisStatements.Electromagnetism.FiniteDomainReciprocity
import Coelestis.Electromagnetism.ReciprocityBoxFlux

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Matrix Set

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem lorentz_reciprocity_finite_domain
    (ω : ℝ) (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ) (a b : R3) (hab : a ≤ b)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (he₁ : Differentiable ℝ E₁) (hh₁ : Differentiable ℝ H₁)
    (he₂ : Differentiable ℝ E₂) (hh₂ : Differentiable ℝ H₂)
    (hF₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hA₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hF₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hA₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (hJ : IntegrableOn (fun x => E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x) (Icc a b))
    (boundaryTrace : ℂ)
    (hTrace : boundaryTrace =
      ∑ i : Fin 3,
        ((∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          reciprocityFlux E₁ H₁ E₂ H₂ (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
        (∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          reciprocityFlux E₁ H₁ E₂ H₂ (WithLp.toLp 2 (i.insertNth (a i) y)) i))) :
    (∫ x in Icc a b, E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x) = boundaryTrace := by
  rw [hTrace]
  exact lorentz_reciprocity_box_flux ω ε μ E₁ H₁ J₁ E₂ H₂ J₂ a b hab hε hμ he₁ hh₁ he₂ hh₂
    hF₁ hA₁ hF₂ hA₂ hJ

end Coelestis.Electromagnetism
