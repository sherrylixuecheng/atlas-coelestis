import CoelestisStatements.Electromagnetism.ReciprocityBoxFlux

/-! # EL-76 · finite-domain Lorentz reciprocity with supplied face traces (part of EL-45)

This statement isolates the finite Cartesian-box identity.  The constitutive
matrices are complex symmetric, the phasor fields are differentiable, and the
four curl equations are explicit hypotheses.  `boundaryTrace` is a supplied
complex number equal to the six signed face integrals.  No radiation condition,
Silver–Müller limit, Kirchhoff representation, or regularity beyond the stated
differentiability is included.
-/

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
  sorry

end Coelestis.Electromagnetism
