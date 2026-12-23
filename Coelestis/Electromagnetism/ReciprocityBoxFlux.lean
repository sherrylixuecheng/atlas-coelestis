import Coelestis.Electromagnetism.Reciprocity
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# EL-56 (scoped result for EL-45) · Maxwell reciprocity on Cartesian boxes

The Maxwell equations with symmetric constitutive tensors identify the
divergence of the reciprocity flux. Applying the divergence theorem to
this flux yields the outgoing reaction integral on the six Cartesian
faces, without assuming any boundary identity. The radiation limit still
requires a far-field argument on a family of enclosing surfaces.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Matrix Set

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Maxwell reciprocity relates the integrated source reaction to signed boundary
fluxes through the faces of a Cartesian box. -/
theorem lorentz_reciprocity_box_flux (ω : ℝ) (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ) (a b : R3) (hab : a ≤ b)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (he₁ : Differentiable ℝ E₁) (hh₁ : Differentiable ℝ H₁)
    (he₂ : Differentiable ℝ E₂) (hh₂ : Differentiable ℝ H₂)
    (hF₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hA₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hF₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hA₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (hJ : IntegrableOn (fun x => E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x) (Icc a b)) :
    (∫ x in Icc a b, E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x) =
      ∑ i : Fin 3,
        ((∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          reciprocityFlux E₁ H₁ E₂ H₂ (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
        (∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          reciprocityFlux E₁ H₁ E₂ H₂ (WithLp.toLp 2 (i.insertNth (a i) y)) i)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let S := reciprocityFlux E₁ H₁ E₂ H₂
  have hS : ∀ i, Differentiable ℝ (fun x => S x i) := fun i x =>
    differentiableAt_component ((differentiableAt_cross (he₁ x) (hh₂ x)).sub
      (differentiableAt_cross (he₂ x) (hh₁ x))) i
  refine integral_divergence_of_hasFDerivAt_off_countable_of_equiv e
    (fun _ _ => Iff.rfl) (PiLp.volume_preserving_ofLp (Fin 3))
    (fun i x => S x i) (fun i x => fderiv ℝ (fun z => S z i) x)
    ∅ countable_empty a b hab (fun i => (hS i).continuous.continuousOn)
    (fun x _ i => (hS i x).hasFDerivAt) _ ?_ hJ
  intro x
  rw [← lorentz_reciprocity_local ω ε μ E₁ H₁ J₁ E₂ H₂ J₂ x (hε x) (hμ x)
    (he₁ x) (hh₁ x) (he₂ x) (hh₂ x) (hF₁ x) (hA₁ x) (hF₂ x) (hA₂ x)]
  simp [phasorDiv, phasorPartial, Fin.sum_univ_three, e, S, PiLp.toLp_single]

end Coelestis.Electromagnetism
