import CoelestisStatements.Electromagnetism.ReciprocityBoxFlux

/-!
# EL-46 · Outgoing Lorentz reciprocity via Cartesian boxes

On a cube face the radial and face normals differ. The full vector flux
still has cancellation for transverse outgoing leading fields: write
H in terms of n×E and the Maxwell residual, then use the vector triple
product. Every remaining term contains a longitudinal component or a
radiation residual. Scaled decay bounds give a vanishing total flux on
six expanding faces. The box divergence theorem identifies this with
the compactly supported source integral. Scaled field bounds and
longitudinal decay are radiation hypotheses here.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Set Matrix
open scoped Matrix Topology

/-- Full vector radiation cancellation with a longitudinal error. -/
theorem reciprocity_outgoing_vector_bound
    (n E₁ E₂ H₁ H₂ : Fin 3 → ℂ) (Z : ℂ) (hZ : Z ≠ 0) (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hE₁ : ∀ i, ‖E₁ i‖ ≤ C) (hE₂ : ∀ i, ‖E₂ i‖ ≤ C)
    (hL₁ : ‖n ⬝ᵥ E₁‖ ≤ ε) (hL₂ : ‖n ⬝ᵥ E₂‖ ≤ ε)
    (hR₁ : ∀ i, ‖(n ⨯₃ E₁ - Z • H₁) i‖ ≤ ε)
    (hR₂ : ∀ i, ‖(n ⨯₃ E₂ - Z • H₂) i‖ ≤ ε) (i : Fin 3) :
    ‖(E₁ ⨯₃ H₂ - E₂ ⨯₃ H₁) i‖ ≤ 6 * C * ε / ‖Z‖ := by
  sorry

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Source reciprocity from Maxwell on expanding Cartesian cubes, assuming
uniform scaled outgoing bounds and a vanishing transverse residual. -/
theorem lorentz_reciprocity_of_radiating_boxes
    (ω : ℝ) (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (he₁ : Differentiable ℝ E₁) (hh₁ : Differentiable ℝ H₁)
    (he₂ : Differentiable ℝ E₂) (hh₂ : Differentiable ℝ H₂)
    (hF₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hA₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hF₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hA₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (hJ : Integrable (fun x => E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x))
    (a : ℝ) (hSupport : ∀ x, (∃ i, a < |x i|) → E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x = 0)
    (Z : ℂ) (hZ : Z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (hη₀ : ∀ r, 0 ≤ η r)
    (hOutgoing : ∀ᶠ r in atTop, ∀ x : R3, r ≤ ‖x‖ →
      let n : Fin 3 → ℂ := fun i => ((x i / ‖x‖ : ℝ) : ℂ)
      let A₁ := (r : ℂ) • E₁ x
      let A₂ := (r : ℂ) • E₂ x
      let B₁ := (r : ℂ) • H₁ x
      let B₂ := (r : ℂ) • H₂ x
      (∀ i, ‖A₁ i‖ ≤ C ∧ ‖A₂ i‖ ≤ C ∧
        ‖(n ⨯₃ A₁ - Z • B₁) i‖ ≤ η r ∧ ‖(n ⨯₃ A₂ - Z • B₂) i‖ ≤ η r) ∧
      ‖n ⬝ᵥ A₁‖ ≤ η r ∧ ‖n ⬝ᵥ A₂‖ ≤ η r) :
    (∫ x, E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x) = 0 := by
  sorry

end Coelestis.Electromagnetism
