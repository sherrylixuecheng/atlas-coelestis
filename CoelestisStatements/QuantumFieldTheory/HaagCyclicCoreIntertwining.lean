import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic

/-!
# Haag equal-time intertwining on invariant cyclic domains (QF-08)

The equal-time fields act as linear endomorphisms of supplied invariant
subspaces of complex Hilbert spaces. The field maps need not be bounded in
the ambient norm. Given a unitary field equivalence, spatial covariance
propagates alignment of the invariant vacua to field words, then linearity
and density extend the symmetry intertwining to the full spaces.
Uniqueness of the target invariant line gives the converse. Two cyclic
coordinate-projection representations with opposite signed swap symmetries
exhibit the failure without vacuum alignment. This concerns the abstract
equal-time step and does not construct a domain for a relativistic field
or assert equivalence under the full Hall–Wightman hypotheses.

Catalogue parent: QF-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The complex span of ordered equal-time field words applied to a core vector. -/
def haagCoreWordSpan {I H : Type*} [AddCommGroup H] [Module ℂ H]
    (D : Submodule ℂ H) (F : I → D →ₗ[ℂ] D) (Ω : D) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun word : List I ↦
    ((word.foldr (fun i x ↦ F i x) Ω : D) : H))

/-- On a cyclic source domain, symmetry intertwining is equivalent to alignment
with the target's unique invariant vacuum line. -/
theorem haag_cyclic_core_spatial_iff_vacuum_line {I S H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (D₁ : Submodule ℂ H) (D₂ : Submodule ℂ K)
    (F₁ : I → D₁ →ₗ[ℂ] D₁) (F₂ : I → D₂ →ₗ[ℂ] D₂)
    (U : H ≃ₗᵢ[ℂ] K) (action : S → I → I)
    (V₁ : S → H ≃ₗᵢ[ℂ] H) (V₂ : S → K ≃ₗᵢ[ℂ] K)
    (Ω₁ : D₁) (Ω₂ : K)
    (hUDomain : ∀ x : D₁, U (x : H) ∈ D₂)
    (hDomain₁ : ∀ s (x : D₁), V₁ s (x : H) ∈ D₁)
    (hDomain₂ : ∀ s (x : D₂), V₂ s (x : K) ∈ D₂)
    (hField : ∀ i (x : D₁), U ((F₁ i x : D₁) : H) =
      (F₂ i ⟨U (x : H), hUDomain x⟩ : K))
    (hCov₁ : ∀ s i (x : D₁), V₁ s ((F₁ i x : D₁) : H) =
      (F₁ (action s i) ⟨V₁ s (x : H), hDomain₁ s x⟩ : H))
    (hCov₂ : ∀ s i (x : D₂), V₂ s ((F₂ i x : D₂) : K) =
      (F₂ (action s i) ⟨V₂ s (x : K), hDomain₂ s x⟩ : K))
    (hFixed₁ : ∀ s, V₁ s (Ω₁ : H) = Ω₁)
    (hFixed₂ : ∀ s, V₂ s Ω₂ = Ω₂)
    (hFixedLine₂ : ∀ y : K, (∀ s, V₂ s y = y) → ∃ z : ℂ, y = z • Ω₂)
    (hCyclic : Dense (haagCoreWordSpan D₁ F₁ Ω₁ : Set H)) :
    (∀ s x, U (V₁ s x) = V₂ s (U x)) ↔ ∃ z : ℂ, U (Ω₁ : H) = z • Ω₂ := by
  sorry

/-- Both invariant vectors can be cyclic with unique fixed lines while
the identity field equivalence fails to intertwine the spatial actions. -/
theorem haag_cyclicity_without_vacuum_alignment_counterexample :
    let H := WithLp 2 (ℂ × ℂ)
    ∃ (F : Bool → H →ₗ[ℂ] H) (V W : Bool → H ≃ₗᵢ[ℂ] H) (Ω₁ Ω₂ : H),
      (∀ s i x, V s (F i x) = F (if s then !i else i) (V s x)) ∧
      (∀ s i x, W s (F i x) = F (if s then !i else i) (W s x)) ∧
      (∀ s, V s Ω₁ = Ω₁) ∧ (∀ s, W s Ω₂ = Ω₂) ∧
      (∀ x, (∀ s, V s x = x) → ∃ z : ℂ, x = z • Ω₁) ∧
      (∀ x, (∀ s, W s x = x) → ∃ z : ℂ, x = z • Ω₂) ∧
      (Submodule.span ℂ (Set.range fun word : List Bool ↦
        word.foldr (fun i x ↦ F i x) Ω₁) = ⊤) ∧
      (Submodule.span ℂ (Set.range fun word : List Bool ↦
        word.foldr (fun i x ↦ F i x) Ω₂) = ⊤) ∧
      (∃ s x, V s x ≠ W s x) := by
  sorry

end Coelestis.QuantumFieldTheory
