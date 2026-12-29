import CoelestisStatements.QuantumFieldTheory.WignerMassiveFiberGramParent
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# QF-02 · Local finite-dimensional fields for Gram-preserving unitaries

On a measurable set of finite measure, the truncated constant basis vectors
are L² sections. Their images determine a measurable field of linear maps.
Pointwise Gram identities make the field unitary almost everywhere.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- A unitary of L² spaces that preserves pointwise Gram pairings acts
on a set of finite measure via a jointly measurable field of fiber unitaries. -/
theorem wigner_finite_fiber_field_of_ae_inner {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (hFin : μ s ≠ ∞)
    (U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp W 2 μ)
    (hGram : ∀ f g : Lp V 2 μ, ∀ᵐ p ∂μ, ⟪U f p, U g p⟫_ℂ = ⟪f p, g p⟫_ℂ) :
    ∃ D : X → V →ₗ[ℂ] W,
      Measurable (fun pv : X × V => D pv.1 pv.2) ∧
      (∀ᵐ p ∂μ, p ∈ s → ∃ u : V ≃ₗᵢ[ℂ] W, u.toLinearMap = D p) ∧
      ∀ f : Lp V 2 μ, ∀ᵐ p ∂μ, p ∈ s → U f p = D p (f p) := by
  sorry

end Coelestis.QuantumFieldTheory
