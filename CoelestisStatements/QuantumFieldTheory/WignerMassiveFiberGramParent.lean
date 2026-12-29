import CoelestisStatements.QuantumFieldTheory.WignerMassiveEquivalenceParent

/-!
# QF-02 · Pointwise Gram equality for massive translation intertwiners

The spatial characters separate integrable densities of pairs of shell
vectors. A unitary intertwiner at a common mass therefore preserves the
pointwise Gram pairing almost everywhere.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3

/-- Intertwining the pure translations at one mass forces equality of the
pointwise inner products of every pair of shell vectors and their images. -/
theorem wigner_massive_translation_intertwiner_ae_inner {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (m : ℝ)
    (T : A → (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : A → (Lp W 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m)))
    (hT : ∀ a f, ⇑(T a f) =ᵐ[wignerMassiveMeasure m]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p)
    (hS : ∀ a f, ⇑(S a f) =ᵐ[wignerMassiveMeasure m]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p)
    (U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m))
    (hU : ∀ a f, U (T a f) = S a (U f))
    (f g : Lp V 2 (wignerMassiveMeasure m)) :
    ∀ᵐ p ∂wignerMassiveMeasure m, ⟪U f p, U g p⟫_ℂ = ⟪f p, g p⟫_ℂ := by
  sorry

end Coelestis.QuantumFieldTheory
