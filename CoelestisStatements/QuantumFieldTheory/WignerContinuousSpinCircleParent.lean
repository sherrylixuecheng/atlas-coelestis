import CoelestisStatements.QuantumFieldTheory.WignerNullFiniteHelicityParent
import Mathlib.Analysis.Complex.Circle

/-!
# QF-02 · A positive-radius circle model for null little-group translations

The semidirect product of planar translations and rotations acts on the
Haar (L²) space of a momentum circle by a phase and inverse rotation.
Positive radius yields a nontrivial action of the translation subgroup.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

abbrev WignerCircleMotion := Multiplicative ℂ ⋊[wignerTranslationAut ℂ Circle] Circle

noncomputable def wignerCircleMeasure : Measure Circle := Measure.haar

noncomputable def wignerCirclePairing (r : ℝ) (a : ℂ) (x : Circle) : ℝ :=
  r * (a * star (x : ℂ)).re

/-- The positive-radius circle model is a strongly continuous unitary
representation with nontrivial planar translations. -/
theorem wigner_circle_motion_positive_radius (r : ℝ) (hr : 0 < r) :
    letI : TopologicalSpace WignerCircleMotion :=
      TopologicalSpace.induced (fun k : WignerCircleMotion => (k.left.toAdd, k.right)) inferInstance
    ∃ W : WignerCircleMotion →* (Lp ℂ 2 wignerCircleMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 wignerCircleMeasure),
      (∀ k (f : Lp ℂ 2 wignerCircleMeasure), ⇑(W k f) =ᵐ[wignerCircleMeasure] fun x =>
        wignerTranslationPhase (wignerCirclePairing r) k.left.toAdd x • f (k.right⁻¹ * x)) ∧
      (∀ f : Lp ℂ 2 wignerCircleMeasure, Continuous fun k : WignerCircleMotion => W k f) ∧
      ∃ a : ℂ, W (SemidirectProduct.inl (Multiplicative.ofAdd a)) ≠ 1 := by
  sorry

end Coelestis.QuantumFieldTheory
