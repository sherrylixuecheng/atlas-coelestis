import Mathlib

/-!
# QF-27 · Normalized Faddeev–Popov insertion and slice independence

A normalized orbit average (e.g. compact group with probability Haar law)
acts by measure-preserving equivalences of configuration space. An invariant
observable including the action weight has the same integral after any orbit
weight of unit average is inserted. A constant orbit multiplicity can be
divided out. Construction of transverse slices, determinants and ghost
integration is separate.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

variable {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
  (ν : Measure G) [IsProbabilityMeasure ν] (μ : Measure X) [SFinite μ]
  (act : G → X ≃ᵐ X) (f : X → ℝ)

/-- Insert an orbit weight with constant average. Group composition is not needed. -/
theorem gauge_orbit_insertion (w : X → ℝ) (c : ℝ)
    (hp : ∀ g, MeasurePreserving (act g) μ μ)
    (hi : ∀ g x, f (act g x) = f x)
    (hw : ∀ᵐ x ∂μ, (∫ g, w (act g x) ∂ν) = c)
    (hint : Integrable (fun p : X × G => f p.1 * w (act p.2 p.1)) (μ.prod ν)) :
    (∫ x, f x * w x ∂μ) = c * ∫ x, f x ∂μ := by
  sorry

/-- Two normalized gauge choices give equal expectations. -/
theorem gauge_slice_independent (w₁ w₂ : X → ℝ)
    (hp : ∀ g, MeasurePreserving (act g) μ μ)
    (hi : ∀ g x, f (act g x) = f x)
    (h₁ : ∀ᵐ x ∂μ, (∫ g, w₁ (act g x) ∂ν) = 1)
    (h₂ : ∀ᵐ x ∂μ, (∫ g, w₂ (act g x) ∂ν) = 1)
    (i₁ : Integrable (fun p : X × G => f p.1 * w₁ (act p.2 p.1)) (μ.prod ν))
    (i₂ : Integrable (fun p : X × G => f p.1 * w₂ (act p.2 p.1)) (μ.prod ν)) :
    (∫ x, f x * w₁ x ∂μ) = ∫ x, f x * w₂ x ∂μ := by
  sorry

end Coelestis.QuantumFieldTheory
