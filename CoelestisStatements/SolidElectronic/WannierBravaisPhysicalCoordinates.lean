import CoelestisStatements.SolidElectronic.WannierPhysicalCellLocalization
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# BS-15 · Physical coordinates for a Bravais lattice

An arbitrary invertible linear direct basis carries integer translations
to the Bravais lattice. Determinant-normalized pullback is unitary on
Lebesgue (L²). Comparison of position norms preserves the existence
of a positive exponential localization weight.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eqs. (1)–(3),
doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set MeasureTheory Filter
open scoped Classical InnerProduct ENNReal

/-- Volume of the fundamental parallelepiped of the direct basis. -/
noncomputable def wannierBravaisCovolume {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : ℝ :=
  |LinearMap.det A.toLinearEquiv.toLinearMap|

/-- An invertible direct basis has positive covolume. -/
theorem wannier_bravais_covolume_pos {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : 0 < wannierBravaisCovolume A := by
  sorry

/-- The pushforward of Lebesgue measure has reciprocal-covolume density. -/
theorem wannier_bravais_map_volume {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    Measure.map A (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (wannierBravaisCovolume A)⁻¹ • volume := by
  sorry

/-- Pullback by a direct basis, with the square root of its covolume,
is unitary on physical (L²). -/
theorem wannier_bravais_physical_coordinates {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)),
      ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x) := by
  sorry

/-- Physical translation by a Bravais lattice vector becomes integer
translation in the normalized coordinates. -/
theorem wannier_bravais_physical_translation {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hT : ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x))
    (n : Fin d → ℤ) (f g : Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hg : g =ᵐ[volume] fun x => f (x - A (fun j => (n j : ℝ)))) :
    T g =ᵐ[volume] fun x => T f (x - fun j => (n j : ℝ)) := by
  sorry

/-- The physical Bravais translation relation is equivalent to the
integer translation relation after pullback. -/
theorem wannier_bravais_physical_translation_iff {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hT : ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x))
    (n : Fin d → ℤ) (f g : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    (g =ᵐ[volume] fun x => f (x - A (fun j => (n j : ℝ)))) ↔
      T g =ᵐ[volume] fun x => T f (x - fun j => (n j : ℝ)) := by
  sorry

/-- The exact weighted integral after normalized pullback has the physical
density evaluated with the pulled-back position weight. -/
theorem wannier_bravais_weighted_change_variables {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hT : ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x))
    (f : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) (w : (Fin d → ℝ) → ℝ≥0∞) :
    (∫⁻ x, w x * ‖T f x‖ₑ^2 ∂volume) =
      ∫⁻ y, w (A.symm y) * ‖f y‖ₑ^2 ∂volume := by
  sorry

/-- A positive exponential weight is finite for the physical state exactly
when some positive exponential weight is finite for its normalized
Bravais pullback. The exponent may change with the basis. -/
theorem wannier_bravais_physical_exponential_weight {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hT : ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x))
    (f : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    (∃ a : ℝ, 0 < a ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (a * wannierPhysicalRadius x)) * ‖f x‖ₑ^2 ∂volume) < ∞) ↔
    (∃ b : ℝ, 0 < b ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (b * wannierPhysicalRadius x)) * ‖T f x‖ₑ^2 ∂volume) < ∞) := by
  sorry

end Coelestis.SolidElectronic
