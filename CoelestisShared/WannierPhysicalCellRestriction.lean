import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shared physical cell restriction

The half-open reference cell and the translated restriction in physical
(L²) have a common definition in the proof and statement trees.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped Classical

namespace Coelestis.SolidElectronic

variable {d : Type*} [Fintype d]

/-- The half-open cell with integer lower vertex. -/
def wannierPhysicalCell (n : d → ℤ) : Set (d → ℝ) :=
  Set.pi univ (fun j => Ico (n j : ℝ) ((n j : ℝ) + 1))

private lemma physicalCell_measurable (n : d → ℤ) : MeasurableSet (wannierPhysicalCell n) :=
  MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)

/-- The Hilbert space on the fixed reference cell. All translated cells
are expressed in this same space. -/
noncomputable abbrev WannierReferenceCellL2 (d : Type*) [Fintype d] :=
  Lp ℂ 2 ((volume : Measure (d → ℝ)).restrict (wannierPhysicalCell (0 : d → ℤ)))

/-- Translation by the indicated integer lattice vector. -/
def wannierPhysicalCellTranslation (n : d → ℤ) (x : d → ℝ) : d → ℝ :=
  x + fun j => (n j : ℝ)

private lemma wannierPhysicalCellTranslation_preimage (n m : d → ℤ) :
    wannierPhysicalCellTranslation n ⁻¹' wannierPhysicalCell (m + n) = wannierPhysicalCell m := by
  ext x
  change (∀ j ∈ (univ : Set d), (wannierPhysicalCellTranslation n x) j ∈
    Ico (((m+n) j : ℤ) : ℝ) ((((m+n) j : ℤ) : ℝ)+1)) ↔
    (∀ j ∈ (univ : Set d), x j ∈ Ico (m j : ℝ) ((m j : ℝ)+1))
  constructor <;> intro h j hj
  · obtain ⟨h₁, h₂⟩ := h j hj
    simp only [wannierPhysicalCellTranslation, Pi.add_apply, Int.cast_add] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h₁, h₂⟩ := h j hj
    simp only [wannierPhysicalCellTranslation, Pi.add_apply, Int.cast_add]
    exact ⟨by linarith, by linarith⟩

/-- Integer translation preserves volume between the corresponding half-open cells. -/
lemma wannier_physical_cell_translation_measurePreserving (n m : d → ℤ) :
    MeasurePreserving (wannierPhysicalCellTranslation n)
      ((volume : Measure (d → ℝ)).restrict (wannierPhysicalCell m))
      (volume.restrict (wannierPhysicalCell (m + n))) := by
  have h := measurePreserving_add_right (volume : Measure (d → ℝ)) (fun j => (n j : ℝ))
  change MeasurePreserving (wannierPhysicalCellTranslation n) volume volume at h
  refine ⟨h.measurable, ?_⟩
  rw [← wannierPhysicalCellTranslation_preimage n m,
    ← Measure.restrict_map h.measurable (physicalCell_measurable _), h.map_eq]

/-- Restrict a physical wavefunction to one lattice cell and translate it
back to the common reference cell. -/
noncomputable def wannierPhysicalCellRestriction (n : d → ℤ) :
    Lp ℂ 2 (volume : Measure (d → ℝ)) →L[ℂ] WannierReferenceCellL2 d :=
  let h : MeasurePreserving (wannierPhysicalCellTranslation n) (volume.restrict (wannierPhysicalCell 0))
      (volume.restrict (wannierPhysicalCell n)) := by
    simpa only [zero_add] using wannier_physical_cell_translation_measurePreserving n 0
  (Lp.compMeasurePreservingₗᵢ ℂ (wannierPhysicalCellTranslation n) h).toContinuousLinearMap ∘L
    (LpToLpRestrictCLM (d → ℝ) ℂ ℂ volume 2 (wannierPhysicalCell n))

end Coelestis.SolidElectronic
