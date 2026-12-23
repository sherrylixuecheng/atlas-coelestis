import Mathlib

/-!
# GR-27 · Rigidity of area equality for transported and new generators

For ordered cuts, the later old-generator density dominates the earlier
density on their common reference labels. New generators carry an
additional nonnegative integrable density, possibly on a different
label space. Equality of total areas then forces no gain of either
kind almost everywhere. This is a measure-theoretic rigidity statement
conditional on the horizon cut representation.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open MeasureTheory Filter
/-- Equality forces the transported densities to agree and the new density to vanish. -/
theorem null_cut_area_eq_iff_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (first later : X → ℝ) (new : Y → ℝ)
    (hf : Integrable first μ) (hl : Integrable later μ) (hn : Integrable new ν)
    (hOld : first ≤ᵐ[μ] later) (hNew : 0 ≤ᵐ[ν] new) :
    (∫ x, first x ∂μ) = (∫ x, later x ∂μ) + (∫ y, new y ∂ν) ↔
      later =ᵐ[μ] first ∧ new =ᵐ[ν] 0 := by
  sorry

end Coelestis.GeneralRelativity
