import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# DF-31 · Harriman orbital lifting for a separable density

Orthonormal orbitals in the first coordinate extend by multiplying each
with a common normalized transverse factor. Their overlaps remain
orthonormal and the orbital density acquires the transverse factor
|g|². Taking the first coordinate one-dimensional and the transverse
coordinate two-dimensional gives the separable three-dimensional
orbital construction. Regularity of arbitrary nonseparable densities
and construction of the full H¹ Slater state are outside this theorem.
-/
namespace Coelestis.DFT

open MeasureTheory

/-- Orthonormality and the orbital density are preserved in a transverse
product lift, with the transverse probability factor inserted in the density. -/
theorem harriman_separable_lift {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [Fintype ι] [DecidableEq ι]
    (u : ι → X → ℂ) (g : Y → ℂ)
    (hU : ∀ i j, (∫ x, star (u i x) * u j x ∂μ) = if i = j then 1 else 0)
    (hG : (∫ y, star (g y) * g y ∂ν) = 1) :
    let φ : ι → X × Y → ℂ := fun i z ↦ u i z.1 * g z.2
    (∀ i j, (∫ z, star (φ i z) * φ j z ∂(μ.prod ν)) = if i = j then 1 else 0) ∧
    (∀ x y, (∑ i, ‖φ i (x,y)‖ ^ 2) = (∑ i, ‖u i x‖ ^ 2) * ‖g y‖ ^ 2) := by
  sorry

end Coelestis.DFT
