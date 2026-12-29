import CoelestisShared.WannierL2BlochOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Shared free periodic Bloch fiber

The diagonal resolvent coordinates are identical in the two theorem trees.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex
open scoped Classical

namespace Coelestis.SolidElectronic

/-- Free dispersion of the unit-period Bloch fiber at real momentum. -/
noncomputable def wannierPeriodicFreeEnergy (k : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ℝ :=
  ∑ j, (2 * Real.pi * (n j : ℝ) + k j)^2

lemma WannierPeriodicFreeFiber.energy_nonneg (k : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    0 ≤ wannierPeriodicFreeEnergy k n :=
  Finset.sum_nonneg fun j _ => sq_nonneg _

lemma WannierPeriodicFreeFiber.weight_bound (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m)
    (n : Fin 3 → ℤ) : ‖((m + wannierPeriodicFreeEnergy k n)⁻¹ : ℝ)‖ ≤ m⁻¹ := by
  have hp := WannierPeriodicFreeFiber.energy_nonneg k n
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
  exact inv_anti₀ hm (by linarith)

/-- Using resolvent coordinates for the free graph domain, inclusion
is the diagonal multiplier with entries `(m + |2πn+k|²)⁻¹`. -/
noncomputable def wannierPeriodicFreeInclusion (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m) :
    lp (fun _ : Fin 3 → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ => ℂ) 2 :=
  wannierFourierDiagonal (fun n => ((m + wannierPeriodicFreeEnergy k n)⁻¹ : ℝ))
    m⁻¹ (inv_nonneg.mpr hm.le) (fun n => by
      rw [Complex.norm_real]
      exact WannierPeriodicFreeFiber.weight_bound k m hm n)

end Coelestis.SolidElectronic
