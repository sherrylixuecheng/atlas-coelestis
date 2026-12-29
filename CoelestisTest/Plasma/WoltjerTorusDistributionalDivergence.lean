import Coelestis.Plasma.WoltjerTorusDistributionalDivergence

/-!
# A constant solenoidal field on the unit cell

A nonzero constant field pairs to zero against every periodic test gradient.
Its unit-cell squared amplitude is one.
-/

set_option autoImplicit false

open Matrix MeasureTheory

namespace Coelestis.Plasma

example : woltjerWeakDivergenceFree (fun _ => (![1, 0, 0] : Fin 3 → ℝ)) := by
  intro φ hφ hφPer
  have hComponent (x : Fin 3 → ℝ) :
      (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ torusGrad φ x = torusPartial 0 φ x := by
    simp [dotProduct, Fin.sum_univ_three, torusGrad]
  simp_rw [hComponent]
  exact torusIntegral_partial_eq_zero 0 φ (hφ.of_le (by norm_num)) hφPer

example : torusIntegral (fun _ => (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0]) = 1 := by
  simp [torusIntegral, dotProduct, Fin.sum_univ_three, measureReal_def, Real.volume_Icc_pi]

end Coelestis.Plasma
