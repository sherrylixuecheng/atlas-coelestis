import Coelestis.Bonding.QTAIM

/-!
# Tests for CB-10 · Zero flux and populations on the unit box

The constant positive density 2 on the unit cube satisfies the box theorem hypotheses.
Its population gives a known-answer integration check.
-/

open MeasureTheory

namespace Coelestis.Bonding.Test

private theorem unitBox_le : (0 : Fin 3 → ℝ) ≤ 1 := fun _ => zero_le_one

/-- The box has nonzero volume, and the constant positive density satisfies its flux
and smoothness hypotheses. -/
example : (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
    densityLaplacian (fun _ => 2) x) = 0 := by
  apply integral_densityLaplacian_eq_zero_of_box_zeroFlux _ _ _ unitBox_le contDiff_const
  simp [densityGradient]

/-- The linear density given by the first coordinate has unit derivative in that direction. -/
example (x : Fin 3 → ℝ) : densityGradient (fun y => y 0) x 0 = 1 := by
  let coordinate : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change fderiv ℝ coordinate x (Pi.single 0 1) = 1
  rw [coordinate.fderiv]
  simp [coordinate]

/-- A density of 2 integrated over a volume of 1 gives population 2. -/
example : (∫ _x in Set.Icc (0 : Fin 3 → ℝ) 1, (2 : ℝ)) = 2 := by
  rw [setIntegral_const, measureReal_def, Real.volume_Icc_pi_toReal unitBox_le]
  simp

end Coelestis.Bonding.Test
