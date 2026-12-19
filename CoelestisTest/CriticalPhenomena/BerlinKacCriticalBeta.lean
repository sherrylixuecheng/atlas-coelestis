import Coelestis.CriticalPhenomena.BerlinKacCriticalBeta

/-!
# Tests for CP-19 · Berlin–Kac critical inverse temperature

* Known answers: in dimension `0` the symbol vanishes and the cube has volume one, so the
  resolvent is `u⁻¹` and `β_c(0) = ∞`; `β_c(1) = β_c(2) = ∞` (infrared divergence);
  `β_c(3)` is a finite positive real.
* Non-vacuity: in three dimensions `β = β_c/2` satisfies the hypotheses of
  `berlinKac_torus_freeEnergy_limit_highDim`; in two dimensions `β = 10` (any temperature)
  satisfies those of `berlinKac_torus_freeEnergy_limit_lowDim`; the phase-transition
  criterion holds in `d = 3` and fails in `d = 2`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

open MeasureTheory Filter Real
open scoped ENNReal

/-- Known answer: in dimension zero the resolvent is `(u)⁻¹` (flat symbol, unit volume). -/
example (u : ℝ) : berlinKacCubeResolvent 0 u = (ENNReal.ofReal u)⁻¹ := by
  have hvol : volume (bkCube 0) = 1 := by simp [bkCube, Real.volume_pi_Ico]
  simp [berlinKacCubeResolvent, bkCubeGap, hvol]

/-- Known answer: the one-dimensional critical inverse temperature is infinite. -/
example : berlinKacCriticalBeta 1 = ∞ := (berlinKacCriticalBeta_eq_top_iff 1).mpr (by norm_num)

/-- Known answer: the two-dimensional critical inverse temperature is infinite. -/
example : berlinKacCriticalBeta 2 = ∞ := (berlinKacCriticalBeta_eq_top_iff 2).mpr le_rfl

/-- Known answer: the three-dimensional critical inverse temperature is finite and positive. -/
example : berlinKacCriticalBeta 3 < ∞ ∧ 0 < (berlinKacCriticalBeta 3).toReal :=
  ⟨(berlinKacCriticalBeta_lt_top_iff 3).mpr (by norm_num),
    berlinKacCriticalBeta_toReal_pos 3 le_rfl⟩

/-- Non-vacuity (`d = 3`): `β = β_c/2` lies in the uncondensed phase, so the free-energy limit
applies there. -/
example : ∃ ms : ℝ, 0 < ms ∧
    ∫ x in bkCube 3, (ms + bkCubeGap x)⁻¹ = (berlinKacCriticalBeta 3).toReal / 2 := by
  have hpos := berlinKacCriticalBeta_toReal_pos 3 le_rfl
  obtain ⟨ms, hms, hI, -⟩ := berlinKac_torus_freeEnergy_limit_highDim 3 le_rfl _
    (half_pos hpos) (half_lt_self hpos)
  exact ⟨ms, hms, hI⟩

/-- Non-vacuity (`d = 3`): at `β = β_c` there is no positive root (no uncondensed solution). -/
example : ¬ ∃ ms : ℝ, 0 < ms ∧
    ∫ x in bkCube 3, (ms + bkCubeGap x)⁻¹ = (berlinKacCriticalBeta 3).toReal :=
  berlinKac_no_mass_of_criticalBeta_le 3 (berlinKacCriticalBeta_toReal_pos 3 le_rfl)
    (ENNReal.ofReal_toReal ((berlinKacCriticalBeta_lt_top_iff 3).mpr (by norm_num)).ne).ge

/-- Non-vacuity (`d = 2`): at the low temperature `β = 10` the spherical equation still has a
positive root. -/
example : ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube 2, (ms + bkCubeGap x)⁻¹ = 10 := by
  obtain ⟨ms, hms, hI, -⟩ := berlinKac_torus_freeEnergy_limit_lowDim 2 (by norm_num) le_rfl 10
    (by norm_num)
  exact ⟨ms, hms, hI⟩

/-- The criterion holds in three dimensions. -/
example : ∃ βc : ℝ, 0 < βc ∧ ∀ β : ℝ, 0 < β →
    ((∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube 3, (ms + bkCubeGap x)⁻¹ = β) ↔ β < βc) :=
  (berlinKac_phaseTransition_iff 3).mpr (by norm_num)

/-- The criterion fails in two dimensions. -/
example : ¬ ∃ βc : ℝ, 0 < βc ∧ ∀ β : ℝ, 0 < β →
    ((∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube 2, (ms + bkCubeGap x)⁻¹ = β) ↔ β < βc) := by
  rw [berlinKac_phaseTransition_iff]
  norm_num

end Coelestis.CriticalPhenomena.Test
