import Coelestis.CriticalPhenomena.BerlinKacFiniteSaddle

/-!
# Tests for the finite Berlin–Kac saddle

Two spectral gaps, zero and three, give the spherical solution `m = 1` at
normalized inverse temperature `β = 5/8`. The same example exhibits the
hypotheses and tests the strict action comparison against mass two.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

private def twoModeGap (i : Fin 2) : ℝ := if i = 0 then 0 else 3

private theorem twoModeGap_nonneg (i : Fin 2) : 0 ≤ twoModeGap i := by
  fin_cases i <;> norm_num [twoModeGap]

/-- The two-mode resolvent at mass one is `1 + 1/4`. -/
example : berlinKacResolvent twoModeGap 1 = 5 / 4 := by
  norm_num [berlinKacResolvent, Fin.sum_univ_two, twoModeGap]

/-- The nonconstant two-mode spectrum satisfies all existence hypotheses. -/
example :
    ∃! m : ℝ, 0 < m ∧ berlinKacResolvent twoModeGap m = (Fintype.card (Fin 2) : ℝ) * (5 / 8) ∧
      ((Fintype.card (Fin 2) : ℝ) * (5 / 8))⁻¹ ≤ m ∧ m ≤ (5 / 8 : ℝ)⁻¹ :=
  berlinKac_finite_saddle_existsUnique twoModeGap (5 / 8) (by norm_num)
    twoModeGap_nonneg 0 (by simp [twoModeGap])

/-- The explicit positive solution gives smaller action than at mass two. -/
example : berlinKacSaddleAction twoModeGap (5 / 8) 1 <
    berlinKacSaddleAction twoModeGap (5 / 8) 2 :=
  berlinKac_saddleAction_lt twoModeGap (5 / 8) 1 2 twoModeGap_nonneg
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [berlinKacResolvent, Fin.sum_univ_two, twoModeGap])

/-- The nonzero mode on a two-site periodic chain has Fourier gap two. -/
example : berlinKacTorusGap 1 1 (fun _ => 1) = 2 := by
  norm_num [berlinKacTorusGap, Fin.sum_univ_one, Real.cos_pi]

/-- The saddle theorem applies to this finite periodic chain at unit inverse temperature. -/
example :
    ∃! m : ℝ, 0 < m ∧ berlinKacResolvent (berlinKacTorusGap 1 1) m = 2 ∧
      (2 : ℝ)⁻¹ ≤ m ∧ m ≤ 1 := by
  simpa using berlinKac_torus_saddle_existsUnique 1 1 1 (by norm_num)

end Coelestis.CriticalPhenomena.Test
