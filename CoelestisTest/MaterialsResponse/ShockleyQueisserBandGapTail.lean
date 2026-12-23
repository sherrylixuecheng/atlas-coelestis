import Coelestis.MaterialsResponse.ShockleyQueisserBandGapTail

open Coelestis.MaterialsResponse Filter
open scoped Topology

example :
    Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := by
  simpa using radiative_band_gap_power_tail (fun _ => 0) 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp [MeasureTheory.IntegrableOn])
    (by simp [MeasureTheory.IntegrableOn]) (fun _ => 0) (fun _ => 0)
    (by simp) (by simp) (by simp)

/-! Non-degenerate instance: spectrum `s(E) = e^{-E}` above `g₀ = 0`, constant voltage `v = 2`
under the affine cap `a + bE = 2`, and a non-zero emission prefactor
`d(g) = e^{-g} / (2 (e² − 1))` that removes exactly half of the absorbed tail.
Known answer: the output power is `2 (e^{-g} − e^{-g}/2) = e^{-g}`. -/

private lemma sq_tail_integral (g : ℝ) : (∫ e in Set.Ioi g, Real.exp (-e)) = Real.exp (-g) :=
  integral_exp_neg_Ioi g

private lemma sq_emission (g : ℝ) :
    Real.exp (-g) / (2 * (Real.exp 2 - 1)) * (Real.exp 2 - 1) = Real.exp (-g) / 2 := by
  have h : Real.exp 2 - 1 ≠ 0 := by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  field_simp

-- Known answer: the output power at band gap `g` equals `e^{-g}`.
example (g : ℝ) :
    2 * ((∫ e in Set.Ioi g, Real.exp (-e)) -
      Real.exp (-g) / (2 * (Real.exp 2 - 1)) * (Real.exp 2 - 1)) = Real.exp (-g) := by
  rw [sq_tail_integral, sq_emission]
  ring

example :
    Tendsto (fun g : ℝ => 2 * ((∫ e in Set.Ioi g, Real.exp (-e)) -
      Real.exp (-g) / (2 * (Real.exp 2 - 1)) * (Real.exp 2 - 1))) atTop (𝓝 0) :=
  radiative_band_gap_power_tail (fun e => Real.exp (-e)) 2 0 0
    (by norm_num) le_rfl le_rfl (fun e _ => (Real.exp_pos _).le)
    (integrableOn_exp_neg_Ioi 0)
    (by simp only [zero_mul, add_zero]; exact (integrableOn_exp_neg_Ioi 0).const_mul 2)
    (fun _ => 2) (fun g => Real.exp (-g) / (2 * (Real.exp 2 - 1)))
    (fun _ _ => by norm_num)
    (fun g _ => by
      have : 0 < Real.exp 2 - 1 := by
        have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
        linarith
      positivity)
    (fun g _ => by
      rw [sq_tail_integral, sq_emission]
      have := Real.exp_pos (-g)
      nlinarith)
