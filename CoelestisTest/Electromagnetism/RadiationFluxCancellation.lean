import Coelestis.Electromagnetism.RadiationFluxCancellation

open Matrix MeasureTheory Filter
open scoped Topology

/-! EL-54 (scoped result for EL-45) · radiation flux cancellation tests. -/

namespace Coelestis.Electromagnetism.Test

-- Nonzero outgoing fields with equal impedance and exactly zero residual.
example :
    ![0, 0, (1 : ℂ)] ⬝ᵥ
      (![1, 0, 0] ⨯₃ ![-1, 0, 0] - ![0, 1, 0] ⨯₃ ![0, 1, 0]) = 0 := by
  norm_num [cross_apply, dotProduct, Fin.sum_univ_three]

example : (0 : ℂ) = 0 := by
  apply reciprocity_source_eq_zero_of_radiation_bounds
    (μ := Measure.dirac ()) (B₁ := fun _ _ _ => 1) (B₂ := fun _ _ _ => 1)
    (R₁ := fun _ _ _ => 0) (R₂ := fun _ _ _ => 0) (C := 1) (ε := fun _ => 0)
    (source := 0)
  · exact tendsto_const_nhds
  · exact Eventually.of_forall (fun _ _ _ => by simp)
  · exact Eventually.of_forall (fun _ => by simp)


/-! Non-degenerate witnesses for `reciprocity_source_eq_zero_of_radiation_bounds`: residuals
`R₁ = r⁻¹ e₀`, `R₂ = r⁻¹ e₁` decaying like `1/r`, bounded boundary fields `B₂ = e₀`, `B₁ = e₁`
(bound `C = 1`) on the one-point probability space. Each pairing `R₁ · B₂ = R₂ · B₁ = r⁻¹` is
non-zero; their difference cancels, so the zero source is represented. A non-zero constant source
`c` cannot be represented by residuals of this decay: if `c = r⁻¹ ⬝ ...` held for all large `r` the
theorem would force `c = 0`. -/

private lemma res_bound (v : Fin 3 → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∀ᶠ r : ℝ in atTop, ∀ (_s : Unit) (j : Fin 3), ‖(v j : ℂ)‖ ≤ 1 ∧ ‖(v j : ℂ)‖ ≤ 1 ∧
      ‖(((r⁻¹ : ℝ) : ℂ) • v) j‖ ≤ r⁻¹ ∧ ‖(((r⁻¹ : ℝ) : ℂ) • v) j‖ ≤ r⁻¹ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr _ j
  have hn : ‖(((r⁻¹ : ℝ) : ℂ) • v) j‖ ≤ r⁻¹ := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_of_le_one_right (inv_pos.mpr hr).le (hv j)
  exact ⟨hv j, hv j, hn, hn⟩

private lemma e0_bound : ∀ j, ‖(![1, 0, 0] : Fin 3 → ℂ) j‖ ≤ 1 := by
  intro j; fin_cases j <;> simp

private lemma e1_bound : ∀ j, ‖(![0, 1, 0] : Fin 3 → ℂ) j‖ ≤ 1 := by
  intro j; fin_cases j <;> simp

/-- Witness: non-zero `1/r` residuals whose pairings cancel represent the zero source. -/
example : (0 : ℂ) = 0 := by
  apply reciprocity_source_eq_zero_of_radiation_bounds
    (μ := Measure.dirac ()) (B₁ := fun _ _ => ![0, 1, 0]) (B₂ := fun _ _ => ![1, 0, 0])
    (R₁ := fun r _ => ((r⁻¹ : ℝ) : ℂ) • ![1, 0, 0]) (R₂ := fun r _ => ((r⁻¹ : ℝ) : ℂ) • ![0, 1, 0])
    (C := 1) (ε := fun r => r⁻¹) (source := 0)
  · exact tendsto_inv_atTop_zero
  · filter_upwards [res_bound _ e0_bound, res_bound _ e1_bound] with r h0 h1 s j
    exact ⟨(h1 s j).1, (h0 s j).1, (h0 s j).2.2.1, (h1 s j).2.2.1⟩
  · exact Eventually.of_forall (fun r => by simp [dotProduct, Fin.sum_univ_three])

/-- Known answer: the individual pairing `R₁ · B₂` is `r⁻¹ ≠ 0` for `r > 0`. -/
example (r : ℝ) (hr : 0 < r) :
    ((((r⁻¹ : ℝ) : ℂ) • (![1, 0, 0] : Fin 3 → ℂ)) ⬝ᵥ ![1, 0, 0]) ≠ 0 := by
  simp [dotProduct, Fin.sum_univ_three, hr.ne']

/-- A non-zero constant source cannot equal the boundary pairing `c · r⁻¹` of `1/r` residuals
for all large `r`: the theorem forces the source to vanish. -/
example (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ᶠ r : ℝ in atTop, c = ∫ _s, ((((r⁻¹ : ℝ) : ℂ) • (![1, 0, 0] : Fin 3 → ℂ)) ⬝ᵥ ![1, 0, 0] -
      (((r⁻¹ : ℝ) : ℂ) • (![0, 1, 0] : Fin 3 → ℂ)) ⬝ᵥ ![0, 0, 0]) ∂(Measure.dirac ()) := by
  intro h
  apply hc
  exact reciprocity_source_eq_zero_of_radiation_bounds (Measure.dirac ())
    (fun _ _ => ![0, 0, 0]) (fun _ _ => ![1, 0, 0])
    (fun r _ => ((r⁻¹ : ℝ) : ℂ) • ![1, 0, 0]) (fun r _ => ((r⁻¹ : ℝ) : ℂ) • ![0, 1, 0])
    1 (fun r => r⁻¹) c tendsto_inv_atTop_zero
    (by
      filter_upwards [res_bound _ e0_bound, res_bound _ e1_bound] with r h0 h1 s j
      refine ⟨?_, (h0 s j).1, (h0 s j).2.2.1, (h1 s j).2.2.1⟩
      fin_cases j <;> simp)
    h

end Coelestis.Electromagnetism.Test
