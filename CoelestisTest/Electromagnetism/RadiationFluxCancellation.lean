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

-- ==== appended: R-POOL-5 (Claude Opus 5.5 medium, 2026-12-25) ====
-- The zero-residual `(0 : ℂ) = 0` placebo example was removed here; see the joint witness and
-- the known-answer checks below.

/-- Known answer for EL-54.1: with `n = e₃`, `E₁ = e₁`, `H₂ = e₂` and `E₂ = H₁ = 0`, the
normal flux is `n · (e₁ × e₂) = 1`, so the impedance form evaluates to `1` for every `Z`. -/
example (Z : ℂ) :
    ((![0, 0, 1] : Fin 3 → ℂ) ⨯₃ ![1, 0, 0] - Z • ![0, 0, 0]) ⬝ᵥ ![0, 1, 0] -
      ((![0, 0, 1] : Fin 3 → ℂ) ⨯₃ ![0, 0, 0] - Z • ![0, 1, 0]) ⬝ᵥ ![0, 0, 0] = 1 := by
  rw [← reciprocity_radiation_cancellation]
  norm_num [cross_apply, dotProduct, Fin.sum_univ_three]
-- ==== end appended: R-POOL-5 ====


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

-- ==== appended: R-POOL-5 (Claude Opus 5.5 medium, 2026-12-25) ====
/-- Witness (all hypotheses of EL-54.2 hold together): non-zero `1/r` residuals with bounded
boundary fields satisfy the decay, the uniform bounds and the boundary representation of the
zero source. Replaces an example whose conclusion was the placebo `(0 : ℂ) = 0`. -/
example :
    Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) ∧
    (∀ᶠ r : ℝ in atTop, ∀ (s : Unit) (j : Fin 3),
      ‖(fun (_ : ℝ) (_ : Unit) => (![0, 1, 0] : Fin 3 → ℂ)) r s j‖ ≤ 1 ∧
      ‖(fun (_ : ℝ) (_ : Unit) => (![1, 0, 0] : Fin 3 → ℂ)) r s j‖ ≤ 1 ∧
      ‖(fun (r : ℝ) (_ : Unit) => ((r⁻¹ : ℝ) : ℂ) • (![1, 0, 0] : Fin 3 → ℂ)) r s j‖ ≤ r⁻¹ ∧
      ‖(fun (r : ℝ) (_ : Unit) => ((r⁻¹ : ℝ) : ℂ) • (![0, 1, 0] : Fin 3 → ℂ)) r s j‖ ≤ r⁻¹) ∧
    (∀ᶠ r : ℝ in atTop, (0 : ℂ) =
      ∫ _s, ((((r⁻¹ : ℝ) : ℂ) • (![1, 0, 0] : Fin 3 → ℂ)) ⬝ᵥ ![1, 0, 0] -
        (((r⁻¹ : ℝ) : ℂ) • (![0, 1, 0] : Fin 3 → ℂ)) ⬝ᵥ ![0, 1, 0]) ∂(Measure.dirac ())) := by
  refine ⟨tendsto_inv_atTop_zero, ?_, Eventually.of_forall fun r => by
    simp [dotProduct, Fin.sum_univ_three]⟩
  filter_upwards [res_bound _ e0_bound, res_bound _ e1_bound] with r h0 h1 s j
  exact ⟨(h1 s j).1, (h0 s j).1, (h0 s j).2.2.1, (h1 s j).2.2.1⟩
-- ==== end appended: R-POOL-5 ====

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
