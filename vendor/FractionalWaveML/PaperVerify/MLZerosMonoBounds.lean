import PaperVerify.MLZerosDeriv
import PaperVerify.MLZerosMoments

/-! # ML zeros paper: monotonicity of the remainder bounds in `x`, and `ℓ_j > 0`

Each of the bounds for `|R_M|` and `|∂ₓR_M|` is a nonnegative combination of negative powers
of `x`, hence decreasing on `(0,∞)` (used in the computer-assisted part). Also
`0 < ∫₀^∞ e^{-r} r^{p-1}|log r| dr`, so `ℓ_j > 0`. -/

open Real MeasureTheory Set

namespace PaperVerify.MLZeros

lemma antitoneOn_div_pow {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    AntitoneOn (fun x : ℝ => A / x ^ n) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  exact div_le_div_of_nonneg_left hA (pow_pos hx0 n) (pow_le_pow_left₀ hx0.le hxy n)

/-- The bound of `norm_RM_le` is decreasing in `x`. -/
theorem antitoneOn_RM_bound {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (M : ℕ) :
    AntitoneOn (fun x : ℝ => (x * |Real.sin ((M + 1) * π * α)| * Real.Gamma ((M + 1) * α) +
      |Real.sin (M * π * α)| * Real.Gamma ((M + 2) * α)) /
        (π * -Real.cos (π * α) * x ^ (M + 2))) (Ioi 0) := by
  have hc := cos_neg_of hα hα1
  have hG1 : 0 < Real.Gamma ((M + 1) * α) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((M + 2) * α) := Real.Gamma_pos_of_pos (by positivity)
  set A1 := |Real.sin ((M + 1) * π * α)| * Real.Gamma ((M + 1) * α) / (π * -Real.cos (π * α))
  set A2 := |Real.sin (M * π * α)| * Real.Gamma ((M + 2) * α) / (π * -Real.cos (π * α))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have e : ∀ x ∈ Ioi (0:ℝ), (x * |Real.sin ((M + 1) * π * α)| * Real.Gamma ((M + 1) * α) +
      |Real.sin (M * π * α)| * Real.Gamma ((M + 2) * α)) /
        (π * -Real.cos (π * α) * x ^ (M + 2)) = A1 / x ^ (M + 1) + A2 / x ^ (M + 2) := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    simp only [A1, A2]
    field_simp
    ring
  intro x hx y hy hxy
  simp only
  rw [e x hx, e y hy]
  exact add_le_add (antitoneOn_div_pow hA1 _ hx hy hxy) (antitoneOn_div_pow hA2 _ hx hy hxy)

/-- The bound of `norm_deriv_RM_le` is decreasing in `x`. -/
theorem antitoneOn_dRM_bound {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (M : ℕ) :
    AntitoneOn (fun x : ℝ => (a0 α M x * Real.Gamma (α * (M + 1 + 0)) +
      a1 α M x * Real.Gamma (α * (M + 1 + 1)) + a2 α M x * Real.Gamma (α * (M + 1 + 2))) / π)
      (Ioi 0) := by
  have hc := cos_neg_of hα hα1
  obtain ⟨c, hcdef⟩ : ∃ c, c = -Real.cos (π * α) := ⟨_, rfl⟩
  rw [← hcdef] at hc
  obtain ⟨s1, hs1def⟩ : ∃ s, s = |Real.sin ((M + 1) * π * α)| := ⟨_, rfl⟩
  obtain ⟨s0, hs0def⟩ : ∃ s, s = |Real.sin (M * π * α)| := ⟨_, rfl⟩
  have hs1 : 0 ≤ s1 := by rw [hs1def]; positivity
  have hs0 : 0 ≤ s0 := by rw [hs0def]; positivity
  set G0 := Real.Gamma (α * (M + 1 + 0))
  set G1 := Real.Gamma (α * (M + 1 + 1))
  set G2 := Real.Gamma (α * (M + 1 + 2))
  have hG0 : 0 < G0 := Real.Gamma_pos_of_pos (by positivity)
  have hG1 : 0 < G1 := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < G2 := Real.Gamma_pos_of_pos (by positivity)
  -- coefficients of x^{-(M+2)}, x^{-(M+3)}, x^{-(M+4)}
  set B2 := (M * s1 / c + s1 / c + 2 * s1 / c ^ 2) * G0 / π
  set B3 := M * s0 / c * G1 / π + 2 * (c * s1 + s0) / c ^ 2 * G1 / π
  set B4 := 2 * c * s0 / c ^ 2 * G2 / π
  have hB2 : 0 ≤ B2 := by positivity
  have hB3 : 0 ≤ B3 := by positivity
  have hB4 : 0 ≤ B4 := by positivity
  have e : ∀ x ∈ Ioi (0:ℝ), (a0 α M x * G0 + a1 α M x * G1 + a2 α M x * G2) / π =
      B2 / x ^ (M + 2) + B3 / x ^ (M + 3) + B4 / x ^ (M + 4) := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    simp only [a0, a1, a2, B2, B3, B4, ← hcdef, ← hs1def, ← hs0def]
    field_simp
    ring
  intro x hx y hy hxy
  simp only
  rw [e x hx, e y hy]
  exact add_le_add (add_le_add (antitoneOn_div_pow hB2 _ hx hy hxy)
    (antitoneOn_div_pow hB3 _ hx hy hxy)) (antitoneOn_div_pow hB4 _ hx hy hxy)

/-- `ℓ_j > 0`: the logarithmic moment is positive. -/
theorem log_moment_pos {p : ℝ} (hp : 0 < p) :
    0 < ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * |Real.log r| := by
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ (p - 1) * |Real.log r|) (Ioi 0) := by
    have := (integrableOn_exp_rpow_log hp).norm
    refine this.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  have hsub : Ioo (2:ℝ) 3 ⊆ Ioi 0 := fun r hr => by simp at hr ⊢; linarith [hr.1]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (2:ℝ) 3)]
      (fun r : ℝ => Real.exp (-r) * r ^ (p - 1) * |Real.log r|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := by linarith [hr.1]
    simp only [Pi.zero_apply]; positivity
  have hpos : 0 < ∫ r in Ioo (2:ℝ) 3, Real.exp (-r) * r ^ (p - 1) * |Real.log r| := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (hint.mono_set hsub)]
    have : Ioo (2:ℝ) 3 ⊆ Function.support (fun r : ℝ => Real.exp (-r) * r ^ (p - 1) *
        |Real.log r|) := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hl : 0 < Real.log r := Real.log_pos (by linarith [hr.1])
      simp only [Function.mem_support]
      positivity
    rw [inter_eq_right.2 this]
    simp only [Real.volume_Ioo]
    norm_num
  calc (0:ℝ) < ∫ r in Ioo (2:ℝ) 3, Real.exp (-r) * r ^ (p - 1) * |Real.log r| := hpos
    _ ≤ _ := by
      apply setIntegral_mono_set hint
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := hr
        simp only [Pi.zero_apply]; positivity
      · exact Filter.Eventually.of_forall hsub

end PaperVerify.MLZeros
