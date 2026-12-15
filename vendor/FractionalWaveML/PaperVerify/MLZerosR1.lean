import PaperVerify.MLZerosDeriv

/-! # ML zeros paper, (eq:R1): `R = R₁` in the paper's form

`R_1 = (s/π) ∫₀^∞ e^{-r} r^{α-1} N(r)/(z D(r)) dr`, `N = r^{2α} - 2z r^α cos πα`. -/

open Real MeasureTheory Set

namespace PaperVerify.MLZeros

theorem RM_one_eq {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) :
    RM α x 1 = ((Real.sin (π * α) / π : ℝ) : ℂ) * ∫ r in Ioi (0:ℝ),
      ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) *
        ((((r ^ α : ℝ) : ℂ) ^ 2 - 2 * (⟨0, -x⟩ : ℂ) * ((r ^ α : ℝ) : ℂ) * (Real.cos (π * α) : ℂ))
          / ((⟨0, -x⟩ : ℂ) * Dr α x r)) := by
  have hz : (⟨0, -x⟩ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  unfold RM
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have hD : Dr α x r ≠ 0 := by
    have h := norm_D_ge (ρ := r ^ α) hα hα1 hx (Real.rpow_nonneg hr0.le _)
    have hc := cos_neg_of hα hα1
    intro h0
    have e : Dr α x r = ((r ^ α : ℝ) : ℂ) ^ 2 - 2 * (⟨0, -x⟩ : ℂ) * ((r ^ α : ℝ) : ℂ) *
        (Real.cos (π * α) : ℂ) + (⟨0, -x⟩ : ℂ) ^ 2 := rfl
    rw [← e, h0, norm_zero] at h
    have : 0 < -Real.cos (π * α) * x ^ 2 := by positivity
    linarith
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key := R1_integrand hz (r ^ α) (π * α)
  have hcomb : r ^ (α * ((1:ℕ) + 1) - 1) = r ^ (α - 1) * r ^ α := by
    rw [← Real.rpow_add hr0]; congr 1; push_cast; ring
  have hs2 : ((1:ℕ) + 1 : ℝ) * π * α = 2 * (π * α) := by push_cast; ring
  have hs1 : ((1:ℕ) : ℝ) * π * α = π * α := by push_cast; ring
  have hR : RMint α x 1 r = ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) *
      (((⟨0, -x⟩ : ℂ)⁻¹ * ((r ^ α : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) * (Real.sin (2 * (π * α)) : ℂ)
        - ((r ^ α : ℝ) : ℂ) * (Real.sin (π * α) : ℂ))) / Dr α x r) := by
    unfold RMint Dr
    rw [hcomb, hs2, hs1, pow_one]
    push_cast; ring
  rw [hR]
  have hA : (⟨0, -x⟩ : ℂ)⁻¹ * ((r ^ α : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) * (Real.sin (2 * (π * α)) : ℂ)
      - ((r ^ α : ℝ) : ℂ) * (Real.sin (π * α) : ℂ)) = -((Real.sin (π * α) : ℂ) *
        ((((r ^ α : ℝ) : ℂ) ^ 2 - 2 * (⟨0, -x⟩ : ℂ) * ((r ^ α : ℝ) : ℂ) * (Real.cos (π * α) : ℂ))
          / (⟨0, -x⟩ : ℂ))) := by
    rw [← key]; ring
  rw [hA, Complex.ofReal_div]
  field_simp
end PaperVerify.MLZeros
