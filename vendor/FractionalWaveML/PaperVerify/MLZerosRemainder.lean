import PaperVerify.MLImaginaryZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # ML zeros paper, lem:RM (first bound) and lem:R (`|R| ≤ β₀`)

With `z = -ix`, `ρ = r^α`, `D(r) = ρ² - 2zρ cos πα + z²`, `c = -cos πα`,
`R_M = -(1/π) ∫₀^∞ e^{-r} r^{α(M+1)-1} z^{-M} (z sin((M+1)πα) - ρ sin(Mπα)) / D(r) dr`
satisfies `|R_M| ≤ (x s_{M+1} μ_M + s_M μ_{M+1}) / (π c x^{M+2})`,
`μ_j = Γ((j+1)α)`, `s_j = |sin(jπα)|`. For `M = 1` this is `β₀`. -/

open Real MeasureTheory Set

namespace PaperVerify.MLZeros

/-- The integrand of `R_M`. -/
noncomputable def RMint (α x : ℝ) (M : ℕ) (r : ℝ) : ℂ :=
  ((Real.exp (-r) * r ^ (α * (M + 1) - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) ^ M)⁻¹ *
    (((⟨0, -x⟩ : ℂ) * (Real.sin ((M + 1) * π * α) : ℂ) - ((r ^ α : ℝ) : ℂ) * (Real.sin (M * π * α) : ℂ)) /
      (((r ^ α : ℝ) : ℂ) ^ 2 - 2 * (⟨0, -x⟩ : ℂ) * ((r ^ α : ℝ) : ℂ) * (Real.cos (π * α) : ℂ)
        + (⟨0, -x⟩ : ℂ) ^ 2))

noncomputable def RM (α x : ℝ) (M : ℕ) : ℂ := -(1 / π : ℂ) * ∫ r in Ioi (0:ℝ), RMint α x M r

lemma norm_RMint_le {α x : ℝ} (hα : 1/2 ≤ α) (hα1 : α ≤ 1) (hx : 0 < x) (M : ℕ) {r : ℝ}
    (hr : 0 < r) (hc : 0 < -Real.cos (π * α)) :
    ‖RMint α x M r‖ ≤ (x * |Real.sin ((M + 1) * π * α)| *
        (Real.exp (-r) * r ^ ((M + 1) * α - 1)) +
      |Real.sin (M * π * α)| * (Real.exp (-r) * r ^ ((M + 2) * α - 1))) /
      (-Real.cos (π * α) * x ^ (M + 2)) := by
  set ρ := r ^ α
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hr.le _
  have hθ1 : π / 2 ≤ π * α := by nlinarith [Real.pi_pos]
  have hθ2 : π * α ≤ π := by nlinarith [Real.pi_pos]
  have hD := (lemD x ρ (π * α) hx hρ hθ1 hθ2).1
  have hfac := D_factor x ρ (π * α)
  simp only at hD hfac
  rw [hfac] at hD
  set z : ℂ := ⟨0, -x⟩
  have hz : ‖z‖ = x := by
    simp only [z]
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; rw [Real.sqrt_sq hx.le]
  set c := -Real.cos (π * α)
  set D := (ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos (π * α) : ℂ) + z ^ 2
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hD
  set E := Real.exp (-r) * r ^ (α * (M + 1) - 1)
  have hE : 0 ≤ E := by positivity
  have hnum : ‖z * (Real.sin ((M + 1) * π * α) : ℂ) - (ρ : ℂ) * (Real.sin (M * π * α) : ℂ)‖ ≤
      x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
  have hE1 : E = Real.exp (-r) * r ^ ((M + 1) * α - 1) := by simp only [E]; ring_nf
  have hE2 : E * ρ = Real.exp (-r) * r ^ ((M + 2) * α - 1) := by
    simp only [E, ρ]
    rw [mul_assoc, ← Real.rpow_add hr]; ring_nf
  unfold RMint
  rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hE, norm_inv,
    norm_pow, hz]
  have hxM : 0 < x ^ M := pow_pos hx M
  have hc' : 0 < c := hc
  calc E * (x ^ M)⁻¹ * (‖z * (Real.sin ((M + 1) * π * α) : ℂ) - (ρ : ℂ) * (Real.sin (M * π * α) : ℂ)‖ / ‖D‖)
      ≤ E * (x ^ M)⁻¹ * ((x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) /
          (c * x ^ 2)) := by
        gcongr
    _ = (x * |Real.sin ((M + 1) * π * α)| * E + |Real.sin (M * π * α)| * (E * ρ)) /
          (c * x ^ (M + 2)) := by
        field_simp; ring
    _ = _ := by rw [hE2, hE1]

/-- **lem:RM, first bound.** -/
theorem norm_RM_le {α x : ℝ} (hα : 1/2 < α) (hα1 : α ≤ 1) (hx : 0 < x) (M : ℕ) :
    ‖RM α x M‖ ≤ (x * |Real.sin ((M + 1) * π * α)| * Real.Gamma ((M + 1) * α) +
      |Real.sin (M * π * α)| * Real.Gamma ((M + 2) * α)) / (π * -Real.cos (π * α) * x ^ (M + 2)) := by
  have hc : 0 < -Real.cos (π * α) := by
    have h1 : π / 2 < π * α := by nlinarith [Real.pi_pos]
    have h2 : π * α ≤ π := by nlinarith [Real.pi_pos]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1
    rw [Real.cos_pi_div_two] at this; linarith
  set c := -Real.cos (π * α)
  set s1 := |Real.sin ((M + 1) * π * α)|
  set s0 := |Real.sin (M * π * α)|
  have hp1 : 0 < (M + 1 : ℝ) * α := by positivity
  have hp2 : 0 < (M + 2 : ℝ) * α := by positivity
  have hI1 := Real.GammaIntegral_convergent hp1
  have hI2 := Real.GammaIntegral_convergent hp2
  have hden : 0 < c * x ^ (M + 2) := by positivity
  set g : ℝ → ℝ := fun r => (x * s1 * (Real.exp (-r) * r ^ ((M + 1) * α - 1)) +
      s0 * (Real.exp (-r) * r ^ ((M + 2) * α - 1))) / (c * x ^ (M + 2))
  have hg : IntegrableOn g (Ioi 0) :=
    ((hI1.const_mul (x * s1)).add (hI2.const_mul s0)).div_const _
  have hint : ‖∫ r in Ioi (0:ℝ), RMint α x M r‖ ≤ ∫ r in Ioi (0:ℝ), g r := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_RMint_le hα.le hα1 hx M hr hc
  have hgval : ∫ r in Ioi (0:ℝ), g r = (x * s1 * Real.Gamma ((M + 1) * α) +
      s0 * Real.Gamma ((M + 2) * α)) / (c * x ^ (M + 2)) := by
    simp only [g]
    rw [integral_div, integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
      integral_const_mul, ← Real.Gamma_eq_integral hp1, ← Real.Gamma_eq_integral hp2]
  unfold RM
  rw [norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc π⁻¹ * ‖∫ r in Ioi (0:ℝ), RMint α x M r‖ ≤ π⁻¹ * ∫ r in Ioi (0:ℝ), g r := by gcongr
    _ = _ := by rw [hgval]; field_simp

/-- **lem:R, `|R| ≤ β₀`** (the case `M = 1`): `β₀ = (s/(πc))(μ₂/x³ + 2cμ₁/x²)`. -/
theorem norm_R1_le {α x : ℝ} (hα : 1/2 < α) (hα1 : α ≤ 1) (hx : 0 < x) :
    ‖RM α x 1‖ ≤ Real.sin (π * α) / (π * -Real.cos (π * α)) *
      (Real.Gamma (3 * α) / x ^ 3 + 2 * -Real.cos (π * α) * Real.Gamma (2 * α) / x ^ 2) := by
  refine (norm_RM_le hα hα1 hx 1).trans (le_of_eq ?_)
  have hs : 0 ≤ Real.sin (π * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  have hc : 0 < -Real.cos (π * α) := by
    have h1 : π / 2 < π * α := by nlinarith [Real.pi_pos]
    have h2 : π * α ≤ π := by nlinarith [Real.pi_pos]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1
    rw [Real.cos_pi_div_two] at this; linarith
  have e2 : Real.sin ((1 + 1) * π * α) = 2 * Real.sin (π * α) * Real.cos (π * α) := by
    rw [show (1 + 1) * π * α = 2 * (π * α) by ring, Real.sin_two_mul]
  push_cast
  rw [e2, one_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_neg (by linarith : Real.cos (π * α) < 0)]
  have e3 : ((1:ℝ) + 1) * α = 2 * α := by ring
  have e4 : ((1:ℝ) + 2) * α = 3 * α := by ring
  rw [e3, e4]
  have hx' : x ≠ 0 := hx.ne'
  field_simp
  ring

end PaperVerify.MLZeros
