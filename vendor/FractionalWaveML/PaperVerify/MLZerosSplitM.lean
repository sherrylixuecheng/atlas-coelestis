import PaperVerify.MLZerosRemainder
import PaperVerify.MLZerosSplit

/-! # ML zeros paper, (eq:splitM) — integrated form

Starting from the collapsed Hankel integral
`-(s/π) ∫₀^∞ e^{-r} r^{α-1} z/D(r) dr` (`z = -ix`, `s = sin πα`), integrating the pointwise
splitting term by term and using `Γ(p) sin(πp)/π = 1/Γ(1-p)` gives `-L_M + R_M` with
`L_M = ∑_{j=1}^M 1/(Γ(1-αj) z^j)`. -/

open Real MeasureTheory Set Finset

namespace PaperVerify.MLZeros

/-- `D(r) = ρ² - 2zρ cos πα + z²` with `ρ = r^α`. -/
noncomputable def Dr (α x r : ℝ) : ℂ :=
  ((r ^ α : ℝ) : ℂ) ^ 2 - 2 * (⟨0, -x⟩ : ℂ) * ((r ^ α : ℝ) : ℂ) * (Real.cos (π * α) : ℂ)
    + (⟨0, -x⟩ : ℂ) ^ 2

lemma cos_neg_of {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) : 0 < -Real.cos (π * α) := by
  have h1 : π / 2 < π * α := by nlinarith [Real.pi_pos]
  have h2 : π * α ≤ π := by nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  rw [Real.cos_pi_div_two] at this; linarith

lemma sin_pos_of {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) : 0 < Real.sin (π * α) :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

lemma rpow_combine {r : ℝ} (hr : 0 < r) (α : ℝ) (m : ℕ) :
    r ^ (α - 1) * (r ^ α) ^ m = r ^ (α * (m + 1) - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]; ring_nf

/-- Pointwise form after multiplying by `e^{-r} r^{α-1}`. -/
lemma pointwise {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) (M : ℕ) {r : ℝ}
    (hr : 0 < r) :
    ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) / Dr α x r) =
      ∑ m ∈ range M, ((Real.exp (-r) * r ^ (α * (m + 1) - 1) : ℝ) : ℂ) *
          ((Real.sin ((m + 1 : ℕ) * (π * α)) : ℂ) /
            ((Real.sin (π * α) : ℂ) * (⟨0, -x⟩ : ℂ) ^ (m + 1)))
        + (Real.sin (π * α) : ℂ)⁻¹ * RMint α x M r := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = r ^ α := ⟨_, rfl⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = π * α := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = ⟨0, -x⟩ := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact Real.rpow_pos_of_pos hr _
  have hz : z ≠ 0 := by
    intro h; have := congrArg Complex.im h; rw [hzdef] at this; simp at this; linarith
  have hs : 0 < Real.sin θ := by rw [hθdef]; exact sin_pos_of hα hα1
  have hc : 0 < -Real.cos θ := by rw [hθdef]; exact cos_neg_of hα hα1
  have hθ1 : π / 2 ≤ θ := by rw [hθdef]; nlinarith [Real.pi_pos]
  have hθ2 : θ ≤ π := by rw [hθdef]; nlinarith [Real.pi_pos]
  have ha : (⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ : ℂ) = (ρ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hb : (⟨ρ * Real.cos θ, -(ρ * Real.sin θ)⟩ : ℂ) =
      (ρ : ℂ) * Complex.exp (-(θ * Complex.I)) := by
    rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hD : (-Real.cos θ) * x ^ 2 ≤ ‖(z - (ρ : ℂ) * Complex.exp (θ * Complex.I)) *
      (z - (ρ : ℂ) * Complex.exp (-(θ * Complex.I)))‖ := by
    rw [hzdef, ← ha, ← hb]; exact (lemD x ρ θ hx hρ.le hθ1 hθ2).1
  have hfac : (z - (ρ : ℂ) * Complex.exp (θ * Complex.I)) *
      (z - (ρ : ℂ) * Complex.exp (-(θ * Complex.I))) =
      (ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos θ : ℂ) + z ^ 2 := by
    rw [hzdef, ← ha, ← hb]; exact D_factor x ρ θ
  have hDpos : 0 < ‖(z - (ρ : ℂ) * Complex.exp (θ * Complex.I)) *
      (z - (ρ : ℂ) * Complex.exp (-(θ * Complex.I)))‖ := lt_of_lt_of_le (by positivity) hD
  have hne := norm_pos_iff.1 hDpos
  have hza : z - (ρ : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := left_ne_zero_of_mul hne
  have hzb : z - (ρ : ℂ) * Complex.exp (-(θ * Complex.I)) ≠ 0 := right_ne_zero_of_mul hne
  have hsplit := integrand_split M hz hρ.ne' hs.ne' hza hzb
  have hDr : Dr α x r = (ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos θ : ℂ) + z ^ 2 := by
    unfold Dr; rw [← hρdef, ← hθdef, ← hzdef]
  unfold RMint
  rw [← hρdef, ← hθdef, ← hzdef, hDr, ← hfac, hsplit, mul_add, Finset.mul_sum]
  have hcomb : ∀ m : ℕ, r ^ (α * (m + 1) - 1) = r ^ (α - 1) * ρ ^ m := fun m => by
    rw [hρdef, rpow_combine hr α m]
  have hθm : ∀ m : ℕ, ((m:ℝ) + 1) * π * α = (m + 1 : ℕ) * θ := fun m => by
    rw [hθdef]; push_cast; ring
  have hθM : (M:ℝ) * π * α = M * θ := by rw [hθdef]; ring
  rw [hθm M, hθM]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [hcomb m]
    push_cast
    ring
  · rw [hcomb M]
    have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hzM : z ^ M ≠ 0 := pow_ne_zero _ hz
    push_cast
    field_simp

lemma measurable_RMint (α x : ℝ) (M : ℕ) : Measurable (RMint α x M) := by
  unfold RMint; fun_prop

lemma integrableOn_RMint {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) (M : ℕ) :
    IntegrableOn (RMint α x M) (Ioi 0) := by
  have hc := cos_neg_of hα hα1
  have hp1 : 0 < (M + 1 : ℝ) * α := by positivity
  have hp2 : 0 < (M + 2 : ℝ) * α := by positivity
  have hI1 := Real.GammaIntegral_convergent hp1
  have hI2 := Real.GammaIntegral_convergent hp2
  refine ((((hI1.const_mul (x * |Real.sin ((M + 1) * π * α)|)).add
    (hI2.const_mul |Real.sin (M * π * α)|)).div_const
      (-Real.cos (π * α) * x ^ (M + 2)))).mono' (measurable_RMint α x M).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact norm_RMint_le hα.le hα1.le hx M hr hc

/-- **(eq:splitM), integrated.** -/
theorem splitM {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) (M : ℕ) :
    -((Real.sin (π * α) / π : ℝ) : ℂ) *
        ∫ r in Ioi (0:ℝ), ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) / Dr α x r)
      = -(∑ m ∈ range M, ((Real.Gamma (1 - α * (m + 1)))⁻¹ : ℂ) / (⟨0, -x⟩ : ℂ) ^ (m + 1))
        + RM α x M := by
  have hs := sin_pos_of hα hα1
  have hsC : (Real.sin (π * α) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp : ∀ m : ℕ, 0 < α * (m + 1) := fun m => by positivity
  have hterm : ∀ m : ℕ, IntegrableOn (fun r : ℝ => ((Real.exp (-r) * r ^ (α * (m + 1) - 1) : ℝ) : ℂ) *
      ((Real.sin ((m + 1 : ℕ) * (π * α)) : ℂ) /
        ((Real.sin (π * α) : ℂ) * (⟨0, -x⟩ : ℂ) ^ (m + 1)))) (Ioi 0) := fun m =>
    ((Real.GammaIntegral_convergent (hp m)).ofReal).mul_const _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => pointwise hα hα1 hx M hr),
    integral_add (integrable_finsetSum _ fun m _ => hterm m)
      ((integrableOn_RMint hα hα1 hx M).const_mul _),
    integral_finsetSum _ fun m _ => hterm m, integral_const_mul]
  have hint : ∀ m : ℕ, ∫ r in Ioi (0:ℝ), ((Real.exp (-r) * r ^ (α * (m + 1) - 1) : ℝ) : ℂ) *
      ((Real.sin ((m + 1 : ℕ) * (π * α)) : ℂ) /
        ((Real.sin (π * α) : ℂ) * (⟨0, -x⟩ : ℂ) ^ (m + 1))) =
      ((Real.Gamma (α * (m + 1)) : ℝ) : ℂ) * ((Real.sin ((m + 1 : ℕ) * (π * α)) : ℂ) /
        ((Real.sin (π * α) : ℂ) * (⟨0, -x⟩ : ℂ) ^ (m + 1))) := fun m => by
    rw [integral_mul_const, integral_complex_ofReal, Real.Gamma_eq_integral (hp m)]
  simp_rw [hint]
  have hrefl : ∀ m : ℕ, ((Real.Gamma (α * (m + 1)) : ℝ) : ℂ) * (Real.sin ((m + 1 : ℕ) * (π * α)) : ℂ)
      = (π : ℂ) * ((Real.Gamma (1 - α * (m + 1)))⁻¹ : ℂ) := fun m => by
    have h := Gamma_sin_div_pi (hp m)
    have e : ((m + 1 : ℕ) : ℝ) * (π * α) = π * (α * (m + 1)) := by push_cast; ring
    have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    rw [e, show ((Real.Gamma (1 - α * (m + 1)) : ℂ))⁻¹ =
      (((Real.Gamma (1 - α * (m + 1)))⁻¹ : ℝ) : ℂ) by push_cast; rfl, ← h]
    push_cast; field_simp
  unfold RM
  have hπC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : (⟨0, -x⟩ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hzm : (⟨0, -x⟩ : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hz
    have := hrefl m
    rw [Complex.ofReal_div]
    field_simp
    have h2 : ((Real.Gamma (α * (m + 1)) : ℝ) : ℂ) * (Real.sin (π * α * ((m + 1 : ℕ) : ℝ)) : ℂ)
        = (π : ℂ) * ((Real.Gamma (1 - α * (m + 1)))⁻¹ : ℂ) := by
      rw [show π * α * ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (π * α) by ring]; exact this
    linear_combination (-1 : ℂ) * h2
  · rw [Complex.ofReal_div]; field_simp

end PaperVerify.MLZeros
