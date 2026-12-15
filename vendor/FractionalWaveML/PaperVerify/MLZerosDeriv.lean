import PaperVerify.MLZerosSplitM
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # ML zeros paper, lem:RM — the bound for `∂ₓ R_M`

`|∂ₓR_M| ≤ M(x s_{M+1}μ_M + s_M μ_{M+1})/(πc x^{M+3}) + s_{M+1}μ_M/(πc x^{M+2})
   + (2x² s_{M+1}μ_M + 2x(c s_{M+1}+s_M)μ_{M+1} + 2c s_M μ_{M+2})/(πc² x^{M+4})`. -/

open Real MeasureTheory Set Filter Topology

namespace PaperVerify.MLZeros

variable {α : ℝ} (M : ℕ)

/-- The complex-variable kernel `Ψ(z) = z^{-M} (z S₁ - ρ S₀)/(ρ² - 2zρC + z²)`. -/
noncomputable def Ψ (α : ℝ) (M : ℕ) (ρ : ℝ) (z : ℂ) : ℂ :=
  (z ^ M)⁻¹ * ((z * (Real.sin ((M + 1) * π * α) : ℂ) - (ρ : ℂ) * (Real.sin (M * π * α) : ℂ)) /
    ((ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos (π * α) : ℂ) + z ^ 2))

/-- Its derivative. -/
noncomputable def Ψ' (α : ℝ) (M : ℕ) (ρ : ℝ) (z : ℂ) : ℂ :=
  -((M : ℂ) * z ^ (M - 1)) / (z ^ M) ^ 2 *
      ((z * (Real.sin ((M + 1) * π * α) : ℂ) - (ρ : ℂ) * (Real.sin (M * π * α) : ℂ)) /
        ((ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos (π * α) : ℂ) + z ^ 2))
    + (z ^ M)⁻¹ * (((Real.sin ((M + 1) * π * α) : ℂ) *
          ((ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos (π * α) : ℂ) + z ^ 2)
        - (z * (Real.sin ((M + 1) * π * α) : ℂ) - (ρ : ℂ) * (Real.sin (M * π * α) : ℂ)) *
          (-(2 * ρ * (Real.cos (π * α) : ℂ)) + 2 * z)) /
        ((ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos (π * α) : ℂ) + z ^ 2) ^ 2)

lemma hasDerivAt_Ψ (ρ : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hD : (ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos (π * α) : ℂ) + z ^ 2 ≠ 0) :
    HasDerivAt (Ψ α M ρ) (Ψ' α M ρ z) z := by
  have h1 : HasDerivAt (fun z : ℂ => (z ^ M)⁻¹) (-((M : ℂ) * z ^ (M - 1)) / (z ^ M) ^ 2) z := by
    exact (hasDerivAt_pow M z).inv (pow_ne_zero M hz)
  have hG : HasDerivAt (fun z : ℂ => z * (Real.sin ((M + 1) * π * α) : ℂ) -
      (ρ : ℂ) * (Real.sin (M * π * α) : ℂ)) (Real.sin ((M + 1) * π * α) : ℂ) z := by
    simpa using ((hasDerivAt_id z).mul_const (Real.sin ((M + 1) * π * α) : ℂ)).sub_const
      ((ρ : ℂ) * (Real.sin (M * π * α) : ℂ))
  have hDd : HasDerivAt (fun z : ℂ => (ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos (π * α) : ℂ) + z ^ 2)
      (-(2 * ρ * (Real.cos (π * α) : ℂ)) + 2 * z) z := by
    have a1 : HasDerivAt (fun z : ℂ => 2 * z * ρ * (Real.cos (π * α) : ℂ))
        (2 * ρ * (Real.cos (π * α) : ℂ)) z := by
      have := (((hasDerivAt_id z).const_mul (2:ℂ)).mul_const (ρ : ℂ)).mul_const
        (Real.cos (π * α) : ℂ)
      simpa using this
    have a2 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by
      convert hasDerivAt_pow 2 z using 1; simp
    have := ((hasDerivAt_const z ((ρ : ℂ) ^ 2)).sub a1).add a2
    convert this using 1; ring
  have := h1.mul (hG.div hDd hD)
  exact this

lemma norm_z (x : ℝ) (hx : 0 < x) : ‖(⟨0, -x⟩ : ℂ)‖ = x := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; rw [Real.sqrt_sq hx.le]

lemma norm_D_ge {α x ρ : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) (hρ : 0 ≤ ρ) :
    -Real.cos (π * α) * x ^ 2 ≤
      ‖(ρ : ℂ) ^ 2 - 2 * (⟨0, -x⟩ : ℂ) * ρ * (Real.cos (π * α) : ℂ) + (⟨0, -x⟩ : ℂ) ^ 2‖ := by
  have hθ1 : π / 2 ≤ π * α := by nlinarith [Real.pi_pos]
  have hθ2 : π * α ≤ π := by nlinarith [Real.pi_pos]
  have hD := (lemD x ρ (π * α) hx hρ hθ1 hθ2).1
  have hfac := D_factor x ρ (π * α)
  simp only at hD hfac
  rw [hfac] at hD
  exact hD

/-- Pointwise bound for `Ψ'` at `z = -ix`. -/
lemma norm_Ψ'_le {α x ρ : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) (hρ : 0 ≤ ρ) :
    ‖Ψ' α M ρ (⟨0, -x⟩ : ℂ)‖ ≤
      M * (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) /
          (-Real.cos (π * α) * x ^ (M + 3))
        + |Real.sin ((M + 1) * π * α)| / (-Real.cos (π * α) * x ^ (M + 2))
        + (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) *
            (2 * x + 2 * -Real.cos (π * α) * ρ) / ((-Real.cos (π * α)) ^ 2 * x ^ (M + 4)) := by
  set z : ℂ := ⟨0, -x⟩
  set c := -Real.cos (π * α)
  have hc : 0 < c := cos_neg_of hα hα1
  set s1 := |Real.sin ((M + 1) * π * α)|
  set s0 := |Real.sin (M * π * α)|
  set D := (ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos (π * α) : ℂ) + z ^ 2
  have hz : ‖z‖ = x := norm_z x hx
  have hD : c * x ^ 2 ≤ ‖D‖ := norm_D_ge hα hα1 hx hρ
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hD
  set G := z * (Real.sin ((M + 1) * π * α) : ℂ) - (ρ : ℂ) * (Real.sin (M * π * α) : ℂ)
  have hG : ‖G‖ ≤ x * s1 + ρ * s0 := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ, s1, s0]
  have hS1 : ‖(Real.sin ((M + 1) * π * α) : ℂ)‖ = s1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hD' : ‖-(2 * ρ * (Real.cos (π * α) : ℂ)) + 2 * z‖ ≤ 2 * x + 2 * c * ρ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ, hz,
      Complex.norm_ofNat, c]
    rw [abs_of_neg (by linarith : Real.cos (π * α) < 0)]; ring
  have hGD : ‖G / D‖ ≤ (x * s1 + ρ * s0) / (c * x ^ 2) := by
    rw [norm_div]; gcongr
  -- first term
  have hT1 : ‖-((M : ℂ) * z ^ (M - 1)) / (z ^ M) ^ 2 * (G / D)‖ ≤
      M * (x * s1 + ρ * s0) / (c * x ^ (M + 3)) := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
      simp only [norm_mul, norm_div, norm_neg, norm_pow, hz, Complex.norm_natCast,
        Nat.add_sub_cancel]
      have hpow : x ^ k / (x ^ (k + 1)) ^ 2 = 1 / x ^ (k + 2) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]; ring
      have hGD' : ‖G‖ / ‖D‖ ≤ (x * s1 + ρ * s0) / (c * x ^ 2) := by rw [← norm_div]; exact hGD
      calc ((k + 1 : ℕ) : ℝ) * x ^ k / (x ^ (k + 1)) ^ 2 * (‖G‖ / ‖D‖)
          = ((k + 1 : ℕ) : ℝ) * (x ^ k / (x ^ (k + 1)) ^ 2) * (‖G‖ / ‖D‖) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (1 / x ^ (k + 2)) * (‖G‖ / ‖D‖) := by rw [hpow]
        _ ≤ ((k + 1 : ℕ) : ℝ) * (1 / x ^ (k + 2)) * ((x * s1 + ρ * s0) / (c * x ^ 2)) := by
            gcongr
        _ = ((k + 1 : ℕ) : ℝ) * (x * s1 + ρ * s0) / (c * x ^ (k + 1 + 3)) := by
            field_simp; ring
  -- second term
  have hT2 : ‖(z ^ M)⁻¹ * (((Real.sin ((M + 1) * π * α) : ℂ) * D -
      G * (-(2 * ρ * (Real.cos (π * α) : ℂ)) + 2 * z)) / D ^ 2)‖ ≤
      s1 / (c * x ^ (M + 2)) + (x * s1 + ρ * s0) * (2 * x + 2 * c * ρ) / (c ^ 2 * x ^ (M + 4)) := by
    rw [norm_mul, norm_inv, norm_pow, hz]
    have e : ((Real.sin ((M + 1) * π * α) : ℂ) * D - G * (-(2 * ρ * (Real.cos (π * α) : ℂ)) + 2 * z)) / D ^ 2
        = (Real.sin ((M + 1) * π * α) : ℂ) / D - G * (-(2 * ρ * (Real.cos (π * α) : ℂ)) + 2 * z) / D ^ 2 := by
      have hD0 : D ≠ 0 := norm_pos_iff.1 hDpos
      field_simp
    rw [e]
    have h1 : ‖(Real.sin ((M + 1) * π * α) : ℂ) / D‖ ≤ s1 / (c * x ^ 2) := by
      rw [norm_div, hS1]; gcongr
    have h2 : ‖G * (-(2 * ρ * (Real.cos (π * α) : ℂ)) + 2 * z) / D ^ 2‖ ≤
        (x * s1 + ρ * s0) * (2 * x + 2 * c * ρ) / ((c * x ^ 2) ^ 2) := by
      rw [norm_div, norm_mul, norm_pow]
      gcongr
    have hsum := (norm_sub_le _ _).trans (add_le_add h1 h2)
    calc (x ^ M)⁻¹ * ‖(Real.sin ((M + 1) * π * α) : ℂ) / D -
          G * (-(2 * ρ * (Real.cos (π * α) : ℂ)) + 2 * z) / D ^ 2‖
        ≤ (x ^ M)⁻¹ * (s1 / (c * x ^ 2) + (x * s1 + ρ * s0) * (2 * x + 2 * c * ρ) / ((c * x ^ 2) ^ 2)) := by
          gcongr
      _ = _ := by field_simp; ring
  unfold Ψ'
  refine (norm_add_le _ _).trans ?_
  have := add_le_add hT1 hT2
  linarith

/-- `E(r) = e^{-r} r^{α(M+1)-1}`. -/
noncomputable def Ew (α : ℝ) (M : ℕ) (r : ℝ) : ℝ := Real.exp (-r) * r ^ (α * (M + 1) - 1)

lemma RMint_eq (x r : ℝ) :
    RMint α x M r = ((Ew α M r : ℝ) : ℂ) * Ψ α M (r ^ α) (⟨0, -x⟩ : ℂ) := by
  unfold RMint Ψ Ew; ring

lemma hasDerivAt_z (x : ℝ) : HasDerivAt (fun x : ℝ => (⟨0, -x⟩ : ℂ)) (-Complex.I) x := by
  have e : (fun x : ℝ => (⟨0, -x⟩ : ℂ)) = fun x : ℝ => (x : ℂ) * (-Complex.I) := by
    funext x; apply Complex.ext <;> simp
  rw [e]
  have := ((hasDerivAt_id x).ofReal_comp).mul_const (-Complex.I)
  simpa using this

lemma z_ne (x : ℝ) (hx : 0 < x) : (⟨0, -x⟩ : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

lemma hasDerivAt_RMint (hα : 1/2 < α) (hα1 : α < 1) {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    HasDerivAt (fun x => RMint α x M r)
      (((Ew α M r : ℝ) : ℂ) * (Ψ' α M (r ^ α) (⟨0, -x⟩ : ℂ) * (-Complex.I))) x := by
  have hρ : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
  have hD : ((r ^ α : ℝ) : ℂ) ^ 2 - 2 * (⟨0, -x⟩ : ℂ) * ((r ^ α : ℝ) : ℂ) * (Real.cos (π * α) : ℂ)
      + (⟨0, -x⟩ : ℂ) ^ 2 ≠ 0 := by
    have h := norm_D_ge hα hα1 hx hρ
    have hc := cos_neg_of hα hα1
    intro h0; rw [h0, norm_zero] at h
    have : 0 < -Real.cos (π * α) * x ^ 2 := by positivity
    linarith
  have hΨ := hasDerivAt_Ψ M (α := α) (r ^ α) (z_ne x hx) hD
  have := (hΨ.comp x (hasDerivAt_z x)).const_mul ((Ew α M r : ℝ) : ℂ)
  have e : (fun x => RMint α x M r) = fun x => ((Ew α M r : ℝ) : ℂ) *
      (Ψ α M (r ^ α) ∘ fun x : ℝ => (⟨0, -x⟩ : ℂ)) x := by
    funext x; rw [RMint_eq]; rfl
  rw [e]; exact this

/-- Gamma integrands `e^{-r} r^{α(M+1+k)-1}`. -/
noncomputable def gk (α : ℝ) (M k : ℕ) (r : ℝ) : ℝ := Real.exp (-r) * r ^ (α * (M + 1 + k) - 1)

lemma Ew_mul_pow {r : ℝ} (hr : 0 < r) (k : ℕ) : Ew α M r * (r ^ α) ^ k = gk α M k r := by
  unfold Ew gk
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]; ring_nf

lemma integrableOn_gk (hα : 0 < α) (k : ℕ) : IntegrableOn (gk α M k) (Ioi 0) :=
  Real.GammaIntegral_convergent (by positivity : 0 < α * (M + 1 + k))

lemma integral_gk (hα : 0 < α) (k : ℕ) : ∫ r in Ioi (0:ℝ), gk α M k r = Real.Gamma (α * (M + 1 + k)) :=
  (Real.Gamma_eq_integral (by positivity)).symm

/-- Coefficients of the pointwise bound as a quadratic in `ρ`. -/
noncomputable def a0 (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  M * x * |Real.sin ((M + 1) * π * α)| / (-Real.cos (π * α) * x ^ (M + 3))
    + |Real.sin ((M + 1) * π * α)| / (-Real.cos (π * α) * x ^ (M + 2))
    + 2 * x ^ 2 * |Real.sin ((M + 1) * π * α)| / ((-Real.cos (π * α)) ^ 2 * x ^ (M + 4))
noncomputable def a1 (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  M * |Real.sin (M * π * α)| / (-Real.cos (π * α) * x ^ (M + 3))
    + 2 * x * (-Real.cos (π * α) * |Real.sin ((M + 1) * π * α)| + |Real.sin (M * π * α)|) /
      ((-Real.cos (π * α)) ^ 2 * x ^ (M + 4))
noncomputable def a2 (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  2 * -Real.cos (π * α) * |Real.sin (M * π * α)| / ((-Real.cos (π * α)) ^ 2 * x ^ (M + 4))

lemma norm_Ψ'_le_poly {α x ρ : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) (hρ : 0 ≤ ρ) :
    ‖Ψ' α M ρ (⟨0, -x⟩ : ℂ)‖ ≤ a0 α M x + a1 α M x * ρ + a2 α M x * ρ ^ 2 := by
  refine (norm_Ψ'_le M hα hα1 hx hρ).trans (le_of_eq ?_)
  have hc := cos_neg_of hα hα1
  unfold a0 a1 a2
  field_simp
  ring

lemma a_mono {α x xl X : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hxl : 0 < xl) (h1 : xl ≤ x)
    (h2 : x ≤ X) :
    a0 α M x ≤ M * X * |Real.sin ((M + 1) * π * α)| / (-Real.cos (π * α) * xl ^ (M + 3))
      + |Real.sin ((M + 1) * π * α)| / (-Real.cos (π * α) * xl ^ (M + 2))
      + 2 * X ^ 2 * |Real.sin ((M + 1) * π * α)| / ((-Real.cos (π * α)) ^ 2 * xl ^ (M + 4)) ∧
    a1 α M x ≤ M * |Real.sin (M * π * α)| / (-Real.cos (π * α) * xl ^ (M + 3))
      + 2 * X * (-Real.cos (π * α) * |Real.sin ((M + 1) * π * α)| + |Real.sin (M * π * α)|) /
        ((-Real.cos (π * α)) ^ 2 * xl ^ (M + 4)) ∧
    a2 α M x ≤ 2 * -Real.cos (π * α) * |Real.sin (M * π * α)| /
      ((-Real.cos (π * α)) ^ 2 * xl ^ (M + 4)) := by
  have hc := cos_neg_of hα hα1
  have hx : 0 < x := lt_of_lt_of_le hxl h1
  have hX : 0 < X := lt_of_lt_of_le hx h2
  unfold a0 a1 a2
  refine ⟨?_, ?_, ?_⟩ <;> gcongr <;> positivity

/-- The `x`-derivative integrand. -/
noncomputable def dRMint (α x : ℝ) (M : ℕ) (r : ℝ) : ℂ :=
  ((Ew α M r : ℝ) : ℂ) * (Ψ' α M (r ^ α) (⟨0, -x⟩ : ℂ) * (-Complex.I))

lemma measurable_dRMint (α x : ℝ) (M : ℕ) : Measurable (dRMint α x M) := by
  unfold dRMint Ψ' Ew; fun_prop

lemma norm_dRMint_le (hα : 1/2 < α) (hα1 : α < 1) {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    ‖dRMint α x M r‖ ≤ a0 α M x * gk α M 0 r + a1 α M x * gk α M 1 r + a2 α M x * gk α M 2 r := by
  have hρ : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
  have hE : 0 ≤ Ew α M r := by unfold Ew; positivity
  unfold dRMint
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hE]
  have h := norm_Ψ'_le_poly M (α := α) hα hα1 hx hρ
  calc Ew α M r * ‖Ψ' α M (r ^ α) (⟨0, -x⟩ : ℂ)‖
      ≤ Ew α M r * (a0 α M x + a1 α M x * r ^ α + a2 α M x * (r ^ α) ^ 2) := by gcongr
    _ = a0 α M x * (Ew α M r * (r ^ α) ^ 0) + a1 α M x * (Ew α M r * (r ^ α) ^ 1)
        + a2 α M x * (Ew α M r * (r ^ α) ^ 2) := by ring
    _ = _ := by rw [Ew_mul_pow M hr 0, Ew_mul_pow M hr 1, Ew_mul_pow M hr 2]

/-- **Differentiation under the integral sign.** -/
theorem hasDerivAt_RM (hα : 1/2 < α) (hα1 : α < 1) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (fun x => RM α x M) (-(1 / π : ℂ) * ∫ r in Ioi (0:ℝ), dRMint α x₀ M r) x₀ := by
  have hα0 : 0 < α := by linarith
  set xl := x₀ / 2
  set X := 3 * x₀ / 2
  have hxl : 0 < xl := by positivity
  set A0 := M * X * |Real.sin ((M + 1) * π * α)| / (-Real.cos (π * α) * xl ^ (M + 3))
      + |Real.sin ((M + 1) * π * α)| / (-Real.cos (π * α) * xl ^ (M + 2))
      + 2 * X ^ 2 * |Real.sin ((M + 1) * π * α)| / ((-Real.cos (π * α)) ^ 2 * xl ^ (M + 4))
  set A1 := M * |Real.sin (M * π * α)| / (-Real.cos (π * α) * xl ^ (M + 3))
      + 2 * X * (-Real.cos (π * α) * |Real.sin ((M + 1) * π * α)| + |Real.sin (M * π * α)|) /
        ((-Real.cos (π * α)) ^ 2 * xl ^ (M + 4))
  set A2 := 2 * -Real.cos (π * α) * |Real.sin (M * π * α)| /
      ((-Real.cos (π * α)) ^ 2 * xl ^ (M + 4))
  have hball : ∀ x ∈ Metric.ball x₀ (x₀ / 2), xl ≤ x ∧ x ≤ X := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    constructor <;> simp only [xl, X] <;> linarith [hx.1, hx.2]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x r => RMint α x M r) (F' := fun x r => dRMint α x M r) (x₀ := x₀)
    (μ := volume.restrict (Ioi 0)) (s := Metric.ball x₀ (x₀ / 2))
    (bound := fun r => A0 * gk α M 0 r + A1 * gk α M 1 r + A2 * gk α M 2 r)
    (Metric.ball_mem_nhds x₀ (by positivity))
    (Eventually.of_forall fun x => (measurable_RMint α x M).aestronglyMeasurable)
    (integrableOn_RMint hα hα1 hx₀ M)
    (measurable_dRMint α x₀ M).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr x hx
      have hr0 : 0 < r := hr
      obtain ⟨h1, h2⟩ := hball x hx
      have hxpos : 0 < x := lt_of_lt_of_le hxl h1
      obtain ⟨b0, b1, b2⟩ := a_mono M hα hα1 hxl h1 h2
      have hg0 : 0 ≤ gk α M 0 r := by unfold gk; positivity
      have hg1 : 0 ≤ gk α M 1 r := by unfold gk; positivity
      have hg2 : 0 ≤ gk α M 2 r := by unfold gk; positivity
      refine (norm_dRMint_le M hα hα1 hxpos hr0).trans ?_
      gcongr)
    (((((integrableOn_gk M hα0 0).const_mul A0).add ((integrableOn_gk M hα0 1).const_mul A1)).add
      ((integrableOn_gk M hα0 2).const_mul A2)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr x hx
      exact hasDerivAt_RMint M hα hα1 (lt_of_lt_of_le hxl (hball x hx).1) hr)
  unfold RM
  exact hmain.2.const_mul _

/-- **lem:RM, the bound for `∂ₓR_M`.** -/
theorem norm_deriv_RM_le (hα : 1/2 < α) (hα1 : α < 1) {x : ℝ} (hx : 0 < x) :
    ‖(-(1 / π : ℂ)) * ∫ r in Ioi (0:ℝ), dRMint α x M r‖ ≤
      (a0 α M x * Real.Gamma (α * (M + 1 + 0)) + a1 α M x * Real.Gamma (α * (M + 1 + 1)) +
        a2 α M x * Real.Gamma (α * (M + 1 + 2))) / π := by
  have hα0 : 0 < α := by linarith
  have hc := cos_neg_of hα hα1
  have ha0 : 0 ≤ a0 α M x := by unfold a0; positivity
  have ha1 : 0 ≤ a1 α M x := by unfold a1; positivity
  have ha2 : 0 ≤ a2 α M x := by unfold a2; positivity
  have hg := ((((integrableOn_gk M hα0 0).const_mul (a0 α M x)).add
    ((integrableOn_gk M hα0 1).const_mul (a1 α M x))).add
      ((integrableOn_gk M hα0 2).const_mul (a2 α M x)))
  have hint : ‖∫ r in Ioi (0:ℝ), dRMint α x M r‖ ≤ ∫ r in Ioi (0:ℝ),
      (a0 α M x * gk α M 0 r + a1 α M x * gk α M 1 r + a2 α M x * gk α M 2 r) :=
    norm_integral_le_of_norm_le hg
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact norm_dRMint_le M hα hα1 hx hr)
  have hval : ∫ r in Ioi (0:ℝ),
      (a0 α M x * gk α M 0 r + a1 α M x * gk α M 1 r + a2 α M x * gk α M 2 r) =
      a0 α M x * Real.Gamma (α * (M + 1 + 0)) + a1 α M x * Real.Gamma (α * (M + 1 + 1)) +
        a2 α M x * Real.Gamma (α * (M + 1 + 2)) := by
    rw [integral_add (f := fun r => a0 α M x * gk α M 0 r + a1 α M x * gk α M 1 r)
      (g := fun r => a2 α M x * gk α M 2 r)
      (((integrableOn_gk M hα0 0).const_mul _).add ((integrableOn_gk M hα0 1).const_mul _))
      ((integrableOn_gk M hα0 2).const_mul _)]
    rw [integral_add (f := fun r => a0 α M x * gk α M 0 r) (g := fun r => a1 α M x * gk α M 1 r)
      ((integrableOn_gk M hα0 0).const_mul _) ((integrableOn_gk M hα0 1).const_mul _)]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_gk M hα0, integral_gk M hα0, integral_gk M hα0]
    push_cast; ring_nf
  rw [hval] at hint
  have hπn : ‖(-(1 / π : ℂ))‖ = π⁻¹ := by
    rw [norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      one_div]
  rw [norm_mul, hπn]
  push_cast at hint ⊢
  calc π⁻¹ * ‖∫ r in Ioi (0:ℝ), dRMint α x M r‖ ≤ π⁻¹ * (a0 α M x * Real.Gamma (α * (M + 1 + 0)) +
      a1 α M x * Real.Gamma (α * (M + 1 + 1)) + a2 α M x * Real.Gamma (α * (M + 1 + 2))) := by
        gcongr
    _ = _ := by ring

end PaperVerify.MLZeros
