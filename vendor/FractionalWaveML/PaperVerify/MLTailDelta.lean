import PaperVerify.MLZerosHankel
import PaperVerify.MLZerosSplitM
import PaperVerify.MLZerosDelta
import PaperVerify.MLZerosMono
import PaperVerify.MLZeroLog

/-! # ML zeros paper, §2–3 made concrete: `δ`, the zero equation, and the coordinates `(ε,Q)`

* `delta α x = -R Γ(1-α) z` (`= -R/L`), with `z = -ix`.
* `ml_decomp`: `E_α(-ix) = α⁻¹ e^w - L + R`, `L = 1/(Γ(1-α) z)`.
* `ml_zero_iff`: `E_α(-ix) = 0 ⟺ e^w = i r₀ (1+δ)`, `r₀ = α/(Γ(1-α) x)`.
* `norm_delta_le`: `|δ| ≤ 2/x + 6.48/x²` (eq:deltacrude).
* `X e Q = (Q / cos γ(e))^{1-e}` and `wexp_X`: `w = -Q tan γ - iQ`.
* `ml_zero_iff_log`: at `(1-e, X e Q)`, with `|δ|<1`, the zero equation is the pair
  (phase) `Q = -π/2 - 2πm - Arg(1+δ)`, (modulus) `h(ε,Q) = -log|1+δ|`. -/

open Complex Real MeasureTheory Set

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

/-- `z = -ix`. -/
noncomputable def zc (x : ℝ) : ℂ := ⟨0, -x⟩

/-- `δ = -R/L = -R Γ(1-α) z`. -/
noncomputable def delta (α x : ℝ) : ℂ := -(RM α x 1) * ((Real.Gamma (1 - α) : ℝ) : ℂ) * zc x

lemma zc_ne {x : ℝ} (hx : 0 < x) : zc x ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp [zc] at this; linarith

lemma norm_zc {x : ℝ} (hx : 0 < x) : ‖zc x‖ = x := by
  simp only [zc]; rw [show (⟨0, -x⟩ : ℂ) = ((-x : ℝ) : ℂ) * I by apply Complex.ext <;> simp]
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx]

/-- (eq:splitM) with `M = 1`. -/
theorem ml_decomp {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) :
    PaperVerify.Fractional.mittagLeffler α 1 (zc x) =
      (1 / α : ℂ) * cexp (wexp α x) - ((Real.Gamma (1 - α) : ℝ) : ℂ)⁻¹ / zc x + RM α x 1 := by
  have h1 := hankel_rep hα hα1 hx
  have h2 := splitM hα hα1 hx 1
  simp only [zc]
  rw [h1, h2]
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, mul_one, pow_one]
  ring

lemma Gamma_one_sub_pos {α : ℝ} (hα1 : α < 1) : 0 < Real.Gamma (1 - α) :=
  Real.Gamma_pos_of_pos (by linarith)

/-- **the zero equation**: `E_α(-ix) = 0 ⟺ e^w = i r₀(1+δ)` with `r₀ = α/(Γ(1-α)x)`. -/
theorem ml_zero_iff {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) :
    PaperVerify.Fractional.mittagLeffler α 1 (zc x) = 0 ↔
      cexp (wexp α x) = I * ((α / (Real.Gamma (1 - α) * x) : ℝ) : ℂ) * (1 + delta α x) := by
  rw [ml_decomp hα hα1 hx]
  have hG := (Gamma_one_sub_pos hα1).ne'
  have hGc : ((Real.Gamma (1 - α) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG
  have hz := zc_ne hx
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < α).ne'
  have hzx : zc x = -(x : ℂ) * I := by apply Complex.ext <;> simp [zc]
  have key : I * ((α / (Real.Gamma (1 - α) * x) : ℝ) : ℂ) * (1 + delta α x) =
      α * (((Real.Gamma (1 - α) : ℝ) : ℂ)⁻¹ / zc x - RM α x 1) := by
    unfold delta
    rw [hzx]; push_cast
    have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
    field_simp
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  rw [key]
  constructor
  · intro h
    have : cexp (wexp α x) = α * ((1 / α : ℂ) * cexp (wexp α x)) := by field_simp
    rw [this]; congr 1; linear_combination h
  · intro h
    rw [h]; field_simp; ring

/-- (eq:delta)+(eq:deltacrude): `|δ| ≤ 2/x + 6.48/x²` for `3/5 ≤ α < 1`. -/
theorem norm_delta_le {α x : ℝ} (hα : 3/5 ≤ α) (hα1 : α < 1) (hx : 0 < x) :
    ‖delta α x‖ ≤ 2 / x + 6.48 / x ^ 2 := by
  refine le_trans ?_ (delta_crude hα hα1 hx)
  have hG := Gamma_one_sub_pos hα1
  have hc : 0 < -Real.cos (π * α) := cos_neg_of (by linarith) hα1
  have hs : 0 < Real.sin (π * α) := sin_pos_of (by linarith) hα1
  have hGa : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hrefl := Gamma_sin_div_pi (s := α) (by linarith)
  -- `sin(πα) Γ(1-α)/π = 1/Γ(α)`
  have hr : Real.sin (π * α) * Real.Gamma (1 - α) / π = 1 / Real.Gamma α := by
    have : Real.Gamma α * Real.sin (π * α) / π * Real.Gamma (1 - α) = 1 := by
      rw [hrefl]; field_simp
    rw [eq_div_iff hGa.ne']
    calc _ = Real.Gamma α * Real.sin (π * α) / π * Real.Gamma (1 - α) := by ring
      _ = 1 := this
  unfold delta
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hG.le, norm_zc hx]
  have hR := norm_R1_le (by linarith : (1:ℝ)/2 < α) hα1.le hx
  calc ‖RM α x 1‖ * Real.Gamma (1 - α) * x
      ≤ Real.sin (π * α) / (π * -Real.cos (π * α)) *
          (Real.Gamma (3 * α) / x ^ 3 + 2 * -Real.cos (π * α) * Real.Gamma (2 * α) / x ^ 2) *
          Real.Gamma (1 - α) * x := by gcongr
    _ = Real.sin (π * α) * Real.Gamma (1 - α) / π *
          (2 * Real.Gamma (2 * α) / x + Real.Gamma (3 * α) / (-Real.cos (π * α) * x ^ 2)) := by
        have hcne : Real.cos (π * α) ≠ 0 := by linarith
        field_simp; ring
    _ = _ := by rw [hr]

/-! ### coordinates `(ε, Q)` -/

/-- `x = (Q / cos γ)^α` with `α = 1 - ε`. -/
noncomputable def X (e Q : ℝ) : ℝ := (Q / Real.cos (gam e)) ^ (1 - e)

lemma gam_add {e : ℝ} (he : e < 1) : π / (2 * (1 - e)) = π / 2 + gam e := by
  unfold gam; field_simp; ring

lemma cos_gam_pos {e : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) : 0 < Real.cos (gam e) := by
  obtain ⟨h1, h2⟩ := gam_mem he0 he1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩

lemma X_pos {e Q : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) (hQ : 0 < Q) : 0 < X e Q :=
  Real.rpow_pos_of_pos (div_pos hQ (cos_gam_pos he0 he1)) _

lemma X_rpow {e Q : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) (hQ : 0 < Q) :
    X e Q ^ (1 / (1 - e)) = Q / Real.cos (gam e) := by
  unfold X
  rw [← Real.rpow_mul (div_pos hQ (cos_gam_pos he0 he1)).le]
  rw [show (1 - e) * (1 / (1 - e)) = 1 by field_simp [(by linarith : (1:ℝ) - e ≠ 0)], Real.rpow_one]

/-- `w = -Q tan γ - iQ` at `(α, x) = (1-ε, X ε Q)`. -/
theorem wexp_X {e Q : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) (hQ : 0 < Q) :
    wexp (1 - e) (X e Q) = ((-(Q * Real.tan (gam e)) : ℝ) : ℂ) + ((-Q : ℝ) : ℂ) * I := by
  unfold wexp
  rw [X_rpow he0 he1 hQ]
  have hg : (π : ℂ) / (2 * ((1 - e : ℝ) : ℂ)) = ((π / 2 + gam e : ℝ) : ℂ) := by
    rw [← gam_add (by linarith)]; push_cast; ring
  rw [hg]
  have hc := (cos_gam_pos he0 he1).ne'
  rw [show (-((π / 2 + gam e) : ℝ) * I : ℂ) = (((-(π / 2 + gam e)) : ℝ) : ℂ) * I by push_cast; ring]
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_add,
    Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.tan_eq_sin_div_cos]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> field_simp <;> ring

/-- **the zero equation in coordinates** (eq:A, eq:B): at `(1-ε, X ε Q)` with `|δ| < 1`. -/
theorem ml_zero_iff_log {e Q : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) (hQ : 0 < Q)
    (hδ : ‖delta (1 - e) (X e Q)‖ < 1) :
    PaperVerify.Fractional.mittagLeffler (1 - e) 1 (zc (X e Q)) = 0 ↔
      ∃ m : ℤ, Q = -(π / 2) - 2 * π * m - arg (1 + delta (1 - e) (X e Q)) ∧
        hfun Q e = -Real.log ‖1 + delta (1 - e) (X e Q)‖ := by
  have hX := X_pos he0 he1 hQ
  have hG : 0 < Real.Gamma e := Real.Gamma_pos_of_pos he0
  rw [ml_zero_iff (by linarith) (by linarith) hX, wexp_X he0 he1 hQ, sub_sub_cancel]
  have hr₀ : 0 < (1 - e) / (Real.Gamma e * X e Q) := div_pos (by linarith) (by positivity)
  rw [PaperVerify.MLZero.zero_iff hr₀ hδ]
  refine exists_congr fun m => and_congr Iff.rfl ?_
  have : hfun Q e = Q * Real.tan (gam e) + Real.log ((1 - e) / (Real.Gamma e * X e Q)) := by
    unfold hfun X
    have h1e : (1 - e) ≠ 0 := ne_of_gt (by linarith)
    have hcg := cos_gam_pos he0 he1
    have hb : Real.Gamma e * (Q / Real.cos (gam e)) ^ (1 - e) ≠ 0 := by positivity
    rw [Real.log_div h1e hb, Real.log_div hb h1e]
    ring
  rw [this]

end PaperVerify.MLTail
