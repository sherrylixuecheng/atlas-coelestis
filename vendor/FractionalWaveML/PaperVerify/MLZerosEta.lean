import PaperVerify.MLZerosSplitM
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # ML zeros paper, lem:eta (conditional on the Hankel representation (eq:rep))

For `1/2 < α < 1`, if `𝓔(x) = (1/α) e^{w} - (s/π)∫₀^∞ e^{-r} r^{α-1} z/D(r) dr` for all `x > 0`
(the collapsed Hankel representation; `z = -ix`, `w = x^{1/α} e^{-iπ/(2α)}`), then
`x 𝓔(x) → -i/Γ(1-α)` as `x → ∞`. The proof uses (eq:splitM) with `M = 1` and `|R| ≤ β₀`. -/

open Real MeasureTheory Set Filter Topology Finset

namespace PaperVerify.MLZeros

/-- The exponential term `w = x^{1/α} e^{-iπ/(2α)}`. -/
noncomputable def wexp (α x : ℝ) : ℂ :=
  ((x ^ (1 / α) : ℝ) : ℂ) * Complex.exp (-(π / (2 * α)) * Complex.I)

lemma re_wexp (α x : ℝ) : (wexp α x).re = x ^ (1 / α) * Real.cos (π / (2 * α)) := by
  unfold wexp
  rw [Complex.re_ofReal_mul, show (-(π / (2 * α)) * Complex.I : ℂ) = ((-(π / (2 * α)) : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma tendsto_x_mul_exp_w {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) :
    Tendsto (fun x : ℝ => (x : ℂ) / α * Complex.exp (wexp α x)) atTop (𝓝 0) := by
  set k := -Real.cos (π / (2 * α))
  have hk : 0 < k := by
    have h1 : π / 2 < π / (2 * α) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_pos]
    have h2 : π / (2 * α) < π := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2.le h1
    rw [Real.cos_pi_div_two] at this; simp only [k]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ => x / α * Real.exp (-(k * x))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hk)
    have h2 := (this.div_const (k * α))
    rw [zero_div] at h2
    refine h2.congr' (eventually_of_mem (Ioi_mem_atTop 0) fun x _ => ?_)
    simp only [Function.comp_apply, id, pow_one]
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith), Complex.norm_exp, re_wexp]
  gcongr
  -- x^{1/α} cos(π/(2α)) ≤ -k x
  have hpow : x ≤ x ^ (1 / α) := by
    have : (1:ℝ) ≤ 1 / α := by rw [le_div_iff₀ (by linarith)]; linarith
    calc x = x ^ (1:ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (1 / α) := Real.rpow_le_rpow_of_exponent_le hx this
  have : x ^ (1 / α) * Real.cos (π / (2 * α)) = -(k * x ^ (1 / α)) := by simp only [k]; ring
  rw [this]
  nlinarith

/-- **lem:eta** (given the Hankel representation). -/
theorem lem_eta {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (𝓔 : ℝ → ℂ)
    (hrep : ∀ x : ℝ, 0 < x → 𝓔 x = (1 / α : ℂ) * Complex.exp (wexp α x) +
      -((Real.sin (π * α) / π : ℝ) : ℂ) *
        ∫ r in Ioi (0:ℝ), ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) / Dr α x r)) :
    Tendsto (fun x : ℝ => (x : ℂ) * 𝓔 x) atTop
      (𝓝 (-Complex.I / (Real.Gamma (1 - α) : ℂ))) := by
  have hdec : ∀ x : ℝ, 0 < x → (x : ℂ) * 𝓔 x = (x : ℂ) / α * Complex.exp (wexp α x)
      + (-Complex.I / (Real.Gamma (1 - α) : ℂ)) + (x : ℂ) * RM α x 1 := by
    intro x hx
    rw [hrep x hx, splitM hα hα1 hx 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, pow_one, mul_one]
    have hz : (⟨0, -x⟩ : ℂ) = -(x : ℂ) * Complex.I := by apply Complex.ext <;> simp
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [hz]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  -- x R → 0
  have hR : Tendsto (fun x : ℝ => (x : ℂ) * RM α x 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set A := Real.sin (π * α) / (π * -Real.cos (π * α))
    set c := -Real.cos (π * α)
    have hlim : Tendsto (fun x : ℝ => A * (Real.Gamma (3 * α) / x ^ 2 + 2 * c * Real.Gamma (2 * α) / x))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.Gamma (3 * α) / x ^ 2) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
      have h2 : Tendsto (fun x : ℝ => 2 * c * Real.Gamma (2 * α) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have := (h1.add h2).const_mul A
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have hb := norm_R1_le hα hα1.le hx
    calc x * ‖RM α x 1‖ ≤ x * (A * (Real.Gamma (3 * α) / x ^ 3 +
          2 * c * Real.Gamma (2 * α) / x ^ 2)) := by gcongr
      _ = _ := by field_simp
  have hsum := ((tendsto_x_mul_exp_w hα hα1).add
    (tendsto_const_nhds (x := -Complex.I / (Real.Gamma (1 - α) : ℂ)))).add hR
  rw [zero_add, add_zero] at hsum
  refine hsum.congr' (eventually_of_mem (Ioi_mem_atTop 0) fun x hx => (hdec x hx).symm)

end PaperVerify.MLZeros
