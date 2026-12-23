import Coelestis.Plasma.LorentzianKineticKernel

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Filter

example (f df : ℝ → ℂ) (h : ∀ v, HasDerivAt f (df v) v)
    (hf : Integrable f) (hd : Integrable df) (ha : Tendsto f atTop (nhds 0))
    (hb : Tendsto f atBot (nhds 0)) : (∫ v, df v) = 0 := by
  simpa using lorentzian_velocity_derivative_transform f df 0 h (by simpa using hf)
    (by simpa using hd) (by simpa using ha) (by simpa using hb)

/-! Nondegenerate witness: a Gaussian equilibrium `f(v) = exp(-v²)` with the oscillating weight
`exp(-i v)` (the free-streaming factor at `k τ = 1`). The module defines no functions of its
own, so there is no definition to evaluate at concrete values; the headline memory theorem also
needs a supplied exponential transform (`hLorentzian`), whose Lorentzian evaluation is not in
Mathlib. -/

private noncomputable def gaussF (v : ℝ) : ℂ := (Real.exp (-v ^ 2) : ℝ)
private noncomputable def gaussDF (v : ℝ) : ℂ := (-2 * (v * Real.exp (-v ^ 2)) : ℝ)

private theorem gauss_hasDerivAt (v : ℝ) : HasDerivAt gaussF (gaussDF v) v := by
  have h := ((hasDerivAt_pow 2 v).neg.exp).congr_deriv
    (g' := -2 * (v * Real.exp (-v ^ 2)))
    (by rw [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]; simp only [Pi.neg_apply]; ring)
  exact h.ofReal_comp

private theorem norm_cexp_neg_I_mul (v : ℝ) : ‖Complex.exp (-Complex.I * (v : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private theorem integrable_weighted {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun v : ℝ => Complex.exp (-Complex.I * (v : ℂ)) * (g v : ℂ)) :=
  (hg.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v => (norm_cexp_neg_I_mul v).le)

private theorem gauss_tendsto_cocompact :
    Tendsto (fun v : ℝ => Real.exp (-v ^ 2)) (cocompact ℝ) (nhds 0) := by
  simpa using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_pos 0

private theorem weighted_tendsto {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
    Tendsto (fun v : ℝ => Complex.exp (-Complex.I * (v : ℂ)) * gaussF v) l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hn : ∀ v : ℝ, ‖Complex.exp (-Complex.I * (v : ℂ)) * gaussF v‖ = Real.exp (-v ^ 2) :=
    fun v => by
      rw [norm_mul, norm_cexp_neg_I_mul, one_mul, gaussF, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
  exact (tendsto_congr hn).2 (gauss_tendsto_cocompact.mono_left hl)

/-- Witness for `lorentzian_velocity_derivative_transform` at `q = -i`: the transform of
`f' = -2 v e^{-v²}` is `i` times the transform of `f = e^{-v²}`. -/
example : (∫ v : ℝ, Complex.exp (-Complex.I * (v : ℂ)) * gaussDF v) =
    Complex.I * ∫ v : ℝ, Complex.exp (-Complex.I * (v : ℂ)) * gaussF v := by
  have h := lorentzian_velocity_derivative_transform gaussF gaussDF (-Complex.I)
    gauss_hasDerivAt
    (integrable_weighted (by simpa using integrable_exp_neg_mul_sq one_pos))
    (integrable_weighted (by simpa using (integrable_mul_exp_neg_mul_sq one_pos).const_mul (-2)))
    (weighted_tendsto atTop_le_cocompact) (weighted_tendsto atBot_le_cocompact)
  rw [h, neg_neg]

end CoelestisTest.Plasma
