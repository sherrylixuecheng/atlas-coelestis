import Coelestis.CriticalPhenomena.RushbrookeInequality

/-!
# Tests for CP-09 · Rushbrooke inequality

1. **The hypotheses can hold together** (CP-09.1): `T = 1`, `g_TT = −1`, `g_TH = −1/2`,
   `g_HH = −1` is a negative-definite Hessian with `χ_T = 1 > 0`; the bound reads `1/4 ≤ 1`.
2. **Known answer** (CP-09.1): the bound is attained for a degenerate Hessian, `g_TT = −1`,
   `g_TH = −1`, `g_HH = −1` at `T = 2`, where `T (∂M/∂T)²/χ_T = C_H = 2`.
3. **The hypotheses can hold together** (CP-09.3, hence CP-09.2): a mean-field (Landau) critical
   point with `T_c = 1`, `C_H = 1/2`, `(∂M/∂T)_H = ½ t^{−1/2}` (from `M = t^{1/2}`) and
   `χ_T = t^{−1}`, i.e. exponents `α = 0`, `β = 1/2`, `γ = 1`, is thermodynamically stable for
   `0 < t < 1` and satisfies all power-law hypotheses.
4. **Known answer**: the classical exponent sets satisfy the inequality, with equality for mean
   field `(0, 1/2, 1)` and the exact 2D Ising values `(0, 1/8, 7/4)`.
-/

namespace Coelestis.CriticalPhenomena.Test

open Coelestis.CriticalPhenomena Filter Asymptotics Topology

/-- A `2 × 2` quadratic form with `a > 0` and `b² ≤ a c` is nonnegative, so its negative is a
stable (negative semidefinite) Gibbs Hessian. -/
theorem stable_of_det {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * c) (u v : ℝ) :
    (-a) * u ^ 2 + 2 * (-b) * u * v + (-c) * v ^ 2 ≤ 0 := by
  have key : a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) =
      (a * u + b * v) ^ 2 + (a * c - b ^ 2) * v ^ 2 := by ring
  have hnn : 0 ≤ a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) := by
    rw [key]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have := (mul_nonneg_iff_of_pos_left ha).1 hnn
  linarith

/-- Test 1: the hypotheses of `stability_specificHeat_ge` are satisfiable. -/
example : ∃ T gTT gTH gHH : ℝ, 0 < T ∧
    (∀ u v : ℝ, gTT * u ^ 2 + 2 * gTH * u * v + gHH * v ^ 2 ≤ 0) ∧ 0 < -gHH :=
  ⟨1, -1, -(1 / 2), -1, one_pos, stable_of_det one_pos (by norm_num), by norm_num⟩

/-- Test 2: equality `T (∂M/∂T)²/χ_T = C_H` for a degenerate stable Hessian. -/
example : (2 : ℝ) * (-(-1)) ^ 2 / (-(-1)) = -2 * (-1) := by norm_num

/-- Mean-field Gibbs Hessian, `T_c = 1`, `T = 1 − t`: `g_TT = −C_H/T` with `C_H = 1/2`. -/
noncomputable def mfTT (t : ℝ) : ℝ := -((1 / 2) / (1 - t))

/-- Mean-field `g_TH = −(∂M/∂T)_H` with `(∂M/∂T)_H = ½ t^{β−1}`, `β = 1/2`. -/
noncomputable def mfTH (t : ℝ) : ℝ := -(1 / 2 * t ^ ((1 / 2 : ℝ) - 1))

/-- Mean-field `g_HH = −χ_T` with `χ_T = t^{−γ}`, `γ = 1`. -/
noncomputable def mfHH (t : ℝ) : ℝ := -(t ^ (-(1 : ℝ)))

/-- Test 3: the hypotheses of `rushbrooke_inequality` hold together, at the mean-field exponents
`α = 0`, `β = 1/2`, `γ = 1` with `T_c = 1`. -/
example :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u v : ℝ,
      mfTT t * u ^ 2 + 2 * mfTH t * u * v + mfHH t * v ^ 2 ≤ 0) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -mfHH t) ∧
    ((fun t => -((1 : ℝ) * (1 - t)) * mfTT t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-(0 : ℝ))) ∧
    ((fun t => -mfTH t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ ((1 / 2 : ℝ) - 1)) ∧
    ((fun t => -mfHH t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-(1 : ℝ))) := by
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hsmall] with t ht u v
    obtain ⟨ht0, ht1⟩ := ht
    set p := t ^ ((1 / 2 : ℝ) - 1) with hp
    have hp2 : p ^ 2 = t ^ (-(1 : ℝ)) := by
      rw [hp, ← Real.rpow_mul_natCast ht0.le]; norm_num
    have ha : 0 < (1 / 2) / (1 - t) := div_pos (by norm_num) (by linarith)
    have hdet : (1 / 2 * p) ^ 2 ≤ (1 / 2) / (1 - t) * t ^ (-(1 : ℝ)) := by
      rw [← hp2, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg p]
    exact stable_of_det ha hdet u v
  · filter_upwards [hsmall] with t ht
    simpa [mfHH] using Real.rpow_pos_of_pos ht.1 (-(1 : ℝ))
  · have heq : (fun t => -((1 : ℝ) * (1 - t)) * mfTT t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t => (1 / 2 : ℝ) * t ^ (-(0 : ℝ)) := by
      filter_upwards [hsmall] with t ht
      have : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      simp only [mfTT, neg_zero, Real.rpow_zero]
      field_simp
    exact heq.isTheta.trans ((isTheta_const_mul_left (by norm_num)).2 (isTheta_refl _ _))
  · simp only [mfTH, neg_neg]
    exact (isTheta_const_mul_left (by norm_num)).2 (isTheta_refl _ _)
  · simp only [mfHH, neg_neg]
    exact isTheta_refl _ _

/-- Test 4: mean-field and exact 2D Ising exponents give equality `α + 2β + γ = 2`; the 3D Ising
values `α ≈ 0.110`, `β ≈ 0.3265`, `γ ≈ 1.237` give `≈ 2.000` within rounding. -/
example : (0 : ℝ) + 2 * (1 / 2) + 1 = 2 ∧ (0 : ℝ) + 2 * (1 / 8) + 7 / 4 = 2 := by
  constructor <;> norm_num

end Coelestis.CriticalPhenomena.Test
