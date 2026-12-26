import Stoodfast.Fields.Nuclear.AlphaDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# NP-02 · Barrier integral and a Geiger–Nuttall estimate with an explicit remainder

The upstream file defines the Gamow half-life through the bracket
`B(x) = arccos √x − √(x(1 − x))`. This module proves three missing steps.

* `gamow_barrier_integral`: `∫_R^b √(b/r − 1) dr = b B(R/b)` for `0 < R ≤ b`.
* `gamow_bracket_cubic_bounds`: `2√x − (2/3) x√x ≤ π/2 − B(x) ≤ 2√x` on `[0, 1]`.
* `log_halfLife_bounds`, `gamow_leading_exponent`, `gamow_radius_exponent`: at fixed daughter
  charge and radius the logarithm of the defined half-life is linear in `Q^(-1/2)` up to a
  nonnegative remainder with an explicit bound.

Setting and assumptions: positive parameters and `x = 2π ε₀ Q R / (Z_d e²) ≤ 1`, i.e. the nuclear
radius does not exceed the classical turning point. The WKB transmission formula, the constant
attempt frequency and the pure Coulomb barrier are inputs of the upstream definition.
Not covered: preformation factors, angular-momentum barriers, real nuclides.

Proof sketch: `−b B(r/b)` is an antiderivative of the integrand on the open interval. With
`φ = arcsin √x` the deficit is `φ + sin φ cos φ`; two functions of `φ` with derivatives
`2 cos φ (1 − cos φ)` and `2 cos² φ (1 − cos φ)` give the bounds.

Catalogue id: NP-02. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Stoodfast.Fields.Nuclear.AlphaDecay Set MeasureTheory

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) (h₀ : f 0 = 0)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo 0 y, 0 ≤ f' t) : 0 ≤ f y := by
  have hMono : MonotoneOn f (Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hf t).deriv]
    exact hf' t ht
  have h := hMono (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
  rwa [h₀] at h

/-- Cubic remainder bounds for the deficit of the Gamow bracket on the whole unit interval. -/
theorem gamow_bracket_cubic_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * Real.sqrt x - 2 / 3 * (x * Real.sqrt x) ≤ Real.pi / 2 - bracket x ∧
      Real.pi / 2 - bracket x ≤ 2 * Real.sqrt x := by
  have hy0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hy1 : Real.sqrt x ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hySq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  set φ := Real.arcsin (Real.sqrt x) with hφ
  have hφ0 : 0 ≤ φ := Real.arcsin_nonneg.mpr hy0
  have hφ1 : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hSin : Real.sin φ = Real.sqrt x := Real.sin_arcsin (by linarith) hy1
  have hCos : Real.cos φ = Real.sqrt (1 - x) := by rw [hφ, Real.cos_arcsin, hySq]
  have hDeficit : Real.pi / 2 - bracket x = φ + Real.sin φ * Real.cos φ := by
    unfold bracket
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.sqrt_mul hx, hSin, hCos]
    ring
  have hCosRange : ∀ t ∈ Ioo 0 φ, 0 ≤ Real.cos t := fun t ht =>
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
      (by linarith [ht.2])
  have hUpper : 0 ≤ 2 * Real.sin φ - (φ + Real.sin φ * Real.cos φ) := by
    refine nonneg_of_deriv_nonneg
      (f := fun t => 2 * Real.sin t - (t + Real.sin t * Real.cos t))
      (f' := fun t => 2 * Real.cos t * (1 - Real.cos t)) hφ0 (by simp) (fun t => ?_)
      (fun t ht => ?_)
    · have h := ((Real.hasDerivAt_sin t).const_mul 2).fun_sub
        ((hasDerivAt_id' t).fun_add ((Real.hasDerivAt_sin t).fun_mul (Real.hasDerivAt_cos t)))
      refine h.congr_deriv ?_
      linear_combination Real.sin_sq_add_cos_sq t
    · exact mul_nonneg (mul_nonneg (by norm_num) (hCosRange t ht))
        (sub_nonneg.mpr (Real.cos_le_one t))
  have hLower : 0 ≤ (φ + Real.sin φ * Real.cos φ) -
      (2 * Real.sin φ - 2 / 3 * Real.sin φ ^ 3) := by
    refine nonneg_of_deriv_nonneg
      (f := fun t => (t + Real.sin t * Real.cos t) - (2 * Real.sin t - 2 / 3 * Real.sin t ^ 3))
      (f' := fun t => 2 * Real.cos t ^ 2 * (1 - Real.cos t)) hφ0 (by simp) (fun t => ?_)
      (fun t _ => ?_)
    · have h := ((hasDerivAt_id' t).fun_add
        ((Real.hasDerivAt_sin t).fun_mul (Real.hasDerivAt_cos t))).fun_sub
        (((Real.hasDerivAt_sin t).const_mul 2).fun_sub
          (((Real.hasDerivAt_sin t).fun_pow 3).const_mul (2 / 3)))
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]
      linear_combination (2 * Real.cos t - 1) * Real.sin_sq_add_cos_sq t
    · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (sub_nonneg.mpr (Real.cos_le_one t))
  have hCube : Real.sin φ ^ 3 = x * Real.sqrt x := by
    rw [hSin, pow_succ, hySq]
  rw [hDeficit]
  rw [hCube] at hLower
  rw [hSin] at hUpper hLower ⊢
  exact ⟨by linarith, by linarith⟩

/-- The Coulomb-barrier action integral from the nuclear radius to the turning point. -/
theorem gamow_barrier_integral {R b : ℝ} (hR : 0 < R) (hRb : R ≤ b) :
    (∫ r in R..b, Real.sqrt (b / r - 1)) = b * bracket (R / b) := by
  have hb : 0 < b := hR.trans_le hRb
  have hCont : ContinuousOn (fun r : ℝ => Real.sqrt (b / r - 1)) (Icc R b) := by
    refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
    exact continuousOn_const.div continuousOn_id (fun r hr => (hR.trans_le hr.1).ne')
  have hAnti : ContinuousOn (fun r : ℝ => -(b * bracket (r / b))) (Icc R b) :=
    ((continuous_const.mul (bracket_continuous.comp (continuous_id.div_const b))).neg).continuousOn
  have hDer : ∀ r ∈ Ioo R b,
      HasDerivAt (fun r : ℝ => -(b * bracket (r / b))) (Real.sqrt (b / r - 1)) r := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr.1
    set x := r / b with hx
    have hx0 : 0 < x := div_pos hr0 hb
    have hx1 : x < 1 := (div_lt_one hb).mpr hr.2
    set p := Real.sqrt x with hp
    set q := Real.sqrt (1 - x) with hq
    have hp0 : 0 < p := Real.sqrt_pos.mpr hx0
    have hq0 : 0 < q := Real.sqrt_pos.mpr (by linarith)
    have hp2 : p ^ 2 = x := Real.sq_sqrt hx0.le
    have hq2 : q ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    have hp1 : p < 1 := by nlinarith
    have hInner : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
      have h := (hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)
      exact h.congr_deriv (by ring)
    have hProd : Real.sqrt (x * (1 - x)) = p * q := Real.sqrt_mul hx0.le (1 - x)
    have hRoot := hInner.sqrt (mul_pos hx0 (by linarith)).ne'
    have hArc := (Real.hasDerivAt_arccos (x := p) (show (-1 : ℝ) < p by linarith).ne' hp1.ne).comp x
      (Real.hasDerivAt_sqrt hx0.ne')
    have hBracket : HasDerivAt bracket (-(q / p)) x := by
      have h := hArc.sub hRoot
      refine HasDerivAt.congr_deriv (f := bracket) h ?_
      rw [hProd, hp2, ← hq, ← hp]
      field_simp
      nlinarith [hp2, hq2]
    have hScale : HasDerivAt (fun s : ℝ => s / b) (1 / b) r := (hasDerivAt_id' r).div_const b
    have hTotal := ((hBracket.comp r hScale).const_mul b).fun_neg
    refine HasDerivAt.congr_deriv (f := fun r : ℝ => -(b * bracket (r / b))) hTotal ?_
    have hValue : Real.sqrt (b / r - 1) = q / p := by
      have hArg : b / r - 1 = (1 - x) / x := by
        rw [hx]
        field_simp
      rw [hArg, Real.sqrt_div (show (0 : ℝ) ≤ 1 - x by linarith), ← hq, ← hp]
    rw [hValue]
    have hbNe := hb.ne'
    field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRb hAnti hDer
    (hCont.intervalIntegrable_of_Icc hRb)]
  have hOne : bracket 1 = 0 := by simp [bracket]
  rw [div_self hb.ne', hOne]
  ring

/-- Dimensionless prefactor `(2 √(2 μ Q) / ħ) b` of the Gamow exponent, in the upstream form. -/
noncomputable def gamowPrefactor (mu Q hbar Zd e eps0 : ℝ) : ℝ :=
  2 * Real.sqrt (2 * mu * Q) / hbar * Zd * e ^ 2 / (2 * Real.pi * eps0 * Q)

/-- Logarithm of the defined half-life: linear form plus a remainder in `[0, (2/3) G x √x]`. -/
theorem log_halfLife_bounds {nu mu Q hbar Zd e eps0 R G x : ℝ} (hnu : 0 < nu)
    (hPrefactor : G = gamowPrefactor mu Q hbar Zd e eps0)
    (hRatio : x = 2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2))
    (hG : 0 ≤ G) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.log (Real.log 2 / nu) + G * (Real.pi / 2) - 2 * (G * Real.sqrt x) ≤
        Real.log (halfLife nu mu Q hbar Zd e eps0 R) ∧
      Real.log (halfLife nu mu Q hbar Zd e eps0 R) ≤
        Real.log (Real.log 2 / nu) + G * (Real.pi / 2) - 2 * (G * Real.sqrt x) +
          G * (2 / 3 * (x * Real.sqrt x)) := by
  have hPre : Real.log 2 / nu ≠ 0 := (div_pos (Real.log_pos one_lt_two) hnu).ne'
  have hLog : Real.log (halfLife nu mu Q hbar Zd e eps0 R) =
      Real.log (Real.log 2 / nu) + G * bracket x := by
    rw [hPrefactor, hRatio]
    change Real.log (Real.log 2 / nu * Real.exp (gamowPrefactor mu Q hbar Zd e eps0 *
      bracket (2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2)))) = _
    rw [Real.log_mul hPre (Real.exp_pos _).ne', Real.log_exp]
  obtain ⟨hLow, hHigh⟩ := gamow_bracket_cubic_bounds hx hx'
  have hLow' := mul_le_mul_of_nonneg_left hLow hG
  have hHigh' := mul_le_mul_of_nonneg_left hHigh hG
  rw [hLog]
  constructor
  · nlinarith [hHigh']
  · nlinarith [hLow']

/-- The leading term is proportional to `Z_d / √Q`, with a coefficient free of `Q` and `R`. -/
theorem gamow_leading_exponent {mu Q hbar eps0 : ℝ} (Zd e : ℝ) (hmu : 0 < mu) (hQ : 0 < Q)
    (hhbar : 0 < hbar) (heps : 0 < eps0) :
    gamowPrefactor mu Q hbar Zd e eps0 * (Real.pi / 2) =
      Real.sqrt (2 * mu) * e ^ 2 / (2 * eps0 * hbar) * (Zd / Real.sqrt Q) := by
  have hRoot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hSq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ.le
  have hSplit : Real.sqrt (2 * mu * Q) = Real.sqrt (2 * mu) * Real.sqrt Q :=
    Real.sqrt_mul (by positivity) Q
  unfold gamowPrefactor
  rw [hSplit]
  have hπ := Real.pi_ne_zero
  rw [show 2 * Real.pi * eps0 * Q = 2 * Real.pi * eps0 * (Real.sqrt Q * Real.sqrt Q) by rw [hSq]]
  field_simp <;> ring

/-- The next term does not depend on the decay energy `Q`. -/
theorem gamow_radius_exponent {mu Q hbar Zd e eps0 R : ℝ} (hmu : 0 < mu) (hQ : 0 < Q)
    (hhbar : 0 < hbar) (hZd : 0 < Zd) (he : e ≠ 0) (heps : 0 < eps0) (hR : 0 ≤ R) :
    gamowPrefactor mu Q hbar Zd e eps0 *
        Real.sqrt (2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2)) =
      2 / hbar * Real.sqrt (mu * Zd * e ^ 2 * R / (Real.pi * eps0)) := by
  have hπ := Real.pi_pos
  have heSq : 0 < e ^ 2 := by positivity
  set k := 2 * Real.pi * eps0 * Q / (Zd * e ^ 2) with hk
  have hkPos : 0 < k := by positivity
  have hMerge : Real.sqrt (2 * mu * Q) * Real.sqrt (2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2)) =
      k * Real.sqrt (mu * Zd * e ^ 2 * R / (Real.pi * eps0)) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * mu * Q by positivity)]
    rw [show 2 * mu * Q * (2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2)) =
      k ^ 2 * (mu * Zd * e ^ 2 * R / (Real.pi * eps0)) by
        rw [hk]
        field_simp <;> ring]
    rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hkPos.le]
  have hPrefactor : gamowPrefactor mu Q hbar Zd e eps0 =
      2 / hbar * Real.sqrt (2 * mu * Q) / k := by
    unfold gamowPrefactor
    rw [hk]
    field_simp <;> ring
  rw [hPrefactor]
  calc
    _ = 2 / hbar * (Real.sqrt (2 * mu * Q) *
        Real.sqrt (2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2))) / k := by ring
    _ = 2 / hbar * (k * Real.sqrt (mu * Zd * e ^ 2 * R / (Real.pi * eps0))) / k := by rw [hMerge]
    _ = _ := by
      field_simp <;> ring

end Coelestis.NuclearPhysics
