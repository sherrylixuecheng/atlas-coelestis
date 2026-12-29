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

Catalogue id: NP-02. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Stoodfast.Fields.Nuclear.AlphaDecay Set MeasureTheory

private lemma gamowDeficit_hasDerivAt {s : ℝ} (h0 : -1 < s) (h1 : s < 1) :
    HasDerivAt (fun u => Real.arcsin u + u * Real.sqrt (1 - u ^ 2))
      (2 * Real.sqrt (1 - s ^ 2)) s := by
  have hs : 0 < 1 - s ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 - s) (by linarith : 0 < 1 + s)]
  have hSqrt : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hs
  have hd := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).pow 2)).sqrt hs.ne'
  convert (Real.hasDerivAt_arcsin (ne_of_gt h0) h1.ne).add ((hasDerivAt_id s).mul hd) using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat, Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, pow_one, mul_one]
    field_simp [hSqrt.ne']
    nlinarith only [Real.sq_sqrt hs.le,
      congrArg (fun t : ℝ => t * Real.sqrt (1 - s ^ 2)) (Real.sq_sqrt hs.le)]

private lemma gamowDeficit_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.pi / 2 - bracket x = Real.arcsin (Real.sqrt x) +
      Real.sqrt x * Real.sqrt (1 - (Real.sqrt x) ^ 2) := by
  rw [Real.sq_sqrt hx, ← Real.sqrt_mul hx]
  unfold bracket Real.arccos
  ring


/-- Cubic remainder bounds for the deficit of the Gamow bracket on the whole unit interval. -/
theorem gamow_bracket_cubic_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * Real.sqrt x - 2 / 3 * (x * Real.sqrt x) ≤ Real.pi / 2 - bracket x ∧
      Real.pi / 2 - bracket x ≤ 2 * Real.sqrt x := by
  let s := Real.sqrt x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hx'
  let F (u : ℝ) := Real.arcsin u + u * Real.sqrt (1 - u ^ 2)
  have hF : Continuous F := by unfold F; fun_prop
  have hD (u : ℝ) (hu : u ∈ Ioo 0 1) :
      HasDerivAt F (2 * Real.sqrt (1 - u ^ 2)) u :=
    gamowDeficit_hasDerivAt (by linarith [hu.1]) hu.2
  have hSqrt (u : ℝ) (hu : u ∈ Ioo 0 1) :
      1 - u ^ 2 ≤ Real.sqrt (1 - u ^ 2) ∧ Real.sqrt (1 - u ^ 2) ≤ 1 := by
    have hu0 : 0 ≤ 1 - u ^ 2 := by
      have h1 : 0 ≤ 1 - u := by linarith [hu.2]
      have h2 : 0 ≤ 1 + u := by linarith [hu.1]
      nlinarith [mul_nonneg h1 h2]
    refine ⟨?_, Real.sqrt_le_one.mpr (by linarith [sq_nonneg u])⟩
    have h : (1 - u ^ 2) ^ 2 ≤ 1 - u ^ 2 := by
      nlinarith [mul_nonneg hu0 (sq_nonneg u)]
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hu0] using Real.sqrt_le_sqrt h
  have hLowD (u : ℝ) (hu : u ∈ Ioo 0 1) :
      HasDerivAt (fun z => F z - (2 * z - 2 / 3 * z ^ 3))
        (2 * Real.sqrt (1 - u ^ 2) - (2 - 2 * u ^ 2)) u := by
    convert (hD u hu).sub (((hasDerivAt_id u).const_mul (2 : ℝ)).sub
      (((hasDerivAt_id u).pow 3).const_mul (2 / 3 : ℝ))) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one]
      ring
  have hUpperD (u : ℝ) (hu : u ∈ Ioo 0 1) :
      HasDerivAt (fun z => 2 * z - F z) (2 - 2 * Real.sqrt (1 - u ^ 2)) u := by
    change HasDerivAt ((fun z : ℝ => 2 * z) - F) _ u
    simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul (2 : ℝ)).sub (hD u hu)
  have hLow : MonotoneOn (fun z => F z - (2 * z - 2 / 3 * z ^ 3)) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Continuous.continuousOn (by fun_prop))
    · rw [interior_Icc]
      exact fun u hu => (hLowD u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hLowD u hu).deriv]
      linarith [(hSqrt u hu).1]
  have hUpper : MonotoneOn (fun z => 2 * z - F z) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Continuous.continuousOn (by fun_prop))
    · rw [interior_Icc]
      exact fun u hu => (hUpperD u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hUpperD u hu).deriv]
      linarith [(hSqrt u hu).2]
  have hF0 : F 0 = 0 := by simp [F]
  have hlo := hLow (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) ⟨hs0, hs1⟩ hs0
  have hhi := hUpper (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) ⟨hs0, hs1⟩ hs0
  have hSq : s ^ 2 = x := Real.sq_sqrt hx
  rw [gamowDeficit_eq hx]
  change 2 * s - 2 / 3 * (x * s) ≤ F s ∧ F s ≤ 2 * s
  have hCube : s ^ 3 = x * s := by rw [pow_succ, hSq]
  norm_num [hF0, hCube] at hlo hhi
  constructor <;> linarith

/-- The Coulomb-barrier action integral from the nuclear radius to the turning point. -/
theorem gamow_barrier_integral {R b : ℝ} (hR : 0 < R) (hRb : R ≤ b) :
    (∫ r in R..b, Real.sqrt (b / r - 1)) = b * bracket (R / b) := by
  have hb : 0 < b := hR.trans_le hRb
  let F (r : ℝ) := b * (Real.arcsin (Real.sqrt (r / b)) +
      Real.sqrt (r / b) * Real.sqrt (1 - (Real.sqrt (r / b)) ^ 2))
  have hCont : Continuous F := by unfold F; fun_prop
  have hDeriv (r : ℝ) (hr : r ∈ Ioo R b) :
      HasDerivAt F (Real.sqrt (b / r - 1)) r := by
    have hr0 := hR.trans hr.1
    have hRatio : 0 < r / b := div_pos hr0 hb
    have hRatio1 : r / b < 1 := (div_lt_one hb).mpr hr.2
    let s := Real.sqrt (r / b)
    have hs0 : 0 < s := Real.sqrt_pos.mpr hRatio
    have hs1 : s < 1 := by
      apply (sq_lt_sq₀ hs0.le zero_le_one).mp
      simpa [s, Real.sq_sqrt hRatio.le] using hRatio1
    have hSqrt := ((hasDerivAt_id r).div_const b).sqrt hRatio.ne'
    have hd := ((gamowDeficit_hasDerivAt (s := s) (by linarith) hs1).comp r hSqrt).const_mul b
    convert hd using 1
    · rfl
    · change Real.sqrt (b / r - 1) =
        b * (2 * Real.sqrt (1 - s ^ 2) * ((1 / b) / (2 * s)))
      rw [show s ^ 2 = r / b from Real.sq_sqrt hRatio.le]
      have hRat : b / r - 1 = (1 - r / b) / (r / b) := by
        field_simp [hb.ne', hr0.ne'] <;> ring
      rw [hRat, Real.sqrt_div (sub_nonneg.mpr hRatio1.le)]
      change Real.sqrt (1 - r / b) / s = _
      field_simp [hb.ne', hs0.ne'] <;> ring
  have hIntegrable : IntervalIntegrable (fun r => Real.sqrt (b / r - 1)) volume R b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hRb
    exact Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_const.div continuous_id.continuousOn
        (fun r (hr : r ∈ Icc R b) => (hR.trans_le hr.1).ne')).sub continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRb hCont.continuousOn hDeriv hIntegrable]
  have hF1 : F b = b * (Real.pi / 2) := by simp [F, hb.ne']
  have hF0 : F R = b * (Real.pi / 2 - bracket (R / b)) := by
    dsimp [F]
    rw [gamowDeficit_eq (div_nonneg hR.le hb.le)]
  rw [hF1, hF0]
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
  have hBase : 0 < Real.log 2 / nu := div_pos (Real.log_pos (by norm_num)) hnu
  have hHalf : halfLife nu mu Q hbar Zd e eps0 R =
      (Real.log 2 / nu) * Real.exp (G * bracket x) := by
    rw [hPrefactor, hRatio]
    rfl
  rw [hHalf, Real.log_mul hBase.ne' (Real.exp_pos _).ne', Real.log_exp]
  obtain ⟨hLower, hUpper⟩ := gamow_bracket_cubic_bounds hx hx'
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hUpper hG]
  · nlinarith only [mul_le_mul_of_nonneg_left hLower hG]

/-- The leading term is proportional to `Z_d / √Q`, with a coefficient free of `Q` and `R`. -/
theorem gamow_leading_exponent {mu Q hbar eps0 : ℝ} (Zd e : ℝ) (hmu : 0 < mu) (hQ : 0 < Q)
    (hhbar : 0 < hbar) (heps : 0 < eps0) :
    gamowPrefactor mu Q hbar Zd e eps0 * (Real.pi / 2) =
      Real.sqrt (2 * mu) * e ^ 2 / (2 * eps0 * hbar) * (Zd / Real.sqrt Q) := by
  have hS : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hSq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  unfold gamowPrefactor
  rw [Real.sqrt_mul (show 0 ≤ 2 * mu by positivity)]
  field_simp [hS.ne', hhbar.ne', heps.ne', hQ.ne', Real.pi_ne_zero]
  nlinarith [congrArg (fun α : ℝ => α * Zd * e ^ 2) hSq]

/-- The next term does not depend on the decay energy `Q`. -/
theorem gamow_radius_exponent {mu Q hbar Zd e eps0 R : ℝ} (hmu : 0 < mu) (hQ : 0 < Q)
    (hhbar : 0 < hbar) (hZd : 0 < Zd) (he : e ≠ 0) (heps : 0 < eps0) (hR : 0 ≤ R) :
    gamowPrefactor mu Q hbar Zd e eps0 *
        Real.sqrt (2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2)) =
      2 / hbar * Real.sqrt (mu * Zd * e ^ 2 * R / (Real.pi * eps0)) := by
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hDen : 0 < 2 * Real.pi * eps0 * Q := by positivity
  have hRatio : 0 ≤ 2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2) := by positivity
  have hPref : 0 ≤ Real.sqrt (2 * mu * Q) * (Zd * e ^ 2 / (2 * Real.pi * eps0 * Q)) := by positivity
  have hSq :
      (Real.sqrt (2 * mu * Q) * (Zd * e ^ 2 / (2 * Real.pi * eps0 * Q)) *
        Real.sqrt (2 * Real.pi * eps0 * Q * R / (Zd * e ^ 2))) ^ 2 =
        (Real.sqrt (mu * Zd * e ^ 2 * R / (Real.pi * eps0))) ^ 2 := by
    simp only [mul_pow]
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * mu * Q), Real.sq_sqrt hRatio,
      Real.sq_sqrt (by positivity : 0 ≤ mu * Zd * e ^ 2 * R / (Real.pi * eps0))]
    field_simp [hQ.ne', heps.ne', hZd.ne', he, Real.pi_ne_zero] <;> ring
  have hCore := (sq_eq_sq₀ (mul_nonneg hPref (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hSq
  unfold gamowPrefactor
  rw [← hCore]
  ring

end Coelestis.NuclearPhysics
