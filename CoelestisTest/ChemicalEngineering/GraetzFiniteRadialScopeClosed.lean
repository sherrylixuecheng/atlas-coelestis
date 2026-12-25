import Coelestis.ChemicalEngineering.GraetzFiniteRadialScopeClosed
import Coelestis.ChemicalEngineering.GraetzModeExistence

set_option autoImplicit false

open Coelestis.ChemicalEngineering

/- Not witnessed here: all hypotheses jointly, with `4 < lam ≤ 8`.  That needs the first
   Graetz eigenfunction (a confluent hypergeometric profile, λ₁ ≈ 7.313) together with a
   proof of the variational principle, neither of which is available in this library.
   The checks below cover the separate parts. -/

/- The zero profile satisfies the regularity, radial-equation and boundary hypotheses for
   the physical value `lam = 73/10` (it fails only `hPos`). -/
example :
    let lam : ℝ := 73 / 10
    Continuous (fun _ : ℝ => (0 : ℝ)) ∧
      (∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r) ∧
      (∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-lam * graetzRadialWeight r * 0) r) := by
  refine ⟨continuous_const, fun r _ => hasDerivAt_const r 0, fun r _ => ?_⟩
  simpa using hasDerivAt_const r (0 : ℝ)

/- The universal variational hypothesis is satisfiable: it holds at `lam = 0`, because the
   energy integrand `r φ'²` is nonnegative on `[0,1]`. -/
example : ∀ φ dφ : ℝ → ℝ, Continuous φ → Continuous dφ →
    (∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (dφ r) r) → φ 1 = 0 →
    (0 : ℝ) * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (φ r) ^ 2) ≤
      ∫ r in (0 : ℝ)..1, r * (dφ r) ^ 2 := by
  intro φ dφ _ _ _ _
  rw [zero_mul]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun r hr => mul_nonneg hr.1 (sq_nonneg _))

/- Known answers for the trial `1 - r²` used in the upper bound: energy `∫ r (-2r)² = 1`
   and weighted norm `∫ r(1-r²)(1-r²)² = 1/8`, so the trial Rayleigh quotient is `8`. -/
example :
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (1 - r ^ 2) ^ 2) = 1 / 8 ∧
    (∫ r in (0 : ℝ)..1, r * (-2 * r) ^ 2) = 1 :=
  graetz_polynomial_trial_integrals.symm

/- Known answer for the weight: `graetzRadialWeight` is `r(1 - r²)`, e.g. `3/8` at `r = 1/2`. -/
example : graetzRadialWeight (1 / 2) = 3 / 8 := by
  unfold graetzRadialWeight; norm_num

/-!
## CE-26 tests: radial Graetz bounds without the variational principle

Non-vacuity: the first power-series mode of `graetz_first_mode_series`, written in `r` as
`R(r) = Y(r²)`, `R'(r) = 2 r Y'(r²)`, `J(r) = 2 Z(r²)`, satisfies every hypothesis of
`graetz_finite_radial_bounds_of_positive_mode`, so its separation constant lies in `(4, 8]`.
Known answer: the Graetz weight `r (1 − r²)` is `3/8` at `r = 1/2`.
-/

set_option autoImplicit false

open Set

namespace CoelestisTest.ChemicalEngineering.CE26

open Coelestis.ChemicalEngineering

/-- Known answer for the radial weight. -/
example : graetzRadialWeight (1 / 2) = 3 / 8 := by
  norm_num [graetzRadialWeight]

private theorem graetzSeriesSlope_continuous (q : ℝ) : Continuous (graetzSeriesSlope q) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hOn : ContinuousOn (graetzSeriesSlope q) (Icc (-(|x| + 1)) (|x| + 1)) := by
    have h := continuousOn_tsum
      (f := fun (j : ℕ) (y : ℝ) => (j : ℝ) * graetzCoeff q j * y ^ (j - 1))
      (s := Icc (-(|x| + 1)) (|x| + 1))
      (u := fun j : ℕ => (2 * (1 + |q|) * (|x| + 1)) ^ j / (j.factorial : ℝ))
      (fun j => (continuous_const.mul (continuous_pow (j - 1))).continuousOn)
      (Real.summable_pow_div_factorial _) (fun j y hy => by
        rw [Real.norm_eq_abs]
        exact graetz_powerSeries_deriv_term_bound (graetzCoeff q) (1 + |q|) (by positivity)
          (graetzCoeff_bound' q) j y (|x| + 1) (by linarith [abs_nonneg x])
          (abs_le.2 ⟨hy.1, hy.2⟩))
    exact h
  exact hOn.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le x, abs_nonneg x])
    (by linarith [le_abs_self x]))

private theorem hasDerivAt_sq (r : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
  simpa using hasDerivAt_pow 2 r

private theorem ce26_slope_continuous (q : ℝ) :
    Continuous (fun r : ℝ => graetzSeriesSlope q (r ^ 2) * (2 * r)) :=
  ((graetzSeriesSlope_continuous q).comp (continuous_pow 2)).mul
    (continuous_const.mul continuous_id)

private theorem ce26_hasDerivAt_R (q r : ℝ) : HasDerivAt (fun r : ℝ => graetzSeries q (r ^ 2))
    (graetzSeriesSlope q (r ^ 2) * (2 * r)) r := by
  have h := (graetzSeries_hasDerivAt q (r ^ 2)).comp r (hasDerivAt_sq r)
  exact h

private theorem ce26_flux_eq (q r : ℝ) :
    2 * graetzSeriesFlux q (r ^ 2) = r * (graetzSeriesSlope q (r ^ 2) * (2 * r)) := by
  rw [graetzSeriesFlux_eq]
  ring

private theorem ce26_hasDerivAt_J (q r : ℝ) :
    HasDerivAt (fun r : ℝ => 2 * graetzSeriesFlux q (r ^ 2))
      (-q * graetzRadialWeight r * graetzSeries q (r ^ 2)) r := by
  have h : HasDerivAt (fun r : ℝ => 2 * graetzSeriesFlux q (r ^ 2))
      (2 * (-(q / 4) * (1 - r ^ 2) * graetzSeries q (r ^ 2) * (2 * r))) r := by
    have h0 := (graetzSeriesFlux_hasDerivAt q (r ^ 2)).comp r (hasDerivAt_sq r)
    exact h0.const_mul (2 : ℝ)
  convert h using 1
  simp only [graetzRadialWeight]
  ring

/-- Non-vacuity: the series mode satisfies all hypotheses, so its constant is in `(4, 8]`. -/
example : ∃ q : ℝ, (graetzSeries q 1 = 0 ∧ ∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries q x) ∧
    4 < q ∧ q ≤ 8 := by
  obtain ⟨q, _, _, hOne, hPositive⟩ := graetz_first_mode_series
  have hSeries : Continuous (graetzSeries q) := continuous_iff_continuousAt.2 fun x =>
    (graetzSeries_hasDerivAt q x).continuousAt
  have hBounds := graetz_finite_radial_bounds_of_positive_mode
    (fun r => graetzSeries q (r ^ 2)) (fun r => graetzSeriesSlope q (r ^ 2) * (2 * r))
    (fun r => 2 * graetzSeriesFlux q (r ^ 2)) q
    (hSeries.comp (continuous_pow 2)) (ce26_slope_continuous q)
    (fun r _ => ce26_hasDerivAt_R q r) (fun r _ => ce26_flux_eq q r)
    (fun r _ => ce26_hasDerivAt_J q r)
    (by simp [graetzSeriesFlux_at_zero]) (by simpa using hOne)
    (fun r hr => hPositive (r ^ 2) ⟨pow_pos hr.1 2, by nlinarith [hr.1, hr.2]⟩)
  exact ⟨q, ⟨hOne, hPositive⟩, hBounds.2.1, hBounds.2.2⟩

end CoelestisTest.ChemicalEngineering.CE26
