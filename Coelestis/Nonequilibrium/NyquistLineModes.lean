import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Mode counting and band-by-band balance on a transmission line (NE-06)

Theory: Nyquist's argument replaces the resistor by a long matched line. The line carries modes
with equally spaced frequencies; the power per unit bandwidth travelling one way is the mean
energy per mode; equilibrium in every band fixes the source spectrum.
Setting: a mode-energy function `ε(f)`, spacing `h`, resistive source and load.
Proved: the mode sum over a band `[0, n h]` differs from the integral of `ε` by at most
`K h (n h)` when `ε` is `K`-Lipschitz; the power delivered to a load is maximal exactly at a
matched load; power balance on all bands forces `S(f) = 4 R ε(f)`.
Proof sketch: compare the integrand with its left endpoint on each cell; differentiate the band
identity.
Not covered: the wave equation of the line, its quantization, losses, reactive loads.
Catalogue id: NE-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open MeasureTheory intervalIntegral Finset

/-- Power per unit bandwidth delivered to a load `RL` by a noise source of spectral density `S`
and internal resistance `R`. -/
noncomputable def deliveredPower (S R RL : ℝ) : ℝ := S * RL / (R + RL) ^ 2

/-- The left-endpoint mode sum approximates the band integral with an explicit error. -/
theorem mode_sum_near_integral {ε : ℝ → ℝ} {K h : ℝ} (hh : 0 ≤ h)
    (hContinuous : Continuous ε) (hLipschitz : ∀ x y, |ε x - ε y| ≤ K * |x - y|)
    (hK : 0 ≤ K) (n : ℕ) :
    |h * ∑ k ∈ range n, ε (k * h) - ∫ f in (0 : ℝ)..(n * h), ε f| ≤ K * h * (n * h) := by
  have hCell (k : ℕ) :
      |h * ε (k * h) - ∫ f in ((k : ℕ) : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, ε f| ≤ K * h * h := by
    have hWidth : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by
      push_cast
      ring
    have hConstant : h * ε (k * h) = ∫ _f in ((k : ℕ) : ℝ) * h..((k + 1 : ℕ) : ℝ) * h,
        ε (k * h) := by
      rw [intervalIntegral.integral_const, hWidth, smul_eq_mul]
    have hOrder : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by linarith
    rw [hConstant, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hContinuous.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * h) fun f hf => ?_).trans
      (by rw [hWidth, abs_of_nonneg hh])
    rw [Set.uIoc_of_le hOrder] at hf
    rw [Real.norm_eq_abs]
    refine (hLipschitz _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [abs_le]
    constructor <;> linarith [hf.1, hf.2]
  have hSum : ∫ f in (0 : ℝ)..(n * h), ε f =
      ∑ k ∈ range n, ∫ f in ((k : ℕ) : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, ε f := by
    have hAdjacent := intervalIntegral.sum_integral_adjacent_intervals (n := n)
      (a := fun k : ℕ => (k : ℝ) * h) (f := ε) (μ := volume)
      fun _ _ => hContinuous.intervalIntegrable _ _
    rw [hAdjacent]
    simp
  rw [hSum, mul_sum, ← sum_sub_distrib]
  calc
    |∑ k ∈ range n, (h * ε (k * h) -
        ∫ f in ((k : ℕ) : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, ε f)| ≤
        ∑ k ∈ range n, |h * ε (k * h) -
          ∫ f in ((k : ℕ) : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, ε f| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range n, K * h * h := sum_le_sum fun k _ => hCell k
    _ = K * h * (n * h) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring

/-- A mismatched load receives strictly less than the matched power `S / (4 R)`. -/
theorem deliveredPower_deficit {S R RL : ℝ} (hR : 0 < R) (hRL : 0 < RL) :
    S / (4 * R) - deliveredPower S R RL = S * (R - RL) ^ 2 / (4 * R * (R + RL) ^ 2) := by
  have hSum : R + RL ≠ 0 := (add_pos hR hRL).ne'
  unfold deliveredPower
  field_simp
  ring

/-- For a nonzero source the matched value is attained only at the matched load. -/
theorem deliveredPower_eq_matched_iff {S R RL : ℝ} (hS : S ≠ 0) (hR : 0 < R) (hRL : 0 < RL) :
    deliveredPower S R RL = S / (4 * R) ↔ RL = R := by
  have hDeficit := deliveredPower_deficit (S := S) hR hRL
  constructor
  · intro h
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at hDeficit
    have hDen : 4 * R * (R + RL) ^ 2 ≠ 0 := by positivity
    have hSquare := (mul_eq_zero.mp (hDeficit.resolve_right hDen)).resolve_left hS
    linarith [pow_eq_zero_iff (two_ne_zero) |>.mp hSquare]
  · intro h
    rw [h, sub_self] at hDeficit
    rw [h]
    have hZero : S * (0 : ℝ) ^ 2 / (4 * R * (R + R) ^ 2) = 0 := by simp
    linarith

/-- Balance of matched power and one-way line power on every band `[0, f]` fixes the source
spectrum at every positive frequency. -/
theorem source_spectrum_of_band_balance {S ε : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hS : Continuous S)
    (hε : Continuous ε)
    (hBalance : ∀ f : ℝ, 0 < f → (∫ u in (0 : ℝ)..f, S u / (4 * R)) = ∫ u in (0 : ℝ)..f, ε u)
    {f : ℝ} (hf : 0 < f) : S f = 4 * R * ε f := by
  have hSource : Continuous fun u => S u / (4 * R) := hS.div_const _
  have hLeft : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, S u / (4 * R)) (S f / (4 * R)) f :=
    integral_hasDerivAt_right (hSource.intervalIntegrable _ _)
      (hSource.stronglyMeasurableAtFilter _ _) hSource.continuousAt
  have hRight : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, ε u) (ε f) f :=
    integral_hasDerivAt_right (hε.intervalIntegrable _ _)
      (hε.stronglyMeasurableAtFilter _ _) hε.continuousAt
  have hSame : (fun x => ∫ u in (0 : ℝ)..x, S u / (4 * R)) =ᶠ[nhds f]
      fun x => ∫ u in (0 : ℝ)..x, ε u := by
    filter_upwards [eventually_gt_nhds hf] with x hx
    exact hBalance x hx
  have hEqual := hLeft.unique (hRight.congr_of_eventuallyEq hSame)
  have hDen : 4 * R ≠ 0 := (mul_pos four_pos hR).ne'
  rw [div_eq_iff hDen] at hEqual
  linarith

/-- Balance on a single band does not fix the spectrum. -/
theorem single_band_balance_counterexample :
    ∃ S ε : ℝ → ℝ, Continuous S ∧ Continuous ε ∧
      (∫ u in (0 : ℝ)..1, S u / (4 * 1)) = ∫ u in (0 : ℝ)..1, ε u ∧
      S 1 ≠ 4 * 1 * ε 1 := by
  refine ⟨fun u => 8 * u, fun _ => 1, by fun_prop, by fun_prop, ?_, by norm_num⟩
  have hFunction : (fun u : ℝ => 8 * u / (4 * 1)) = fun u => 2 * u := by
    funext u
    ring
  rw [hFunction, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  norm_num

end Coelestis.Nonequilibrium
