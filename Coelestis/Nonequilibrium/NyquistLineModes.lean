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
Catalogue id: NE-06. Proof by GPT-6.2 Sol medium.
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
  have hLocal (a : ℝ) :
      |h * ε a - ∫ x in a..a + h, ε x| ≤ K * h * h := by
    have ha : a ≤ a + h := by linarith
    have hEval :
        (∫ x in a..a + h, ε a - ε x) = h * ε a - ∫ x in a..a + h, ε x := by
      rw [integral_sub (continuous_const.intervalIntegrable _ _) (hContinuous.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      ring
    rw [← hEval]
    have hInt := norm_integral_le_of_norm_le_const (a := a) (b := a + h)
      (f := fun x => ε a - ε x) (C := K * h) (fun x hx => by
        rw [Set.uIoc_of_le ha] at hx
        rw [Real.norm_eq_abs]
        have hb : |a - x| ≤ h := by rw [abs_of_nonpos (by linarith [hx.1])]; linarith [hx.2]
        exact (hLipschitz a x).trans (mul_le_mul_of_nonneg_left hb hK))
    simpa [Real.norm_eq_abs, abs_of_nonneg hh] using hInt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    have hJoin := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hContinuous.intervalIntegrable (0 : ℝ) ((n : ℝ) * h))
      (hContinuous.intervalIntegrable ((n : ℝ) * h) ((n : ℝ) * h + h))
    rw [← hJoin]
    rw [show h * ((∑ k ∈ range n, ε ((k : ℝ) * h)) + ε ((n : ℝ) * h)) -
      ((∫ f in (0 : ℝ)..(n * h), ε f) + ∫ f in ((n : ℝ) * h)..((n : ℝ) * h + h), ε f) =
      (h * (∑ k ∈ range n, ε ((k : ℝ) * h)) - ∫ f in (0 : ℝ)..(n * h), ε f) +
      (h * ε ((n : ℝ) * h) - ∫ f in ((n : ℝ) * h)..((n : ℝ) * h + h), ε f) by ring]
    have h := (abs_add_le _ _).trans (add_le_add ih (hLocal ((n : ℝ) * h)))
    linarith

/-- A mismatched load receives strictly less than the matched power `S / (4 R)`. -/
theorem deliveredPower_deficit {S R RL : ℝ} (hR : 0 < R) (hRL : 0 < RL) :
    S / (4 * R) - deliveredPower S R RL = S * (R - RL) ^ 2 / (4 * R * (R + RL) ^ 2) := by
  unfold deliveredPower
  field_simp [hR.ne', (add_pos hR hRL).ne'] <;> ring

/-- For a nonzero source the matched value is attained only at the matched load. -/
theorem deliveredPower_eq_matched_iff {S R RL : ℝ} (hS : S ≠ 0) (hR : 0 < R) (hRL : 0 < RL) :
    deliveredPower S R RL = S / (4 * R) ↔ RL = R := by
  constructor
  · intro h
    have hd := deliveredPower_deficit (S := S) hR hRL
    rw [h, sub_self] at hd
    have hNum := (div_eq_zero_iff.mp hd.symm).resolve_right
      (mul_ne_zero (mul_ne_zero (by norm_num) hR.ne') (pow_ne_zero 2 (add_pos hR hRL).ne'))
    have hSq := (mul_eq_zero.mp hNum).resolve_left hS
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)).symm
  · rintro rfl
    have hd := deliveredPower_deficit (S := S) hR hR
    norm_num at hd
    linarith

/-- Balance of matched power and one-way line power on every band `[0, f]` fixes the source
spectrum at every positive frequency. -/
theorem source_spectrum_of_band_balance {S ε : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hS : Continuous S)
    (hε : Continuous ε)
    (hBalance : ∀ f : ℝ, 0 < f → (∫ u in (0 : ℝ)..f, S u / (4 * R)) = ∫ u in (0 : ℝ)..f, ε u)
    {f : ℝ} (hf : 0 < f) : S f = 4 * R * ε f := by
  let F (f : ℝ) := ∫ u in (0 : ℝ)..f, S u / (4 * R)
  let G (f : ℝ) := ∫ u in (0 : ℝ)..f, ε u
  have hCont : Continuous fun u => S u / (4 * R) := hS.div_const _
  have hF : HasDerivAt F (S f / (4 * R)) f :=
    integral_hasDerivAt_right (hCont.intervalIntegrable _ _)
      hCont.aestronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt
  have hG : HasDerivAt G (ε f) f :=
    integral_hasDerivAt_right (hε.intervalIntegrable _ _)
      hε.aestronglyMeasurable.stronglyMeasurableAtFilter hε.continuousAt
  have hEq : F =ᶠ[nhds f] G := (lt_mem_nhds hf).mono fun u hu => hBalance u hu
  exact (div_eq_iff (mul_ne_zero (by norm_num) hR.ne')).mp (hF.unique
    (hG.congr_of_eventuallyEq hEq)) |>.trans (mul_comm _ _)

/-- Balance on a single band does not fix the spectrum. -/
theorem single_band_balance_counterexample :
    ∃ S ε : ℝ → ℝ, Continuous S ∧ Continuous ε ∧
      (∫ u in (0 : ℝ)..1, S u / (4 * 1)) = ∫ u in (0 : ℝ)..1, ε u ∧
      S 1 ≠ 4 * 1 * ε 1 := by
  refine ⟨fun u => 8 * u, fun _ => 1, continuous_const.mul continuous_id, continuous_const, ?_, by norm_num⟩
  have h : (fun u : ℝ => 8 * u / (4 * 1)) = fun u => 2 * u := by funext u; ring
  rw [h, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

end Coelestis.Nonequilibrium
