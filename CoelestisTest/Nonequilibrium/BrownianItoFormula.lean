import Coelestis.Nonequilibrium.BrownianItoFormula
import BrownianMotion.Gaussian.BrownianMotion

/-!
# Tests for the Itô formula for Brownian motion (NE-60)

1. **The hypotheses can hold together** (time-independent form): the canonical Brownian motion
   `ProbabilityTheory.brownian` on the probability space `(ℝ≥0 → ℝ, gaussianLimit)` of the
   vendored brownian-motion library satisfies `IsBrownianReal`, and `x ↦ x²` is `C²`.
2. **Known answer** (`f(x) = x²`, so `f' = 2x`, `f'' = 2`): the left sums
   `∑ᵢ 2 B_{tᵢ} (B_{tᵢ₊₁} - B_{tᵢ})` converge in probability to `I` with `B_t² - t = I` almost
   surely, the classical `∫₀ᵗ 2 B dB = B_t² - t` (using `B_0 = 0` almost surely).
3. **The hypotheses can hold together** (time-dependent form) for `f(s, x) = s + x`, where
   `∂ₛf = ∂ₓf = 1` and `∂ₓ²f = 0`; then `B_t + t = B_0 + t + I`, i.e. `I = B_t - B_0`, the
   telescoping value of the left sums.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory StochasticCalculus
open scoped NNReal

namespace Coelestis.Nonequilibrium.Test

/-- Non-vacuity of the time-independent hypotheses. -/
example : IsBrownianReal brownian gaussianLimit ∧ ContDiff ℝ 2 (fun x : ℝ => x ^ 2) :=
  ⟨isBrownianReal_brownian, contDiff_id.pow 2⟩

/-- Known answer: `f(x) = x²` gives `B_t² - t` as the limit of the left sums of `2 B dB`. -/
private theorem ito_formula_brownian_sq (t : ℝ≥0) :
    ∃ I : (ℝ≥0 → ℝ) → ℝ,
      TendstoInMeasure gaussianLimit
        (fun n w => ∑ i ∈ Finset.range (n + 1),
          2 * brownian (uniformPartitionTime t (n + 1) i) w *
            (brownian (uniformPartitionTime t (n + 1) (i + 1)) w -
              brownian (uniformPartitionTime t (n + 1) i) w))
        Filter.atTop I ∧
      ∀ᵐ w ∂gaussianLimit, brownian t w ^ 2 - (t : ℝ) = I w := by
  have hd : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    rw [(hasDerivAt_pow 2 x).deriv]
    norm_num
  have hdd : deriv (deriv (fun x : ℝ => x ^ 2)) = fun _ => (2 : ℝ) := by
    rw [hd]
    funext x
    rw [((hasDerivAt_id' x).const_mul (2 : ℝ)).deriv]
    ring
  obtain ⟨I, hI, hformula⟩ := ito_formula_brownian isBrownianReal_brownian
    (fun x : ℝ => x ^ 2) (contDiff_id.pow 2) t
  refine ⟨I, by simpa only [hd] using hI, ?_⟩
  filter_upwards [hformula,
    isBrownianReal_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw hzero
  have hint : ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
      deriv (deriv (fun x : ℝ => x ^ 2)) (brownian s.toNNReal w) = 2 * (t : ℝ) := by
    simp only [hdd]
    rw [setIntegral_const, Real.volume_real_Icc_of_le t.coe_nonneg, smul_eq_mul]
    ring
  beta_reduce at hw
  rw [hint, hzero] at hw
  norm_num at hw
  linarith [hw]

/-- Non-vacuity of the time-dependent hypotheses, and the telescoping known answer
`I = B_t - B_0` for `f(s, x) = s + x`. -/
private theorem ito_formula_brownian_timeDependent_add (t : ℝ≥0) :
    ∃ I : (ℝ≥0 → ℝ) → ℝ,
      TendstoInMeasure gaussianLimit
        (fun n => generalItoSpaceApprox (fun s x => s + x) brownian t (n + 1)) Filter.atTop I ∧
      ∀ᵐ w ∂gaussianLimit, I w = brownian t w - brownian 0 w := by
  have hdt : (fun p : ℝ × ℝ => itoTimeDerivative (fun s x => s + x) p.1 p.2) =
      fun _ => (1 : ℝ) := by
    funext p
    simp [itoTimeDerivative, deriv_add_const, deriv_id'']
  have hdx : (fun p : ℝ × ℝ => itoSpaceDerivative (fun s x => s + x) p.1 p.2) =
      fun _ => (1 : ℝ) := by
    funext p
    simp [itoSpaceDerivative, deriv_const_add, deriv_id'']
  have hsecond : (fun p : ℝ × ℝ => itoSpaceSecondDerivative (fun s x => s + x) p.1 p.2) =
      fun _ => (0 : ℝ) := by
    funext p
    simp [itoSpaceSecondDerivative, deriv_const_add', deriv_id'', deriv_const]
  obtain ⟨I, hI, hformula⟩ := ito_formula_brownian_timeDependent isBrownianReal_brownian
    (fun s x => s + x) (by fun_prop) (fun x => by fun_prop)
    (fun s => contDiff_const.add contDiff_id)
    (by rw [hdt]; exact continuous_const) (by rw [hdx]; exact continuous_const)
    (by rw [hsecond]; exact continuous_const) t
  refine ⟨I, hI, ?_⟩
  filter_upwards [hformula] with w hw
  have htime : generalItoTimeIntegral (fun s x => s + x) brownian t w = (t : ℝ) := by
    have hpt : ∀ s x : ℝ, itoTimeDerivative (fun s x => s + x) s x = 1 := fun s x =>
      congrFun hdt (s, x)
    simp only [generalItoTimeIntegral, hpt, setIntegral_const,
      Real.volume_real_Icc_of_le t.coe_nonneg, smul_eq_mul, mul_one, sub_zero]
  have hquad : generalItoQuadraticIntegral (fun s x => s + x) brownian (fun _ _ => 1) t w = 0 := by
    have hpt : ∀ s x : ℝ, itoSpaceSecondDerivative (fun s x => s + x) s x = 0 := fun s x =>
      congrFun hsecond (s, x)
    simp only [generalItoQuadraticIntegral, hpt, zero_mul, integral_zero, mul_zero]
  beta_reduce at hw
  linarith [hw, htime, hquad]

/-- Concrete horizon `t = 1`: `∫₀¹ 2 B dB = B₁² − 1` almost surely. -/
example : ∃ I : (ℝ≥0 → ℝ) → ℝ,
      TendstoInMeasure gaussianLimit
        (fun n w => ∑ i ∈ Finset.range (n + 1),
          2 * brownian (uniformPartitionTime 1 (n + 1) i) w *
            (brownian (uniformPartitionTime 1 (n + 1) (i + 1)) w -
              brownian (uniformPartitionTime 1 (n + 1) i) w))
        Filter.atTop I ∧
      ∀ᵐ w ∂gaussianLimit, brownian 1 w ^ 2 - ((1 : ℝ≥0) : ℝ) = I w :=
  ito_formula_brownian_sq 1

end Coelestis.Nonequilibrium.Test
