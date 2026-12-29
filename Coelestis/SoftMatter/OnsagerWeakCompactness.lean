import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# PS-13 · Weak compactness for Onsager interaction and entropy constraints

On a compact metric orientation space, compare a probability measure's
pair energy for a continuous kernel with that of a reference probability.
Requiring a gain floor and bounding every continuous variational entropy
test by coupling times gain defines a weakly compact set. Weak continuity
of the pair energy follows from continuity of product probability measures.
For continuous strictly positive densities the entropy tests recover the
entropy integral, with the optimal test given by the logarithm of the
density. The orientation space can be the unit sphere. Identification
for general measures and a positive gain floor for minimizing sequences
are separate steps. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- Pair energy saved relative to the reference probability measure. -/
noncomputable def onsagerWeakPairGain {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (K : C(X × X, ℝ)) (ν : ProbabilityMeasure X) : ℝ :=
  (∫ z, K z ∂(μ.prod μ).toMeasure) - ∫ z, K z ∂(ν.prod ν).toMeasure

/-- The entropy variational test dual to the integrand (r\log r-r+1). -/
noncomputable def onsagerWeakEntropyTest {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ ν : ProbabilityMeasure X) (φ : C(X, ℝ)) : ℝ :=
  (∫ x, φ x ∂ν.toMeasure) - ∫ x, (Real.exp (φ x) - 1) ∂μ.toMeasure

/-- Weak compactness of the entropy-constrained probability measures above a given gain floor. -/
theorem onsager_weak_gain_sublevel_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (K : C(X × X, ℝ))
    (δ c : ℝ) :
    IsCompact {ν | δ ≤ onsagerWeakPairGain μ K ν ∧
      ∀ φ : C(X, ℝ), onsagerWeakEntropyTest μ ν φ ≤ c * onsagerWeakPairGain μ K ν} := by
  have hGain : Continuous (onsagerWeakPairGain μ K) := by
    apply continuous_const.sub
    exact (ProbabilityMeasure.continuous_integral_continuousMap K).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have hTest (φ : C(X, ℝ)) : Continuous (fun ν => onsagerWeakEntropyTest μ ν φ) := by
    exact (ProbabilityMeasure.continuous_integral_continuousMap φ).sub continuous_const
  have hClosed : IsClosed (⋂ φ : C(X, ℝ), {ν | onsagerWeakEntropyTest μ ν φ ≤
      c * onsagerWeakPairGain μ K ν}) :=
    isClosed_iInter (fun φ => isClosed_le (hTest φ) (continuous_const.mul hGain))
  have hFloor : IsClosed {ν | δ ≤ onsagerWeakPairGain μ K ν} :=
    isClosed_le continuous_const hGain
  convert (hFloor.inter hClosed).isCompact using 1
  ext ν
  simp

/-- The upper envelope of the continuous entropy tests is the entropy integral for a continuous
strictly positive density. The probability `ν` is the measure with this density relative to `μ`. -/
theorem onsager_weak_entropy_test_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : ProbabilityMeasure X) (f : C(X, ℝ))
    (hPos : ∀ x, 0 < f x)
    (hDensity : ν.toMeasure = μ.toMeasure.withDensity (fun x => ENNReal.ofReal (f x)))
    (b : ℝ) :
    (∀ φ : C(X, ℝ), onsagerWeakEntropyTest μ ν φ ≤ b) ↔
      (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ.toMeasure) ≤ b := by
  have hIntegral (φ : C(X, ℝ)) : onsagerWeakEntropyTest μ ν φ =
      ∫ x, (f x * φ x - (Real.exp (φ x) - 1)) ∂μ.toMeasure := by
    have hProd : Continuous (fun x => f x * φ x) := f.continuous.mul φ.continuous
    have hExp : Continuous (fun x => Real.exp (φ x) - 1) :=
      (Real.continuous_exp.comp φ.continuous).sub continuous_const
    have hMeas : Measurable (fun x => ENNReal.ofReal (f x)) :=
      ENNReal.measurable_ofReal.comp f.continuous.measurable
    have hToReal (x : X) : (ENNReal.ofReal (f x)).toReal = f x :=
      ENNReal.toReal_ofReal (hPos x).le
    rw [onsagerWeakEntropyTest, hDensity, integral_withDensity_eq_integral_toReal_smul
      hMeas (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => φ x)]
    simp only [hToReal, smul_eq_mul]
    rw [integral_sub (hProd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hExp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let ℓ : C(X, ℝ) := ⟨fun x => Real.log (f x), f.continuous.log (fun x => (hPos x).ne')⟩
  have hEntropyContinuity : Continuous (fun x => f x * Real.log (f x) - f x + 1) :=
    ((f.continuous.mul ℓ.continuous).sub f.continuous).add continuous_const
  constructor
  · intro hb
    have h := hb ℓ
    rw [hIntegral] at h
    refine (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))).trans h
    change f x * Real.log (f x) - f x + 1 =
      f x * Real.log (f x) - (Real.exp (Real.log (f x)) - 1)
    rw [Real.exp_log (hPos x)]
    ring
  · intro hb φ
    rw [hIntegral]
    refine (integral_mono ?_ ?_ (fun x => ?_)).trans hb
    · exact ((f.continuous.mul φ.continuous).sub
        ((Real.continuous_exp.comp φ.continuous).sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact hEntropyContinuity.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have h := mul_le_mul_of_nonneg_right
        (Real.add_one_le_exp (φ x - Real.log (f x))) (hPos x).le
      rw [Real.exp_sub, Real.exp_log (hPos x), div_mul_cancel₀ _ (hPos x).ne'] at h
      linarith only [h]

end Coelestis.SoftMatter
