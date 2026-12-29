import Mathlib

/-!
# QF-243 · A finite-momentum window bound for the massless pole

Use the `MasslessPoleWeight` convention: the spectral variable `s` is mass
squared, the Euclidean variable `q` is positive momentum squared, and the
rescaled propagator is `q ∫ (q + s)⁻¹ dμ`. Isolating the zero atom leaves the
positive spectrum. Its contribution on the window `(0, a)` can be bounded
above by the window weight and below by that weight times `q / (q + a)`.
The tail `[a, ∞)` contributes at most its weight times the same factor.
A gap below `a` therefore gives an explicit bound linear in `q`. The
spectral measure is supplied, positive and finite.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace Coelestis.QuantumFieldTheory

/-- Two-sided finite-momentum bounds on the excess above the massless atom,
in terms of the positive low-mass window and the remaining spectral weight. -/
theorem massless_pole_window_error (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (q : ℝ) (hq : 0 < q) (a : ℝ≥0) (ha : 0 < a) :
    let error := q * (∫ s : ℝ≥0, (q + (s : ℝ))⁻¹ ∂μ) - μ.real {0}
    (q / (q + (a : ℝ))) * μ.real (Ioo 0 a) ≤ error ∧
      error ≤ μ.real (Ioo 0 a) + (q / (q + (a : ℝ))) * μ.real (Ici a) := by
  dsimp only
  let f : ℝ≥0 → ℝ := fun s => q / (q + (s : ℝ))
  have hDenominator (s : ℝ≥0) : 0 < q + (s : ℝ) := by positivity
  have hNonneg (s : ℝ≥0) : 0 ≤ f s := div_nonneg hq.le (hDenominator s).le
  have hLeOne (s : ℝ≥0) : f s ≤ 1 :=
    (div_le_one (hDenominator s)).mpr (le_add_of_nonneg_right s.coe_nonneg)
  have hf : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun s => by
      simpa only [Real.norm_of_nonneg (hNonneg s)] using hLeOne s
  have hScaled : q * (∫ s : ℝ≥0, (q + (s : ℝ))⁻¹ ∂μ) = ∫ s, f s ∂μ := by
    rw [← integral_const_mul]
    simp only [div_eq_mul_inv, f]
  have hZero : (∫ s in ({0} : Set ℝ≥0), f s ∂μ) = μ.real {0} := by
    rw [integral_singleton]
    simp [f, hq.ne', smul_eq_mul]
  have hPositive : ({0} : Set ℝ≥0)ᶜ = Ioi 0 := by
    ext s
    exact pos_iff_ne_zero.symm
  have hRemainder : (∫ s, f s ∂μ) - μ.real {0} = ∫ s in Ioi 0, f s ∂μ := by
    rw [← integral_add_compl (measurableSet_singleton (0 : ℝ≥0)) hf, hZero, hPositive,
      add_sub_cancel_left]
  have hDisjoint : Disjoint (Ioo (0 : ℝ≥0) a) (Ici a) :=
    disjoint_left.mpr fun _ hs ht => (not_lt_of_ge ht) hs.2
  have hSplit : (∫ s in Ioi 0, f s ∂μ) =
      (∫ s in Ioo 0 a, f s ∂μ) + ∫ s in Ici a, f s ∂μ := by
    rw [← Ioo_union_Ici_eq_Ioi ha,
      setIntegral_union hDisjoint measurableSet_Ici hf.integrableOn hf.integrableOn]
  have hWindowLower : (q / (q + (a : ℝ))) * μ.real (Ioo 0 a) ≤ ∫ s in Ioo 0 a, f s ∂μ := by
    have h := setIntegral_mono_on (s := Ioo 0 a) (integrable_const (q / (q + (a : ℝ)))).integrableOn
      hf.integrableOn measurableSet_Ioo (fun s hs =>
        div_le_div_of_nonneg_left hq.le (hDenominator s)
          (add_le_add_right (show (s : ℝ) ≤ (a : ℝ) from hs.2.le) q))
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h
  have hWindowUpper : (∫ s in Ioo 0 a, f s ∂μ) ≤ μ.real (Ioo 0 a) := by
    have h := setIntegral_mono_on (s := Ioo 0 a) hf.integrableOn (integrable_const (1 : ℝ)).integrableOn
      measurableSet_Ioo (fun s _ => hLeOne s)
    simpa only [setIntegral_one_eq_measureReal] using h
  have hTailUpper : (∫ s in Ici a, f s ∂μ) ≤ (q / (q + (a : ℝ))) * μ.real (Ici a) := by
    have h := setIntegral_mono_on (s := Ici a) hf.integrableOn
      (integrable_const (q / (q + (a : ℝ)))).integrableOn measurableSet_Ici
      (fun s hs => div_le_div_of_nonneg_left hq.le (hDenominator a)
        (add_le_add_right (show (a : ℝ) ≤ (s : ℝ) from hs) q))
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h
  rw [hScaled, hRemainder, hSplit]
  exact ⟨hWindowLower.trans (le_add_of_nonneg_right (integral_nonneg hNonneg)),
    add_le_add hWindowUpper hTailUpper⟩

/-- A mass-square gap leaves only the tail contribution, with an explicit
rational bound and a bound linear in Euclidean momentum squared. -/
theorem massless_pole_error_of_gap (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (q : ℝ) (hq : 0 < q) (a : ℝ≥0) (ha : 0 < a) (hGap : μ (Ioo 0 a) = 0) :
    let error := q * (∫ s : ℝ≥0, (q + (s : ℝ))⁻¹ ∂μ) - μ.real {0}
    0 ≤ error ∧ error ≤ (q / (q + (a : ℝ))) * μ.real (Ici a) ∧
      error ≤ (q / (a : ℝ)) * μ.real (Ici a) := by
  have hWindowZero : μ.real (Ioo 0 a) = 0 := by simp [Measure.real, hGap]
  obtain ⟨hLower, hUpper⟩ := massless_pole_window_error μ q hq a ha
  rw [hWindowZero, mul_zero] at hLower
  rw [hWindowZero, zero_add] at hUpper
  refine ⟨hLower, hUpper, hUpper.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hq.le (show 0 < (a : ℝ) from ha)
      (le_add_of_nonneg_left hq.le)) measureReal_nonneg

end Coelestis.QuantumFieldTheory
