import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Scalar Gevrey triangle inequalities (real `rpow` analysis)

Production module for the `gevrey_product_rule` proof packet (`packet_001`).  It
collects the purely one-dimensional real-power (`Real.rpow`) inequalities used as
scalar inputs to the later vector/Fourier milestones.  No Fourier infrastructure
is referenced here; everything is elementary `Real.rpow` analysis.

## This milestone (`M001`)

`tri_holder_increment` (`lemma_002`, Gevrey triangle inequality (ii)): for
`s ∈ (0,1)`, `K > 1`, `x, y ≥ 0` with the closeness hypothesis `|x - y| ≤ x / K`,
the increment of `r ↦ r ^ s` obeys the Hölder-type bound

`|x ^ s - y ^ s| ≤ (s / (K - 1) ^ (1 - s)) · |x - y| ^ s`.

The argument is the mean value theorem applied to `r ↦ r ^ s` on
`[min x y, max x y]` (whose derivative is `s · r ^ (s - 1)`), combined with the
antitonicity of `r ↦ r ^ (s - 1)` (exponent `s - 1 < 0`) and the monotonicity of
`r ↦ r ^ (1 - s)` (exponent `1 - s > 0`).  The degenerate case `x = y` is handled
separately; the closeness hypothesis forces `x > 0` whenever `x ≠ y`.

## This milestone (`M002`)

`tri_subadditive_comparable` (`lemma_003`, Gevrey triangle inequality (iii)): for
`s ∈ (0,1)`, `1 ≤ K`, and comparable arguments `0 ≤ y ≤ x ≤ K·y`, the power of a
sum is controlled by a constant `< 1` times the sum of powers,

`(x + y) ^ s ≤ (K / (1 + K)) ^ (1 - s) · (x ^ s + y ^ s)`.

The proof is the direct endpoint-algebra route (no calculus): after the degenerate
`x = 0` case (which forces `y = 0`), divide by the positive constant
`C = (K / (1 + K)) ^ (1 - s)` and reduce to
`(x + y) ^ s · ((1 + K) / K) ^ (1 - s) ≤ x ^ s + y ^ s`.  The comparability
`x ≤ K·y` gives `(1 + K) / K ≤ (x + y) / x`, hence (monotonicity of `r ↦ r ^ (1-s)`,
`1 - s > 0`) the left side is bounded by `(x + y) · x ^ (s - 1)`; expanding this and
using `y ≤ x` with antitonicity of `r ↦ r ^ (s - 1)` (`s - 1 < 0`) yields
`x ^ s + y ^ s`.  Only `Real.rpow` monotonicity lemmas are used.

## This milestone (`M003`)

`tri_difference_quotient` (`lemma_001`, Gevrey triangle inequality (i)): for
`s ∈ (0,1)` and `x, y ≥ 0`, the increment of `r ↦ r ^ s` is controlled by the
divided difference with the *universal* constant `2`,

`|x ^ s - y ^ s| ≤ 2 · |x - y| / (x ^ (1 - s) + y ^ (1 - s))`.

(When `x = y = 0` both sides are `0` under the `Real.rpow`/division conventions.)
The proof is symmetric in `x, y`, so the ordered case `0 ≤ y ≤ x` is isolated as
`tri_difference_quotient_ordered`.  There, after the degenerate `x = 0` case
(which forces `y = 0`), one clears the positive denominator and reduces to
`(x ^ s - y ^ s)(x ^ (1-s) + y ^ (1-s)) ≤ 2(x - y)`.  Expanding the product and
using the two endpoint bounds `x ^ s · y ^ (1-s) ≤ x` and `y ≤ x ^ (1-s) · y ^ s`
— both consequences of `y ≤ x` and the monotonicity of `r ↦ r ^ (1-s)`
(`1 - s > 0`) — closes it.  This standalone result is **not** consumed by MR1;
it is recorded for reuse.

This module contains complete proofs with no proof holes or escape hatches.
-/

namespace GevreyScalarInequalities

open Set

/-- **Gevrey triangle inequality (ii)** (`lemma_002`).  If `y` is within a factor
of `x` (`|x - y| ≤ x / K`, `K > 1`), then the increment of `r ↦ r ^ s` obeys a
Hölder bound of exponent `s` with explicit constant `s / (K - 1) ^ (1 - s)`.
Real powers are `Real.rpow` throughout. -/
theorem tri_holder_increment {s K x y : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hK : 1 < K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hclose : |x - y| ≤ x / K) :
    |x ^ s - y ^ s| ≤ (s / (K - 1) ^ (1 - s)) * |x - y| ^ s := by
  -- Degenerate case: `x = y` makes both sides `0`.
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, abs_zero, Real.zero_rpow (ne_of_gt hs.1), mul_zero, le_refl]
  -- Main case: `x ≠ y`.
  have hKpos : (0 : ℝ) < K := lt_trans one_pos hK
  have hKne : K ≠ 0 := hKpos.ne'
  have hK1 : (0 : ℝ) < K - 1 := by linarith
  -- The closeness hypothesis forces `x > 0`.
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hx with h | h
    · exfalso
      have hyle : y ≤ 0 := by
        have hc := hclose
        rw [← h, zero_sub, abs_neg, abs_of_nonneg hy, zero_div] at hc
        exact hc
      exact hne (by rw [← h, le_antisymm hyle hy])
    · exact h
  -- Lower bound on `y` from closeness: `y ≥ x (K-1)/K`.
  have hxy_le : x - y ≤ x / K := (le_abs_self _).trans hclose
  have hyge : x * (K - 1) / K ≤ y := by
    have heq : x * (K - 1) / K = x - x / K := by field_simp
    rw [heq]; linarith
  have hmpos : 0 < x * (K - 1) / K := div_pos (mul_pos hxpos hK1) hKpos
  have hypos : 0 < y := lt_of_lt_of_le hmpos hyge
  -- `min x y` is positive and bounded below by `x (K-1)/K`.
  have hxm : x * (K - 1) / K ≤ x := by
    have heq : x * (K - 1) / K = x - x / K := by field_simp
    have hxk : 0 < x / K := div_pos hxpos hKpos
    rw [heq]; linarith
  have hmin_ge : x * (K - 1) / K ≤ min x y := le_min hxm hyge
  have hapos : 0 < min x y := lt_min hxpos hypos
  have hab_lt : min x y < max x y := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have hbma_pos : 0 < max x y - min x y := by linarith
  -- The two scalar `abs` identities, via the orientation of `x` and `y`.
  have habs_xy : |x - y| = max x y - min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  have hba_le : max x y - min x y ≤ x / K := by rw [← habs_xy]; exact hclose
  have habs_pow : |x ^ s - y ^ s| = (max x y) ^ s - (min x y) ^ s := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hx h hs.1.le))]
    · rw [min_eq_right h, max_eq_left h,
        abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy h hs.1.le))]
  -- Mean value theorem for `r ↦ r ^ s` on `[min x y, max x y]`.
  have hcont : ContinuousOn (fun r : ℝ => r ^ s) (Set.Icc (min x y) (max x y)) := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hapos hr.1).ne'
    exact (Real.hasDerivAt_rpow_const (Or.inl hr0)).continuousAt.continuousWithinAt
  have hderiv : ∀ r ∈ Set.Ioo (min x y) (max x y),
      HasDerivAt (fun r : ℝ => r ^ s) (s * r ^ (s - 1)) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hapos.trans hr.1).ne'
    exact Real.hasDerivAt_rpow_const (Or.inl hr0)
  obtain ⟨c, hcmem, hcslope⟩ :=
    exists_hasDerivAt_eq_slope (fun r : ℝ => r ^ s) (fun r : ℝ => s * r ^ (s - 1))
      hab_lt hcont hderiv
  have hslope : (max x y) ^ s - (min x y) ^ s = s * c ^ (s - 1) * (max x y - min x y) := by
    rw [eq_div_iff hbma_pos.ne'] at hcslope
    exact hcslope.symm
  -- Split `(max - min)` into `(max - min)^(1-s) · (max - min)^s`.
  have hDsplit : max x y - min x y
      = (max x y - min x y) ^ (1 - s) * (max x y - min x y) ^ s := by
    rw [← Real.rpow_add hbma_pos, show (1 - s) + s = 1 by ring, Real.rpow_one]
  -- Pointwise bounds on the three `rpow` factors.
  have hcm : c ^ (s - 1) ≤ (x * (K - 1) / K) ^ (s - 1) :=
    le_trans
      (Real.rpow_le_rpow_of_nonpos hapos hcmem.1.le (by linarith [hs.2]))
      (Real.rpow_le_rpow_of_nonpos hmpos hmin_ge (by linarith [hs.2]))
  have hD : (max x y - min x y) ^ (1 - s) ≤ (x / K) ^ (1 - s) :=
    Real.rpow_le_rpow hbma_pos.le hba_le (by linarith [hs.2])
  -- The constant collapses exactly to `s / (K-1)^(1-s)`.
  have hconst : s * ((x * (K - 1) / K) ^ (s - 1)) * ((x / K) ^ (1 - s))
      = s / (K - 1) ^ (1 - s) := by
    have hxKpos : (0 : ℝ) < x / K := div_pos hxpos hKpos
    have hA : ((K - 1) * (x / K)) ^ (s - 1)
        = (K - 1) ^ (s - 1) * (x / K) ^ (s - 1) := Real.mul_rpow hK1.le hxKpos.le
    have hB : (x / K) ^ (s - 1) * (x / K) ^ (1 - s) = 1 := by
      rw [← Real.rpow_add hxKpos, show (s - 1) + (1 - s) = 0 by ring, Real.rpow_zero]
    have hC : (K - 1) ^ (s - 1) = ((K - 1) ^ (1 - s))⁻¹ := by
      rw [show (s - 1) = -(1 - s) by ring, Real.rpow_neg hK1.le]
    calc s * ((x * (K - 1) / K) ^ (s - 1)) * ((x / K) ^ (1 - s))
        = s * (((K - 1) * (x / K)) ^ (s - 1)) * ((x / K) ^ (1 - s)) := by
            rw [show x * (K - 1) / K = (K - 1) * (x / K) by ring]
      _ = s * ((K - 1) ^ (s - 1) * (x / K) ^ (s - 1)) * ((x / K) ^ (1 - s)) := by rw [hA]
      _ = s * (K - 1) ^ (s - 1) * ((x / K) ^ (s - 1) * (x / K) ^ (1 - s)) := by ring
      _ = s * (K - 1) ^ (s - 1) * 1 := by rw [hB]
      _ = s * (K - 1) ^ (s - 1) := by rw [mul_one]
      _ = s * ((K - 1) ^ (1 - s))⁻¹ := by rw [hC]
      _ = s / (K - 1) ^ (1 - s) := by rw [div_eq_mul_inv]
  -- The core scalar inequality on the leading factor.
  have hcore : s * c ^ (s - 1) * (max x y - min x y) ^ (1 - s) ≤ s / (K - 1) ^ (1 - s) := by
    rw [← hconst]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hcm hs.1.le
    · exact hD
    · exact Real.rpow_nonneg hbma_pos.le _
    · exact mul_nonneg hs.1.le (Real.rpow_nonneg hmpos.le _)
  -- Assemble.
  rw [habs_pow, habs_xy]
  calc (max x y) ^ s - (min x y) ^ s
      = s * c ^ (s - 1) * (max x y - min x y) := hslope
    _ = s * c ^ (s - 1) * ((max x y - min x y) ^ (1 - s) * (max x y - min x y) ^ s) := by
          rw [← hDsplit]
    _ = (s * c ^ (s - 1) * (max x y - min x y) ^ (1 - s)) * (max x y - min x y) ^ s := by ring
    _ ≤ (s / (K - 1) ^ (1 - s)) * (max x y - min x y) ^ s :=
          mul_le_mul_of_nonneg_right hcore (Real.rpow_nonneg hbma_pos.le _)

/-- **Gevrey triangle inequality (iii)** (`lemma_003`).  For comparable
nonnegative arguments `0 ≤ y ≤ x ≤ K · y` with `1 ≤ K`, the power of the sum is
controlled by a constant `< 1` times the sum of the powers:
`(x + y) ^ s ≤ (K / (1 + K)) ^ (1 - s) · (x ^ s + y ^ s)`.  Real powers are
`Real.rpow` throughout.  Direct endpoint-algebra proof; no calculus. -/
theorem tri_subadditive_comparable {s K x y : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hK : 1 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hxKy : x ≤ K * y) :
    (x + y) ^ s ≤ (K / (1 + K)) ^ (1 - s) * (x ^ s + y ^ s) := by
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hK1pos : (0 : ℝ) < 1 + K := by linarith
  have hCpos : (0 : ℝ) < K / (1 + K) := div_pos hKpos hK1pos
  have hDbase : (0 : ℝ) < (1 + K) / K := div_pos hK1pos hKpos
  have h1s : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
  have hs1 : s - 1 ≤ 0 := by linarith [hs.2]
  -- Degenerate case: `x = 0` forces `y = 0`, both sides are `0`.
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · have hxe : x = 0 := hx0.symm
    have hye : y = 0 := le_antisymm (hxe ▸ hyx) hy
    subst hxe; subst hye
    simp [Real.zero_rpow hs.1.ne']
  -- Main case: `x > 0`, and then `y > 0` (else `x ≤ K·0 = 0`).
  have hypos : 0 < y := by
    rcases hy.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, mul_zero] at hxKy; linarith
  have hxy : (0 : ℝ) < x + y := by linarith
  have hxynn : (0 : ℝ) ≤ x + y := hxy.le
  -- Comparability gives `(1 + K) / K ≤ (x + y) / x`.
  have key1 : (1 + K) / K ≤ (x + y) / x := by
    rw [div_le_div_iff₀ hKpos hxpos]
    nlinarith [hxKy]
  -- Monotonicity of `r ↦ r ^ (1 - s)` on the comparison.
  have key2 : (x + y) ^ s * ((1 + K) / K) ^ (1 - s)
      ≤ (x + y) ^ s * ((x + y) / x) ^ (1 - s) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hDbase.le key1 h1s)
      (Real.rpow_nonneg hxynn s)
  -- Algebraic collapse of the upper bound.
  have eq1 : (x + y) ^ s * ((x + y) / x) ^ (1 - s) = (x + y) * x ^ (s - 1) := by
    rw [Real.div_rpow hxynn hxpos.le (1 - s), div_eq_mul_inv,
      ← Real.rpow_neg hxpos.le (1 - s), show (-(1 - s)) = s - 1 by ring,
      ← mul_assoc, ← Real.rpow_add hxy, show s + (1 - s) = 1 by ring, Real.rpow_one]
  -- `(x + y) · x ^ (s-1) ≤ x ^ s + y ^ s` using `y ≤ x`.
  have key3 : (x + y) * x ^ (s - 1) ≤ x ^ s + y ^ s := by
    have hxx : x * x ^ (s - 1) = x ^ s := by
      have h : x ^ (1 : ℝ) * x ^ (s - 1) = x ^ s := by
        rw [← Real.rpow_add hxpos, show (1 : ℝ) + (s - 1) = s by ring]
      rwa [Real.rpow_one] at h
    have hyy : y * y ^ (s - 1) = y ^ s := by
      have h : y ^ (1 : ℝ) * y ^ (s - 1) = y ^ s := by
        rw [← Real.rpow_add hypos, show (1 : ℝ) + (s - 1) = s by ring]
      rwa [Real.rpow_one] at h
    have hanti : x ^ (s - 1) ≤ y ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos hypos hyx hs1
    have hyterm : y * x ^ (s - 1) ≤ y ^ s :=
      (mul_le_mul_of_nonneg_left hanti hy).trans_eq hyy
    calc (x + y) * x ^ (s - 1)
        = x * x ^ (s - 1) + y * x ^ (s - 1) := by ring
      _ = x ^ s + y * x ^ (s - 1) := by rw [hxx]
      _ ≤ x ^ s + y ^ s := by linarith [hyterm]
  have core : (x + y) ^ s * ((1 + K) / K) ^ (1 - s) ≤ x ^ s + y ^ s := by
    refine key2.trans ?_; rw [eq1]; exact key3
  -- `C · D = 1`, so multiplying `core` by `C` reproduces the goal.
  have hCD : (K / (1 + K)) ^ (1 - s) * ((1 + K) / K) ^ (1 - s) = 1 := by
    rw [← Real.mul_rpow hCpos.le hDbase.le]
    have hpos : (0 : ℝ) < (1 + K) * K := by positivity
    rw [div_mul_div_comm, mul_comm K (1 + K), div_self hpos.ne', Real.one_rpow]
  have hCnn : (0 : ℝ) ≤ (K / (1 + K)) ^ (1 - s) := Real.rpow_nonneg hCpos.le _
  have final : (x + y) ^ s
      = (K / (1 + K)) ^ (1 - s) * ((x + y) ^ s * ((1 + K) / K) ^ (1 - s)) := by
    rw [← mul_assoc, mul_comm _ ((x + y) ^ s), mul_assoc, hCD, mul_one]
  rw [final]
  exact mul_le_mul_of_nonneg_left core hCnn

/-- Ordered version of the difference-quotient bound (`lemma_001`), assuming
`0 ≤ y ≤ x`.  The full symmetric statement is `tri_difference_quotient`. -/
theorem tri_difference_quotient_ordered {s x y : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hy : 0 ≤ y) (hyx : y ≤ x) :
    |x ^ s - y ^ s| ≤ 2 * |x - y| / (x ^ (1 - s) + y ^ (1 - s)) := by
  have hx : 0 ≤ x := hy.trans hyx
  have h1s : (0 : ℝ) < 1 - s := by linarith [hs.2]
  -- Degenerate case `x = 0` forces `y = 0`; both sides are `0`.
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · have hxe : x = 0 := hx0.symm
    have hye : y = 0 := le_antisymm (hxe ▸ hyx) hy
    subst hxe; subst hye
    simp
  -- Main case `x > 0`, so the denominator is positive.
  have hDpos : 0 < x ^ (1 - s) + y ^ (1 - s) := by
    have h1 : 0 < x ^ (1 - s) := Real.rpow_pos_of_pos hxpos _
    have h2 : 0 ≤ y ^ (1 - s) := Real.rpow_nonneg hy _
    linarith
  have hxs_ge : y ^ s ≤ x ^ s := Real.rpow_le_rpow hy hyx hs.1.le
  have habs_pow : |x ^ s - y ^ s| = x ^ s - y ^ s := abs_of_nonneg (sub_nonneg.mpr hxs_ge)
  have habs_diff : |x - y| = x - y := abs_of_nonneg (by linarith)
  -- The two `rpow` product identities `x ^ s · x ^ (1-s) = x`, `y ^ s · y ^ (1-s) = y`.
  have hxx : x ^ s * x ^ (1 - s) = x := by
    rw [← Real.rpow_add hxpos, show s + (1 - s) = (1 : ℝ) by ring, Real.rpow_one]
  have hyy : y ^ s * y ^ (1 - s) = y := by
    rw [← Real.rpow_add' hy (by rw [show s + (1 - s) = (1 : ℝ) by ring]; norm_num),
      show s + (1 - s) = (1 : ℝ) by ring, Real.rpow_one]
  -- Two endpoint bounds, both from `y ≤ x` and monotonicity of `r ↦ r ^ (1 - s)`.
  have f1 : x ^ s * y ^ (1 - s) ≤ x := by
    calc x ^ s * y ^ (1 - s)
        ≤ x ^ s * x ^ (1 - s) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy hyx h1s.le) (Real.rpow_nonneg hx s)
      _ = x := hxx
  have f2 : y ≤ x ^ (1 - s) * y ^ s := by
    have hy2 : y ^ (1 - s) * y ^ s = y := by
      rw [← Real.rpow_add' hy (by rw [show (1 - s) + s = (1 : ℝ) by ring]; norm_num),
        show (1 - s) + s = (1 : ℝ) by ring, Real.rpow_one]
    calc y = y ^ (1 - s) * y ^ s := hy2.symm
      _ ≤ x ^ (1 - s) * y ^ s :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy hyx h1s.le) (Real.rpow_nonneg hy s)
  -- Clear the positive denominator and expand the product.
  rw [habs_pow, habs_diff, le_div_iff₀ hDpos]
  have hexp : (x ^ s - y ^ s) * (x ^ (1 - s) + y ^ (1 - s))
      = x ^ s * x ^ (1 - s) + x ^ s * y ^ (1 - s)
        - x ^ (1 - s) * y ^ s - y ^ s * y ^ (1 - s) := by ring
  rw [hexp, hxx, hyy]
  linarith [f1, f2]

/-- **Gevrey triangle inequality (i)** (`lemma_001`).  For `s ∈ (0,1)` and
nonnegative `x, y`, the increment of `r ↦ r ^ s` is controlled by the divided
difference with the *universal* constant `2`:
`|x ^ s - y ^ s| ≤ 2 * |x - y| / (x ^ (1 - s) + y ^ (1 - s))`.
(When `x = y = 0` both sides are `0` under the `Real.rpow`/division conventions.)
Real powers are `Real.rpow` throughout.  Not consumed by MR1; recorded for reuse. -/
theorem tri_difference_quotient {s x y : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ s - y ^ s| ≤ 2 * |x - y| / (x ^ (1 - s) + y ^ (1 - s)) := by
  rcases le_total y x with h | h
  · exact tri_difference_quotient_ordered hs hy h
  · rw [abs_sub_comm (x ^ s) (y ^ s), abs_sub_comm x y, add_comm (x ^ (1 - s)) (y ^ (1 - s))]
    exact tri_difference_quotient_ordered hs hx h

/-- **Exponential difference bound** (`lemma_003`).  The increment of `Real.exp`
between `u` and `v` is controlled by the input increment times the exponential of
the larger endpoint: `|Real.exp u - Real.exp v| ≤ |u - v| · Real.exp (max u v)`.
The proof reduces by symmetry to the ordered case, where the mean value theorem
for `Real.exp` (whose derivative is `Real.exp`) produces an interior point `c`
with `Real.exp b - Real.exp a = Real.exp c · (b - a)`, and monotonicity of `exp`
bounds `Real.exp c ≤ Real.exp b`. -/
theorem abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ |u - v| * Real.exp (max u v) := by
  -- Ordered increment bound `exp b - exp a ≤ (b - a) · exp b` for `a ≤ b`.
  have key : ∀ a b : ℝ, a ≤ b → Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
          Real.continuous_exp.continuousOn (fun x _ => Real.hasDerivAt_exp x)
      rw [eq_div_iff (by linarith : b - a ≠ 0)] at hslope
      have hcle : Real.exp c ≤ Real.exp b := Real.exp_le_exp.mpr hc.2.le
      have hba : 0 ≤ b - a := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hcle hba]
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_sub_comm (Real.exp u) (Real.exp v), abs_sub_comm u v]
    have hexp : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact key u v h
  · rw [max_eq_left h]
    have hexp : Real.exp v ≤ Real.exp u := Real.exp_le_exp.mpr h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact key v u h

/-- **Concavity tangent bound for `r ↦ r ^ s`** (`lemma_004`).  For `0 < s ≤ 1`,
`P > 0` and `h ≥ 0`, the increment of the concave power `r ↦ r ^ s` lies below its
tangent line at `P`:

`(P + h) ^ s - P ^ s ≤ s · P ^ (s - 1) · h`.

Real powers are `Real.rpow` throughout.  The proof is the mean value theorem for
`r ↦ r ^ s` on `[P, P + h]` (derivative `s · r ^ (s - 1)`), producing an interior
point `c` with increment `s · c ^ (s - 1) · h`, followed by the antitonicity of
`r ↦ r ^ (s - 1)` (exponent `s - 1 ≤ 0`), which bounds `c ^ (s - 1) ≤ P ^ (s - 1)`
since `c ≥ P > 0`.  The degenerate case `h = 0` makes both sides `0`. -/
theorem rpow_concave_tangent_bound {s P h : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hP : 0 < P) (hh : 0 ≤ h) :
    (P + h) ^ s - P ^ s ≤ s * P ^ (s - 1) * h := by
  -- Degenerate case: `h = 0` makes both sides `0`.
  rcases eq_or_lt_of_le hh with h0 | hpos
  · rw [← h0]; simp
  -- Main case `h > 0`: mean value theorem for `r ↦ r ^ s` on `[P, P + h]`.
  have hPh : P < P + h := by linarith
  have hcont : ContinuousOn (fun r : ℝ => r ^ s) (Set.Icc P (P + h)) := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hP hr.1).ne'
    exact (Real.hasDerivAt_rpow_const (Or.inl hr0)).continuousAt.continuousWithinAt
  have hderiv : ∀ r ∈ Set.Ioo P (P + h),
      HasDerivAt (fun r : ℝ => r ^ s) (s * r ^ (s - 1)) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hP.trans hr.1).ne'
    exact Real.hasDerivAt_rpow_const (Or.inl hr0)
  obtain ⟨c, hcmem, hcslope⟩ :=
    exists_hasDerivAt_eq_slope (fun r : ℝ => r ^ s) (fun r : ℝ => s * r ^ (s - 1))
      hPh hcont hderiv
  -- The MVT increment identity (the denominator `P + h - P` collapses to `h`).
  have hden : P + h - P = h := by ring
  rw [eq_div_iff (by rw [hden]; exact hpos.ne'), hden] at hcslope
  -- Antitonicity of `r ↦ r ^ (s - 1)` (`s - 1 ≤ 0`) on `P ≤ c`.
  have hanti : c ^ (s - 1) ≤ P ^ (s - 1) :=
    Real.rpow_le_rpow_of_nonpos hP hcmem.1.le (by linarith)
  calc (P + h) ^ s - P ^ s
      = s * c ^ (s - 1) * h := hcslope.symm
    _ ≤ s * P ^ (s - 1) * h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hanti hs.le) hh

/-- **Scalar Bernoulli inequality** (`lemma_007`).  For `a ∈ (0,1]` and
`u ∈ (0,1]`, the concave power `r ↦ r ^ a` lies above its Bernoulli lower bound:

`a · (1 - u) ≤ 1 - u ^ a`.

Real powers are `Real.rpow` throughout.  This is the concave Bernoulli inequality
`u ^ a ≤ 1 + a · (u - 1)` for `0 ≤ a ≤ 1` and `u ≥ 0`, obtained from Mathlib's
`rpow_one_add_le_one_add_mul_self` with `s = u - 1` (so `1 + s = u ≥ 0` gives
`-1 ≤ s`); rearranging yields the stated form.  The domain `u ∈ (0,1]` keeps the
inequality in the concave regime relevant to the Gevrey time-gap estimate. -/
theorem rpow_bernoulli_lower {a u : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    a * (1 - u) ≤ 1 - u ^ a := by
  have hbern := rpow_one_add_le_one_add_mul_self (s := u - 1)
    (by linarith [hu.1]) ha.1.le ha.2
  rw [show (1 : ℝ) + (u - 1) = u by ring] at hbern
  nlinarith [hbern]

/-- **Scalar absorption bound** (`lemma_008` scalar core).  For `β > 0` and
`s > 0` the identity function `r` is dominated, uniformly for `r ≥ 1`, by a fixed
multiple of `Real.exp (β · rˢ)`: there is a finite `C > 0` with
`r ≤ C · Real.exp (β · r ^ s)` for all `r ≥ 1` (equivalently
`sup_{r ≥ 1} r · Real.exp (-(β) · r ^ s) < ∞`).  The statement is λ-free (pure
scalar), so it is reusable outside the Gevrey context.

The witness is explicit rather than a supremum: with `n = ⌈s⁻¹⌉₊` (so
`1 ≤ s · n`) the exponential power-series bound `Real.pow_div_factorial_le_exp`
gives `(β · rˢ) ^ n / n ! ≤ Real.exp (β · rˢ)`, and the constant `C = n ! / βⁿ`
cancels the `βⁿ` and `n !`, leaving `(rˢ) ^ n = r ^ (s · n) ≥ r ^ 1 = r` (base
`r ≥ 1`, exponent `s · n ≥ 1`).  Real powers are `Real.rpow` throughout. -/
theorem self_le_const_mul_exp_rpow {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → r ≤ C * Real.exp (β * r ^ s) := by
  -- Choose `n = ⌈s⁻¹⌉₊`, so the exponent `s · n` is at least `1`.
  set n : ℕ := ⌈s⁻¹⌉₊ with hn
  have hns : (1 : ℝ) ≤ s * (n : ℝ) := by
    have hceil : s⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left hceil hs.le
    rwa [mul_inv_cancel₀ hs.ne'] at h
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hβn : (β : ℝ) ^ n ≠ 0 := (pow_pos hβ n).ne'
  -- The explicit majorant `C = n ! / βⁿ`.
  refine ⟨(Nat.factorial n : ℝ) / β ^ n,
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hβ n), fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le one_pos hr
  have hrs_pos : 0 < r ^ s := Real.rpow_pos_of_pos hr0 s
  have hy : (0 : ℝ) ≤ β * r ^ s := (mul_pos hβ hrs_pos).le
  -- Power-series lower bound on the exponential at the nonnegative point `β · rˢ`.
  have hexp := Real.pow_div_factorial_le_exp (β * r ^ s) hy n
  -- `(rˢ) ^ n = r ^ (s · n)`.
  have hrsn : (r ^ s) ^ n = r ^ (s * (n : ℝ)) := by
    rw [Real.rpow_mul hr0.le, Real.rpow_natCast]
  -- `r = r ^ 1 ≤ r ^ (s · n)` since `r ≥ 1` and `s · n ≥ 1`.
  have hle : r ≤ r ^ (s * (n : ℝ)) := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (s * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hr hns
  -- Multiply the power-series bound by the positive constant `C`.
  have hmul : (Nat.factorial n : ℝ) / β ^ n * ((β * r ^ s) ^ n / (Nat.factorial n : ℝ))
      ≤ (Nat.factorial n : ℝ) / β ^ n * Real.exp (β * r ^ s) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  -- The constant cancels the `βⁿ` and `n !`, leaving `r ^ (s · n)`.
  have hsimp : (Nat.factorial n : ℝ) / β ^ n * ((β * r ^ s) ^ n / (Nat.factorial n : ℝ))
      = r ^ (s * (n : ℝ)) := by
    rw [mul_pow, hrsn]; field_simp
  rw [hsimp] at hmul
  exact hle.trans hmul

/-- **Scale-free sharp Gaussian profile bound** (`S1`, packet `packet_001`).  The
Gaussian profile `y ↦ y ^ N · exp(-y²)` is bounded on `[0, ∞)` by its sharp global
maximum value:

`y ^ N * Real.exp (-(y ^ 2)) ≤ ((N : ℝ) / (2 * Real.exp 1)) ^ ((N : ℝ) / 2)`.

The exponent `(N : ℝ) / 2` is `Real.rpow`.  For `N = 0` the bound is `exp(-y²) ≤ 1`
(the right side is `_ ^ 0 = 1`).  For `N ≥ 1` and `y > 0` the argument is the
log-concavity route: writing `a = N/2 > 0` and taking `Real.log`, the profile
maximization reduces to `a · log(y²) − y² ≤ a · log a − a`, which is exactly the
tangent bound `log(t / a) ≤ t / a − 1` (`Real.log_le_sub_one_of_pos`) at `t = y²`
scaled by `a`; exponentiating recovers the sharp constant `(N/(2e))^{N/2}`.  This
is the sole calculus-heavy input to the scaled bounds `pow_mul_exp_neg_sq_le`
(MR-1) and `gevrey_pow_mul_exp_bound` (MR-2).  Real powers are `Real.rpow`. -/
theorem pow_mul_exp_neg_sq_profile_le (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ N * Real.exp (-(y ^ 2)) ≤ ((N : ℝ) / (2 * Real.exp 1)) ^ ((N : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  -- `N = 0`: the right side is `_ ^ 0 = 1` and `exp(-y²) ≤ 1`.
  · subst hN0
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, Real.rpow_zero]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
  · rcases eq_or_lt_of_le hy with hy0 | hypos
    -- `N ≥ 1`, `y = 0`: the left side is `0`, the right side is nonnegative.
    · subst hy0
      rw [zero_pow hNpos.ne', zero_mul]
      positivity
    -- Main case `N ≥ 1`, `y > 0`: log-concavity maximization.
    · have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have ha : (0 : ℝ) < (N : ℝ) / 2 := by positivity
      have hbase : (0 : ℝ) < (N : ℝ) / (2 * Real.exp 1) := by positivity
      -- Rewrite the left side as `exp(a · log(y²) − y²)` with `a = N/2`.
      have hyN : y ^ N = Real.exp ((N : ℝ) * Real.log y) := by
        rw [← Real.rpow_natCast y N, Real.rpow_def_of_pos hypos, mul_comm]
      have hLHS : y ^ N * Real.exp (-(y ^ 2))
          = Real.exp ((N : ℝ) / 2 * Real.log (y ^ 2) - y ^ 2) := by
        rw [hyN, ← Real.exp_add]
        congr 1
        rw [Real.log_pow]
        push_cast
        ring
      -- Rewrite the right side as `exp(a · log a − a)`.
      have hlogsplit : Real.log ((N : ℝ) / (2 * Real.exp 1)) = Real.log ((N : ℝ) / 2) - 1 := by
        rw [show (N : ℝ) / (2 * Real.exp 1) = ((N : ℝ) / 2) / Real.exp 1 by ring,
            Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
      have hRHS : ((N : ℝ) / (2 * Real.exp 1)) ^ ((N : ℝ) / 2)
          = Real.exp ((N : ℝ) / 2 * Real.log ((N : ℝ) / 2) - (N : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos hbase, mul_comm, hlogsplit]
        congr 1
        ring
      rw [hLHS, hRHS]
      apply Real.exp_le_exp.mpr
      -- Core maximization: `a · log(y²) − y² ≤ a · log a − a`, `a = N/2`.
      set a := (N : ℝ) / 2 with ha_def
      have hane : a ≠ 0 := ne_of_gt ha
      have hlog : Real.log (y ^ 2 / a) ≤ y ^ 2 / a - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hdiv : Real.log (y ^ 2 / a) = Real.log (y ^ 2) - Real.log a :=
        Real.log_div (by positivity) hane
      have hat : a * (y ^ 2 / a) = y ^ 2 := by field_simp
      have H := mul_le_mul_of_nonneg_left hlog ha.le
      rw [hdiv, mul_sub, mul_sub, mul_one, hat] at H
      linarith [H]

/-- **Sharp scaled Gaussian multiplier bound** (`lemma_001`, MR-1, packet
`packet_001`).  Scaling `pow_mul_exp_neg_sq_profile_le` by `ε > 0`, the profile
`x ↦ x ^ N · exp(-(ε² x²))` is bounded on `[0, ∞)` by the sharp constant divided by
`ε ^ N`:

`x ^ N * Real.exp (-(ε ^ 2 * x ^ 2)) ≤ ((N : ℝ) / (2 * Real.exp 1)) ^ ((N : ℝ) / 2) * (ε ^ N)⁻¹`.

The exponent `(N : ℝ) / 2` is `Real.rpow`; `(ε ^ N)⁻¹` is the real inverse of the
`Monoid.npow` power `ε ^ N`.  The proof substitutes `y = ε · x ≥ 0` into
`pow_mul_exp_neg_sq_profile_le`: there `(ε x) ^ 2 = ε² x²` and `(ε x) ^ N = ε^N · x^N`
(`mul_pow`), so clearing the positive factor `ε ^ N` recovers the stated bound.  This
is the scale-aware input MR-1 to the Gevrey/Young bound `gevrey_pow_mul_exp_bound`
(MR-2). -/
theorem pow_mul_exp_neg_sq_le (N : ℕ) {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    x ^ N * Real.exp (-(ε ^ 2 * x ^ 2))
      ≤ ((N : ℝ) / (2 * Real.exp 1)) ^ ((N : ℝ) / 2) * (ε ^ N)⁻¹ := by
  -- Apply the scale-free profile bound at `y = ε · x ≥ 0`.
  have hM := pow_mul_exp_neg_sq_profile_le N (mul_nonneg hε.le hx)
  have hεN : (0 : ℝ) < ε ^ N := pow_pos hε N
  -- `(ε x) ^ N = ε^N · x^N` and `(ε x) ^ 2 = ε² · x²`.
  rw [mul_pow, mul_pow] at hM
  -- Clear the positive factor `ε ^ N`.
  rw [← div_eq_mul_inv, le_div_iff₀ hεN]
  calc x ^ N * Real.exp (-(ε ^ 2 * x ^ 2)) * ε ^ N
      = ε ^ N * x ^ N * Real.exp (-(ε ^ 2 * x ^ 2)) := by ring
    _ ≤ ((N : ℝ) / (2 * Real.exp 1)) ^ ((N : ℝ) / 2) := hM

/-- **Gevrey/Young multiplier bound** (`lemma_002`, MR-2, packet `packet_001`).
Combining a Young/`½ε²x²`-split with the sharp scaled Gaussian bound `MR-1`, the
mixed profile `x ↦ x ^ N · exp(r·xˢ − ε²x²)` (`x ≥ 1`, `0 ≤ r`, `0 < s ≤ 1`) obeys

`x ^ N * exp (r · x ^ s − ε² x²)
    ≤ exp (r + r² / (2 ε²)) · ((N : ℝ) / (e · ε²)) ^ ((N : ℝ) / 2)`.

The exponents `x ^ s` and `((N : ℝ) / 2)` are `Real.rpow`; `x ^ N`, `x ^ 2`, `ε ^ 2`
are `Monoid.npow`.  The proof chains: (1) `x ^ s ≤ x` for `1 ≤ x`, `s ≤ 1`, hence
`r·xˢ ≤ r·x`; (2) the Young inequality `r·x − ½ε²x² ≤ r²/(2ε²)` (from
`(r − ε²x)² ≥ 0`), so the exponent is bounded by `r²/(2ε²) − ½ε²x²`; (3)
`exp`-monotonicity splits off the Gaussian factor `exp(−½ε²x²)`; (4) `MR-1`
(`pow_mul_exp_neg_sq_le`) at scale `ε/√2` (so `(ε/√2)² = ½ε²`) bounds
`x ^ N · exp(−½ε²x²) ≤ C_N · ((ε/√2) ^ N)⁻¹`, and the `rpow` identity
`C_N · ((ε/√2) ^ N)⁻¹ = (N/(e ε²)) ^ (N/2)` collapses the constant; (5) the slack
factor `e ^ r ≥ 1` restores the stated `exp (r + r²/(2ε²))` prefactor. -/
theorem gevrey_pow_mul_exp_bound (N : ℕ) {ε r s x : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hs : 0 < s) (hs1 : s ≤ 1) (hx : 1 ≤ x) :
    x ^ N * Real.exp (r * x ^ s - ε ^ 2 * x ^ 2)
      ≤ Real.exp (r + r ^ 2 / (2 * ε ^ 2)) *
          ((N : ℝ) / (Real.exp 1 * ε ^ 2)) ^ ((N : ℝ) / 2) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hεne : ε ≠ 0 := hε.ne'
  have he1 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  -- Step (1): `x ^ s ≤ x`, hence `r · x ^ s ≤ r · x`.
  have hxs_le_x : x ^ s ≤ x := by
    calc x ^ s ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hs1
      _ = x := Real.rpow_one x
  have hrxs : r * x ^ s ≤ r * x := mul_le_mul_of_nonneg_left hxs_le_x hr
  -- Step (2): Young inequality `r · x − ½ε²x² ≤ r²/(2ε²)`.
  have young2 : r * x - ε ^ 2 / 2 * x ^ 2 ≤ r ^ 2 / (2 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε ^ 2)]
    nlinarith [sq_nonneg (r - ε ^ 2 * x)]
  have hexp_arg : r * x ^ s - ε ^ 2 * x ^ 2
      ≤ r ^ 2 / (2 * ε ^ 2) - ε ^ 2 / 2 * x ^ 2 := by
    nlinarith [hrxs, young2]
  -- Step (3): `exp`-monotonicity peels off the Gaussian factor.
  have hexp_step : Real.exp (r * x ^ s - ε ^ 2 * x ^ 2)
      ≤ Real.exp (r ^ 2 / (2 * ε ^ 2)) * Real.exp (-(ε ^ 2 / 2 * x ^ 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hexp_arg])
  -- Step (4a): the scale `ε/√2` realizes `½ε²`.
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc : (0 : ℝ) < ε / Real.sqrt 2 := div_pos hε hsqrt2
  have hc2 : (ε / Real.sqrt 2) ^ 2 = ε ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb2 : (ε / Real.sqrt 2) ^ (2 : ℝ) = ε ^ 2 / 2 := by
    rw [Real.rpow_two, hc2]
  -- Step (4b): the `rpow` collapse `((ε/√2) ^ N)⁻¹ = (2/ε²) ^ (N/2)`.
  have hinv : ((ε / Real.sqrt 2) ^ N)⁻¹ = (2 / ε ^ 2) ^ ((N : ℝ) / 2) := by
    rw [← Real.rpow_natCast (ε / Real.sqrt 2) N, ← Real.rpow_neg hc.le,
      show -(N : ℝ) = (2 : ℝ) * (-((N : ℝ) / 2)) by ring,
      Real.rpow_mul hc.le, hb2,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ ε ^ 2 / 2),
      show (2 : ℝ) / ε ^ 2 = (ε ^ 2 / 2)⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity : (0 : ℝ) ≤ ε ^ 2 / 2)]
  -- Step (4c): the full constant identity `C_N · ((ε/√2) ^ N)⁻¹ = (N/(e ε²)) ^ (N/2)`.
  have hident : ((N : ℝ) / (2 * Real.exp 1)) ^ ((N : ℝ) / 2) * ((ε / Real.sqrt 2) ^ N)⁻¹
      = ((N : ℝ) / (Real.exp 1 * ε ^ 2)) ^ ((N : ℝ) / 2) := by
    rw [hinv, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  -- Step (4d): apply MR-1 at scale `ε/√2` and collapse the constant.
  have hM1 := pow_mul_exp_neg_sq_le N hc hx0.le
  rw [hc2, hident] at hM1
  -- Assemble (with the Step (5) slack factor `e ^ r ≥ 1`).
  calc x ^ N * Real.exp (r * x ^ s - ε ^ 2 * x ^ 2)
      ≤ x ^ N * (Real.exp (r ^ 2 / (2 * ε ^ 2)) * Real.exp (-(ε ^ 2 / 2 * x ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp_step (pow_nonneg hx0.le N)
    _ = Real.exp (r ^ 2 / (2 * ε ^ 2)) * (x ^ N * Real.exp (-(ε ^ 2 / 2 * x ^ 2))) := by
        ring
    _ ≤ Real.exp (r ^ 2 / (2 * ε ^ 2)) *
          ((N : ℝ) / (Real.exp 1 * ε ^ 2)) ^ ((N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hM1 (Real.exp_pos _).le
    _ ≤ Real.exp (r + r ^ 2 / (2 * ε ^ 2)) *
          ((N : ℝ) / (Real.exp 1 * ε ^ 2)) ^ ((N : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_right
        · exact Real.exp_le_exp.mpr (by linarith)
        · exact Real.rpow_nonneg (by positivity) _

/-! ## Additions for Phase-3 slice 4 — the `rpow` increment bound and the `√`-power identity

Phase-3 slice 4 items 4a.1 and 4a.2, re-homing the scalar layer (milestone **M001**) of
`TestProject/PDE/HarmonicAnalysis/MixedBracketGeometry.lean`.  That milestone had three
declarations; **two of them are now Mathlib** and are *not* re-declared here:

* the source's `rpow_add_le`, `(a + b) ^ s ≤ a ^ s + b ^ s` for `0 ≤ s ≤ 1`, is
  `Real.rpow_add_le_add_rpow` (`Mathlib/Analysis/MeanInequalitiesPow.lean`) with exactly the
  source's hypotheses — the source's docstring claim that this is "not in Mathlib" is stale;
* the source's `rpow_le_self_of_le_one`, `x ≤ x ^ y` for `0 ≤ x ≤ 1` and `y ≤ 1`, is
  `Real.self_le_rpow_of_le_one`.  ⚠️ Mathlib's *own* `Real.rpow_le_self_of_le_one` is the
  **opposite** statement (`x ^ z ≤ x` for `x ≤ 1`, `1 ≤ z`), so the near-homonym must not be
  cited for the source's lemma and no declaration here may carry that name;
* the source's `rpow_mono` is `Real.rpow_le_rpow` with the arguments permuted.

What survives is the increment form below, which loogle confirms has no Mathlib counterpart, plus
one unlabelled `√`/`rpow` helper the source inlines twice.  Both are bare-`Real` facts with no
Fourier or Cylinder content, which is why they live here rather than in the bracket-geometry
layer they were extracted from. -/

/-- **Phase-3 slice 4, item 4a.1** (source `rpow_sub_le`, milestone **M001**).  The increment of
`r ↦ r ^ s` for a *concave* exponent `0 ≤ s ≤ 1` is bounded by the power of the increment:

`a ^ s - b ^ s ≤ (a - b) ^ s`  for `0 ≤ b ≤ a`.

Real powers are `Real.rpow` throughout.  One step from `Real.rpow_add_le_add_rpow` applied to the
splitting `a = b + (a - b)`; the hypothesis `b ≤ a` is what makes the second summand nonnegative,
and `0 ≤ s ≤ 1` is what makes subadditivity available.  (This is the only survivor of the source's
M001 milestone — see the section docstring.) -/
theorem rpow_sub_rpow_le_rpow_sub {s a b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b)
    (hba : b ≤ a) : a ^ s - b ^ s ≤ (a - b) ^ s := by
  have h := Real.rpow_add_le_add_rpow hb (by linarith : (0 : ℝ) ≤ a - b) hs0 hs1
  rw [show b + (a - b) = a by ring] at h
  linarith

/-- **Phase-3 slice 4, item 4a.2** (unlabelled helper).  A real power of a square root is the
half-exponent power of the argument:

`√x ^ y = x ^ (y / 2)`  for `0 ≤ x`.

Both powers are `Real.rpow`.  Mathlib has `NNReal.sqrt_eq_rpow` and a CFC `sqrt_eq_rpow`, but no
`Real.sqrt_rpow`; the source inlines this identity twice, at `x = 2`, as `Real.sqrt_eq_rpow`
followed by `Real.rpow_mul`.  Stated at general `x` rather than specialized to `√2`, since nothing
in the proof uses the value.  Its use downstream is to rewrite `(√2) ^ σ` as `2 ^ (σ / 2)`, i.e. to
produce the source's constant `C_β = 2 ^ (β / 2)` in the source's own spelling. -/
theorem sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : Real.sqrt x ^ y = x ^ (y / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

/-! ## Strict subadditivity of `r ↦ r ^ s` when one summand dominates (P12 items 1–2)

Source: `IntakeTex/P12_density_reaction_kernel_pedantic.tex` §A.2, `lem:P12-strict-subadd`
(`eq:P12-strict-subadd`) and the coefficient `eq:P12-cstar`, in the LandauDamping repo.  Both
statements are pure one-dimensional `Real.rpow` analysis with no Landau-damping content, which is
why the P12 blueprint's decision gate **D3** (branch BASE) homes them here rather than in the
domain repo.

The point of `rpow_add_le_add_coeff_mul_rpow` is that ordinary subadditivity
`(A + B) ^ s ≤ A ^ s + B ^ s` (Mathlib's `Real.rpow_add_le_add_rpow`, coefficient `1`) is *not*
enough downstream: the coefficient must be **strictly below `1`**, and the gap `1 - s·2^(s-1)` is
what the consumer converts into an exponential gain.  The strictness is bought entirely by the
domination hypothesis `B ≤ A / 2`; at `s = 1` the coefficient degenerates to `1` and there is no
gain, which is exactly why `s < 1` appears.

* `rpow_add_le_add_coeff_mul_rpow` — the increment bound.  Mechanism: the mean-value step is
  already landed as `rpow_concave_tangent_bound` (`(A+B)^s - A^s ≤ s·A^(s-1)·B`); what remains is
  the algebraic step `A^(s-1)·B ≤ 2^(s-1)·B^s`, from antitonicity of `r ↦ r^(s-1)` at the negative
  exponent `s - 1` applied to `2B ≤ A`, followed by `B^(s-1)·B = B^s`.
* `strictSubaddCoeff_mem_Ioo` — the coefficient lies in `(0,1)`.  Mechanism: `2^(s-1) = 2^s / 2`
  and `2^s < 2^1` by strict monotonicity of `x ↦ 2^x`, so the coefficient is below `s < 1`; no
  derivative of `s ↦ s·2^(s-1)` is needed (the source's proof differentiates, this one does not).
-/

/-- **Strict subadditivity of `r ↦ r ^ s` when one summand dominates** (P12
`lem:P12-strict-subadd`, `eq:P12-strict-subadd`).  For a *concave, non-affine* exponent
`0 < s < 1` and reals `0 ≤ B ≤ A / 2` with `A > 0`,

`(A + B) ^ s ≤ A ^ s + (s · 2 ^ (s - 1)) · B ^ s`,

with a coefficient `s · 2 ^ (s - 1)` that is **strictly less than `1`**
(`strictSubaddCoeff_mem_Ioo`), unlike the coefficient `1` of plain subadditivity
(`Real.rpow_add_le_add_rpow`).  All powers are `Real.rpow`.

Proof: the case `B = 0` is `Real.zero_rpow`.  For `B > 0` the mean-value step is
`rpow_concave_tangent_bound`, giving `(A+B)^s - A^s ≤ s·A^(s-1)·B`; then `2B ≤ A` and the
antitonicity of `r ↦ r ^ (s - 1)` (exponent `s - 1 < 0`) give `A^(s-1) ≤ (2B)^(s-1)`, and
`(2B)^(s-1)·B = 2^(s-1)·B^(s-1)·B = 2^(s-1)·B^s`. -/
theorem rpow_add_le_add_coeff_mul_rpow {s A B : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hA : 0 < A) (hB0 : 0 ≤ B) (hBA : B ≤ A / 2) :
    (A + B) ^ s ≤ A ^ s + (s * (2 : ℝ) ^ (s - 1)) * B ^ s := by
  rcases eq_or_lt_of_le hB0 with hB | hBpos
  · -- Degenerate case `B = 0`: both sides collapse to `A ^ s`.
    rw [← hB, add_zero, Real.zero_rpow hs0.ne', mul_zero, add_zero]
  -- Main case `0 < B`.  Step 1: the landed mean-value/tangent bound.
  have htangent : (A + B) ^ s - A ^ s ≤ s * A ^ (s - 1) * B :=
    rpow_concave_tangent_bound hs0 hs1.le hA hB0
  -- Step 2: `2B ≤ A`, so antitonicity at the negative exponent `s - 1` bounds `A ^ (s-1)`.
  have h2B : 2 * B ≤ A := by linarith
  have h2Bpos : (0 : ℝ) < 2 * B := by linarith
  have hanti : A ^ (s - 1) ≤ (2 * B) ^ (s - 1) :=
    Real.rpow_le_rpow_of_nonpos h2Bpos h2B (by linarith)
  have hsplit : (2 * B) ^ (s - 1) = (2 : ℝ) ^ (s - 1) * B ^ (s - 1) :=
    Real.mul_rpow (by norm_num) hB0
  -- Step 3: `B ^ (s-1) · B = B ^ s` (this is where `0 < B` is used).
  have hcollapse : B ^ (s - 1) * B = B ^ s := by
    have h := Real.rpow_add hBpos (s - 1) 1
    rw [Real.rpow_one, show s - 1 + 1 = s by ring] at h
    exact h.symm
  -- Step 4: assemble the algebraic step `A^(s-1)·B ≤ 2^(s-1)·B^s`.
  have hkey : A ^ (s - 1) * B ≤ (2 : ℝ) ^ (s - 1) * B ^ s :=
    calc A ^ (s - 1) * B ≤ (2 * B) ^ (s - 1) * B := mul_le_mul_of_nonneg_right hanti hB0
      _ = (2 : ℝ) ^ (s - 1) * (B ^ (s - 1) * B) := by rw [hsplit]; ring
      _ = (2 : ℝ) ^ (s - 1) * B ^ s := by rw [hcollapse]
  have hfinal : s * A ^ (s - 1) * B ≤ (s * (2 : ℝ) ^ (s - 1)) * B ^ s :=
    calc s * A ^ (s - 1) * B = s * (A ^ (s - 1) * B) := by ring
      _ ≤ s * ((2 : ℝ) ^ (s - 1) * B ^ s) := mul_le_mul_of_nonneg_left hkey hs0.le
      _ = (s * (2 : ℝ) ^ (s - 1)) * B ^ s := by ring
  linarith

/-- **The strict-subadditivity coefficient lies in `(0,1)`** (P12 `eq:P12-cstar`).  For
`0 < s < 1` the coefficient `ϑ_s = s · 2 ^ (s - 1)` of `rpow_add_le_add_coeff_mul_rpow` satisfies
`0 < ϑ_s < 1`; equivalently the source's gain `c_⋆ = 1 - ϑ_s` is strictly positive.  The power is
`Real.rpow`.

This is the whole reason the increment bound above is worth stating: at `s = 1` the coefficient is
exactly `1` and the bound degenerates to plain subadditivity, which carries no gain.

Proof: positivity is `mul_pos` against `Real.rpow_pos_of_pos`.  For the upper bound,
`2 ^ (s - 1) = 2 ^ s / 2` and `2 ^ s < 2 ^ 1 = 2` by strict monotonicity of `x ↦ 2 ^ x` (base
`1 < 2`), so `s · 2 ^ (s - 1) < s · 2 / 2 = s < 1`.  No derivative of `s ↦ s · 2 ^ (s - 1)` is
needed, unlike the source's argument. -/
theorem strictSubaddCoeff_mem_Ioo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    s * (2 : ℝ) ^ (s - 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  have h2s : (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hlt : (2 : ℝ) ^ s < 2 := by
    have h := (Real.rpow_lt_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mpr hs1
    rwa [Real.rpow_one] at h
  refine Set.mem_Ioo.mpr ⟨mul_pos hs0 (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  have hmul : s * (2 : ℝ) ^ s < s * 2 := mul_lt_mul_of_pos_left hlt hs0
  rw [h2s, show s * ((2 : ℝ) ^ s / 2) = (s * (2 : ℝ) ^ s) / 2 by ring]
  linarith

end GevreyScalarInequalities
