import Coelestis.ChemicalEngineering.GraetzSeriesNusselt

/-!
# CE-10 · Hilbert–Schmidt bound for the Graetz eigenvalues: `∑ 1/qₖ² ≤ 1`

Theory. The radial Graetz eigenproblem `(r R')' = −q r (1 − r²) R`, regular at the axis,
`R(1) = 0`. Its inverse is the integral operator with the symmetric logarithmic kernel
`k(r,s) = −log max(r,s)` against the weight `w(s) = s (1 − s²)`. Each regular mode satisfies
`∫₀¹ w(s) k(r,s) R(s) ds = R(r) / q` (`graetz_mode_kernel_identity`, proved by integrating the
flux from the axis and integrating by parts; no Fubini is needed).

Hilbert–Schmidt argument. For fixed `r ∈ (0,1]`, Bessel's inequality in the weighted inner
product (`graetz_weighted_bessel`, proved from `0 ≤ ∫ w (g − ∑ aₖ eₖ)²` and orthogonality of
distinct modes) applied to `g = k(r,·)` gives `∑ R_q(r)² / (q² ‖R_q‖²) ≤ ∫ w k(r,·)² ≤ 4`,
using `log² m ≤ 4/m` on `(0,1]`. Integrating against `w(r)` gives, for every finite set of
distinct Graetz eigenvalues, `∑ 1/q² ≤ 1` (`graetz_inv_sq_sum_le`).

Consequences. For any injective family of eigenvalues `∑ 1/qᵢ²` converges and `∑ e^{−qᵢ z}`
converges for every `z > 0`; there are at most `Q²` eigenvalues not exceeding `Q`, so the
eigenvalues have no finite accumulation point and the eigenvalues below any bound form a
finite set; each normalized mode satisfies `R_q(r)² ≤ 4 q² ‖R_q‖²` on `(0,1]`.

Setting and assumptions: eigenvalues are the zeros of the wall value `Y(1; q)` of the CE-16
series, with profiles `graetzMode q`. No hypothesis beyond the eigenvalue equation.

Not covered: completeness of the modes (the Hilbert–Schmidt identity with equality), existence
of infinitely many eigenvalues, the bounds on the slopes outside `[0,1]` that the majorants of
CE-10.6/CE-10.8 also require, and Sturm oscillation (zero counting).

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.ChemicalEngineering

/-- Logarithmic Green kernel `k(r,s) = −log max(r,s)` of the radial Graetz operator. -/
noncomputable def graetzLogKernel (r s : ℝ) : ℝ := -Real.log (max r s)

theorem graetzLogKernel_continuous {r : ℝ} (hr : 0 < r) : Continuous (graetzLogKernel r) := by
  unfold graetzLogKernel
  exact ((continuous_const.max continuous_id).log
    (fun s => (lt_max_of_lt_left hr).ne')).neg

private theorem graetzRadialWeight_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ graetzRadialWeight r := by
  unfold graetzRadialWeight
  exact mul_nonneg hr.1 (by nlinarith [hr.1, hr.2])

private theorem graetz_ii {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

/-- **Weighted Bessel inequality** for a finite family of weighted-orthogonal continuous
functions on `[0,1]`. -/
theorem graetz_weighted_bessel (g : ℝ → ℝ) (F : Finset ℝ) (e : ℝ → ℝ → ℝ)
    (hg : Continuous g) (he : ∀ k ∈ F, Continuous (e k))
    (hOrth : ∀ k ∈ F, ∀ j ∈ F, k ≠ j →
      (∫ r in (0 : ℝ)..1, graetzRadialWeight r * e k r * e j r) = 0)
    (hN : ∀ k ∈ F, 0 < ∫ r in (0 : ℝ)..1, graetzRadialWeight r * e k r * e k r) :
    ∑ k ∈ F, (∫ r in (0 : ℝ)..1, graetzRadialWeight r * g r * e k r) ^ 2 /
        (∫ r in (0 : ℝ)..1, graetzRadialWeight r * e k r * e k r) ≤
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * g r * g r := by
  classical
  have hw := graetzRadialWeight_continuous
  set P : ℝ → ℝ := fun k => ∫ r in (0 : ℝ)..1, graetzRadialWeight r * g r * e k r with hP
  set N : ℝ → ℝ := fun k => ∫ r in (0 : ℝ)..1, graetzRadialWeight r * e k r * e k r with hNdef
  set a : ℝ → ℝ := fun k => P k / N k with ha
  -- extend continuity of the family to all indices by a harmless default
  set e' : ℝ → ℝ → ℝ := fun k => if k ∈ F then e k else fun _ => 0 with he'
  have he'c : ∀ k, Continuous (e' k) := by
    intro k; by_cases hk : k ∈ F
    · simp only [he', hk, ↓reduceIte]; exact he k hk
    · simp only [he', hk, ↓reduceIte]; exact continuous_const
  have he'eq : ∀ k ∈ F, e' k = e k := fun k hk => by simp [he', hk]
  have hsum_eq : ∀ r, ∑ k ∈ F, a k * e k r = ∑ k ∈ F, a k * e' k r :=
    fun r => Finset.sum_congr rfl fun k hk => by rw [he'eq k hk]
  set S : ℝ → ℝ := fun r => ∑ k ∈ F, a k * e' k r with hS
  have hSc : Continuous S := continuous_finsetSum _ fun k _ => continuous_const.mul (he'c k)
  -- nonnegativity of the residual
  have hres : 0 ≤ ∫ r in (0 : ℝ)..1, graetzRadialWeight r * (g r - S r) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun r hr =>
      mul_nonneg (graetzRadialWeight_nonneg hr) (sq_nonneg _)
  have hpt : ∀ r, graetzRadialWeight r * (g r - S r) ^ 2 =
      graetzRadialWeight r * g r * g r - 2 * ∑ k ∈ F, a k * (graetzRadialWeight r * g r * e' k r)
        + ∑ k ∈ F, ∑ j ∈ F, a k * a j * (graetzRadialWeight r * e' k r * e' j r) := by
    intro r
    have h1 : graetzRadialWeight r * g r * S r =
        ∑ k ∈ F, a k * (graetzRadialWeight r * g r * e' k r) := by
      simp only [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : graetzRadialWeight r * (S r * S r) =
        ∑ k ∈ F, ∑ j ∈ F, a k * a j * (graetzRadialWeight r * e' k r * e' j r) := by
      simp only [hS]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    calc graetzRadialWeight r * (g r - S r) ^ 2
        = graetzRadialWeight r * g r * g r - 2 * (graetzRadialWeight r * g r * S r)
          + graetzRadialWeight r * (S r * S r) := by ring
      _ = _ := by rw [h1, h2]
  have hint1 : ∀ k, IntervalIntegrable
      (fun r => a k * (graetzRadialWeight r * g r * e' k r)) volume 0 1 :=
    fun k => graetz_ii (continuous_const.mul ((hw.mul hg).mul (he'c k))) 0 1
  have hint2 : ∀ k j, IntervalIntegrable
      (fun r => a k * a j * (graetzRadialWeight r * e' k r * e' j r)) volume 0 1 :=
    fun k j => graetz_ii (continuous_const.mul ((hw.mul (he'c k)).mul (he'c j))) 0 1
  have hI : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (g r - S r) ^ 2) =
      (∫ r in (0 : ℝ)..1, graetzRadialWeight r * g r * g r)
        - 2 * ∑ k ∈ F, a k * P k + ∑ k ∈ F, ∑ j ∈ F, a k * a j *
          (∫ r in (0 : ℝ)..1, graetzRadialWeight r * e' k r * e' j r) := by
    simp_rw [hpt]
    have hA : IntervalIntegrable (fun r => graetzRadialWeight r * g r * g r) volume 0 1 :=
      graetz_ii ((hw.mul hg).mul hg) 0 1
    have hB : IntervalIntegrable (fun r => 2 * ∑ k ∈ F, a k *
        (graetzRadialWeight r * g r * e' k r)) volume 0 1 :=
      graetz_ii (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((hw.mul hg).mul (he'c k)))) 0 1
    have hC : IntervalIntegrable (fun r => ∑ k ∈ F, ∑ j ∈ F, a k * a j *
        (graetzRadialWeight r * e' k r * e' j r)) volume 0 1 :=
      graetz_ii (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((hw.mul (he'c k)).mul (he'c j))) 0 1
    rw [intervalIntegral.integral_add (hA.sub hB) hC, intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun k _ => hint1 k)]
    congr 1
    · congr 2
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [intervalIntegral.integral_const_mul, hP]
      simp only
      rw [he'eq k hk]
    · rw [intervalIntegral.integral_finsetSum (fun k _ => ?_)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_finsetSum (fun j _ => hint2 k j)]
        exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      · exact graetz_ii (continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((hw.mul (he'c k)).mul (he'c j))) 0 1
  have hdouble : ∑ k ∈ F, ∑ j ∈ F, a k * a j *
      (∫ r in (0 : ℝ)..1, graetzRadialWeight r * e' k r * e' j r) =
      ∑ k ∈ F, a k * P k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single k]
    · rw [he'eq k hk]
      have hNk : N k ≠ 0 := (hN k hk).ne'
      change P k / N k * (P k / N k) * N k = P k / N k * P k
      field_simp
    · intro j hj hjk
      rw [he'eq k hk, he'eq j hj, hOrth k hk j hj (Ne.symm hjk), mul_zero]
    · intro hk'; exact absurd hk hk'
  have hX : ∑ k ∈ F, a k * P k = ∑ k ∈ F, P k ^ 2 / N k :=
    Finset.sum_congr rfl fun k _ => by rw [ha]; simp only; ring
  rw [hI, hdouble, hX] at hres
  show ∑ k ∈ F, P k ^ 2 / N k ≤ _
  linarith

private theorem graetz_log_sq_le {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    Real.log m ^ 2 ≤ 4 / m := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hlog : Real.log m = 2 * Real.log (Real.sqrt m) := by
    rw [Real.log_sqrt hm.le]; ring
  have h1 := Real.one_sub_inv_le_log_of_pos hs
  have hle0 : Real.log m ≤ 0 := Real.log_nonpos hm.le hm1
  have hlow : -(2 / Real.sqrt m) ≤ Real.log m := by
    rw [hlog]
    have : 0 < (Real.sqrt m)⁻¹ := inv_pos.2 hs
    have e : 2 / Real.sqrt m = 2 * (Real.sqrt m)⁻¹ := by ring
    rw [e]; linarith
  have hsq : Real.log m ^ 2 ≤ (2 / Real.sqrt m) ^ 2 := by
    exact sq_le_sq' hlow (by linarith [div_pos (two_pos (α := ℝ)) hs])
  calc Real.log m ^ 2 ≤ (2 / Real.sqrt m) ^ 2 := hsq
    _ = 4 / m := by rw [div_pow, Real.sq_sqrt hm.le]; norm_num

/-- **Kernel identity.** A regular Graetz mode is reproduced by the logarithmic Green kernel:
`∫₀¹ w(s) k(r,s) R(s) ds = R(r) / q` for `0 < r ≤ 1`. -/
theorem graetz_mode_kernel_identity (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzLogKernel r s * graetzMode q s) =
      graetzMode q r / q := by
  have hq : 0 < q := by linarith [graetz_series_eigenvalue_gt q hWall]
  have hw := graetzRadialWeight_continuous
  have hR := graetzMode_continuous q
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, graetzRadialWeight s * graetzMode q s with hA
  have hwR : Continuous fun s => graetzRadialWeight s * graetzMode q s := hw.mul hR
  have hAd : ∀ t, HasDerivAt A (graetzRadialWeight t * graetzMode q t) t :=
    fun t => (hwR.integral_hasStrictDerivAt 0 t).hasDerivAt
  -- flux from the axis
  have hflux : ∀ t, graetzModeFlux q t = -q * A t := by
    intro t
    have hc : Continuous fun s => -q * (s * (1 - s ^ 2)) * graetzMode q s :=
      (continuous_const.mul (by fun_prop : Continuous fun s : ℝ => s * (1 - s ^ 2))).mul hR
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => graetzModeFlux_hasDerivAt q s)
      (hc.intervalIntegrable 0 t)
    rw [graetzModeFlux_zero, sub_zero] at h
    rw [← h, hA, ← intervalIntegral.integral_const_mul]
    congr 1; ext s; unfold graetzRadialWeight; ring
  -- the profile from the wall
  have hRr : graetzMode q r = q * ∫ t in r..1, A t / t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => graetzMode_hasDerivAt q t)
      ((graetzModeSlope_continuous q).intervalIntegrable r 1)
    rw [graetzMode_one, hWall] at h
    have hcongr : (∫ t in r..1, graetzModeSlope q t) = ∫ t in r..1, -q * (A t / t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hr.2] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hr.1 ht.1).ne'
      have e : graetzModeSlope q t = graetzModeFlux q t / t := by
        rw [graetzModeFlux_eq]; field_simp
      rw [e, hflux]; ring
    rw [hcongr, intervalIntegral.integral_const_mul] at h
    linarith
  -- split the kernel integral at `r`
  have hk := graetzLogKernel_continuous hr.1
  have hfull : Continuous fun s => graetzRadialWeight s * graetzLogKernel r s * graetzMode q s :=
    (hw.mul hk).mul hR
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := r) (hfull.intervalIntegrable _ _)
    (hfull.intervalIntegrable _ _)]
  have hleft : (∫ s in (0 : ℝ)..r, graetzRadialWeight s * graetzLogKernel r s * graetzMode q s)
      = -Real.log r * A r := by
    rw [hA, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.1.le] at hs
    simp only [graetzLogKernel, max_eq_left hs.2]; ring
  have hright : (∫ s in r..1, graetzRadialWeight s * graetzLogKernel r s * graetzMode q s)
      = ∫ s in r..1, -Real.log s * (graetzRadialWeight s * graetzMode q s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.2] at hs
    simp only [graetzLogKernel, max_eq_right hs.1]; ring
  -- integration by parts on `[r,1]`
  have hpos : ∀ s ∈ uIcc r 1, 0 < s := fun s hs => by
    rw [uIcc_of_le hr.2] at hs; exact lt_of_lt_of_le hr.1 hs.1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := r) (b := 1)
    (u := fun s => -Real.log s) (v := A) (u' := fun s => -s⁻¹)
    (v' := fun s => graetzRadialWeight s * graetzMode q s)
    (fun s hs => (Real.continuousAt_log (hpos s hs).ne').neg.continuousWithinAt)
    (fun s _ => (hAd s).continuousAt.continuousWithinAt)
    (fun s hs => by
      have hs' : s ∈ Ioo r 1 := by simpa [min_eq_left hr.2, max_eq_right hr.2] using hs
      exact (Real.hasDerivAt_log (lt_trans hr.1 hs'.1).ne').neg)
    (fun s _ => hAd s)
    (ContinuousOn.intervalIntegrable fun s hs =>
      (continuousAt_inv₀ (hpos s hs).ne').neg.continuousWithinAt)
    (hwR.intervalIntegrable _ _)
  have hAt : (∫ s in r..1, -s⁻¹ * A s) = -∫ t in r..1, A t / t := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [hleft, hright, hibp, hAt, Real.log_one, neg_zero, zero_mul, hRr]
  field_simp
  ring

/-- Pointwise Bessel bound: for a finite set of distinct eigenvalues and `0 < r ≤ 1`,
`∑ R_q(r)² / (q² ‖R_q‖²) ≤ 4`. -/
theorem graetz_pointwise_bessel (F : Finset ℝ) (hF : ∀ q ∈ F, graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∑ q ∈ F, graetzMode q r ^ 2 /
        (q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) ≤ 4 := by
  have hB := graetz_weighted_bessel (graetzLogKernel r) F graetzMode
    (graetzLogKernel_continuous hr.1) (fun q _ => graetzMode_continuous q)
    (fun k hk j hj hkj => graetz_mode_orthogonal k j (hF k hk) (hF j hj) hkj)
    (fun k _ => by simpa [sq, mul_assoc] using graetz_mode_norm_pos k)
  have hgg : (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzLogKernel r s *
      graetzLogKernel r s) ≤ 4 := by
    have hk := graetzLogKernel_continuous hr.1
    calc (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzLogKernel r s * graetzLogKernel r s)
        ≤ ∫ s in (0 : ℝ)..1, (4 : ℝ) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
            (((graetzRadialWeight_continuous.mul hk).mul hk).intervalIntegrable _ _)
            intervalIntegrable_const fun s hs => ?_
          have hm : 0 < max r s := lt_max_of_lt_left hr.1
          have hm1 : max r s ≤ 1 := max_le hr.2 hs.2.le
          have hsm : s ≤ max r s := le_max_right r s
          have hlog := graetz_log_sq_le hm hm1
          have hw0 : 0 ≤ graetzRadialWeight s := graetzRadialWeight_nonneg ⟨hs.1.le, hs.2.le⟩
          have hws : graetzRadialWeight s ≤ max r s := by
            unfold graetzRadialWeight; nlinarith [hs.1, hs.2]
          have e : graetzRadialWeight s * graetzLogKernel r s * graetzLogKernel r s =
              graetzRadialWeight s * Real.log (max r s) ^ 2 := by
            unfold graetzLogKernel; ring
          rw [e]
          calc graetzRadialWeight s * Real.log (max r s) ^ 2
              ≤ max r s * (4 / max r s) := mul_le_mul hws hlog (sq_nonneg _) hm.le
            _ = 4 := by field_simp
      _ = 4 := by simp
  have hterm : ∀ q ∈ F, (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzLogKernel r s *
      graetzMode q s) ^ 2 / (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s *
        graetzMode q s) = graetzMode q r ^ 2 /
        (q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) := by
    intro q hq
    have hq0 : q ≠ 0 := by linarith [graetz_series_eigenvalue_gt q (hF q hq)]
    rw [graetz_mode_kernel_identity q (hF q hq) hr]
    have e : (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s * graetzMode q s) =
        ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 := by
      congr 1; ext s; ring
    rw [e, div_pow]
    field_simp
  rw [← Finset.sum_congr rfl hterm]
  linarith

/-- **Hilbert–Schmidt bound.** For every finite set of distinct Graetz eigenvalues,
`∑ 1/q² ≤ 1`. -/
theorem graetz_inv_sq_sum_le (F : Finset ℝ) (hF : ∀ q ∈ F, graetzSeries q 1 = 0) :
    ∑ q ∈ F, (q ^ 2)⁻¹ ≤ 1 := by
  have hw := graetzRadialWeight_continuous
  set N : ℝ → ℝ := fun q => ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2
    with hN
  set Φ : ℝ → ℝ := fun r => ∑ q ∈ F, graetzMode q r ^ 2 / (q ^ 2 * N q) with hΦ
  have hΦc : Continuous Φ := continuous_finsetSum _ fun q _ =>
    ((graetzMode_continuous q).pow 2).div_const _
  have hmono : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * Φ r) ≤
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * 4 :=
    intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((hw.mul hΦc).intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _) fun r hr =>
        mul_le_mul_of_nonneg_left (graetz_pointwise_bessel F hF ⟨hr.1, hr.2.le⟩)
          (graetzRadialWeight_nonneg ⟨hr.1.le, hr.2.le⟩)
  have hW : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * 4) = 1 := by
    rw [intervalIntegral.integral_mul_const]
    unfold graetzRadialWeight
    have : (∫ r in (0 : ℝ)..1, r * (1 - r ^ 2)) = 1 / 4 := by
      have e : (fun r : ℝ => r * (1 - r ^ 2)) = fun r => r - r ^ 3 := by ext r; ring
      rw [e, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        ((continuous_pow 3).intervalIntegrable _ _), integral_id, integral_pow]
      norm_num
    rw [this]; norm_num
  have hL : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * Φ r) = ∑ q ∈ F, (q ^ 2)⁻¹ := by
    have hpt : ∀ r, graetzRadialWeight r * Φ r =
        ∑ q ∈ F, (q ^ 2 * N q)⁻¹ * (graetzRadialWeight r * graetzMode q r ^ 2) := by
      intro r; simp only [hΦ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [div_eq_mul_inv]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum
      (f := fun q r => (q ^ 2 * N q)⁻¹ * (graetzRadialWeight r * graetzMode q r ^ 2)) (fun q _ => ((continuous_const.mul
      (hw.mul ((graetzMode_continuous q).pow 2))).intervalIntegrable _ _))]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [intervalIntegral.integral_const_mul]
    change (q ^ 2 * N q)⁻¹ * N q = (q ^ 2)⁻¹
    have hq0 : q ≠ 0 := by linarith [graetz_series_eigenvalue_gt q (hF q hq)]
    have hN0 : N q ≠ 0 := (graetz_mode_norm_pos q).ne'
    field_simp
  have h := hmono
  rw [hL, hW] at h
  exact h

/-- Distinct Graetz eigenvalues are square-summably sparse: `∑ 1/qᵢ²` converges. -/
theorem graetz_eigenvalue_summable_inv_sq {ι : Type*} (q : ι → ℝ) (hInj : Function.Injective q)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) : Summable fun i => (q i ^ 2)⁻¹ := by
  classical
  refine summable_of_sum_le (c := 1) (fun i => inv_nonneg.2 (sq_nonneg _)) fun u => ?_
  rw [← Finset.sum_image (f := fun x : ℝ => (x ^ 2)⁻¹) (fun x _ y _ h => hInj h)]
  exact graetz_inv_sq_sum_le _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hWall i

/-- At most `Q²` Graetz eigenvalues do not exceed `Q`. -/
theorem graetz_eigenvalue_count_le (Q : ℝ) (F : Finset ℝ)
    (hF : ∀ q ∈ F, graetzSeries q 1 = 0 ∧ q ≤ Q) : (F.card : ℝ) ≤ Q ^ 2 := by
  rcases F.eq_empty_or_nonempty with hE | ⟨q₀, hq₀⟩
  · simp [hE]; positivity
  have hQ : 0 < Q := lt_of_lt_of_le (by linarith [graetz_series_eigenvalue_gt q₀ (hF q₀ hq₀).1])
    (hF q₀ hq₀).2
  have hsum := graetz_inv_sq_sum_le F fun q hq => (hF q hq).1
  have hle : ∑ q ∈ F, (Q ^ 2)⁻¹ ≤ ∑ q ∈ F, (q ^ 2)⁻¹ := Finset.sum_le_sum fun q hq => by
    have hqp : 0 < q := by linarith [graetz_series_eigenvalue_gt q (hF q hq).1]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hqp.le (hF q hq).2 2)
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have h := le_trans hle hsum
  have hQ2 : 0 < Q ^ 2 := by positivity
  rw [mul_inv_le_iff₀ hQ2] at h
  linarith

/-- The Graetz eigenvalues not exceeding any bound form a finite set. -/
theorem graetz_eigenvalues_le_finite (Q : ℝ) :
    {q : ℝ | graetzSeries q 1 = 0 ∧ q ≤ Q}.Finite := by
  by_contra hInf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hInf (⌈Q ^ 2⌉₊ + 1)
  have h := graetz_eigenvalue_count_le Q t fun q hq => ht hq
  rw [hcard] at h
  push_cast at h
  linarith [Nat.le_ceil (Q ^ 2)]

/-- For `z > 0` the exponentials `e^{−qᵢ z}` of distinct eigenvalues are summable. -/
theorem graetz_eigenvalue_exp_summable {ι : Type*} (q : ι → ℝ) (hInj : Function.Injective q)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) {z : ℝ} (hz : 0 < z) :
    Summable fun i => Real.exp (-(q i * z)) := by
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i => ?_)
    ((graetz_eigenvalue_summable_inv_sq q hInj hWall).mul_left (2 / z ^ 2))
  have hq : 0 < q i := by linarith [graetz_series_eigenvalue_gt (q i) (hWall i)]
  have hx : 0 < q i * z := mul_pos hq hz
  have hexp := Real.quadratic_le_exp_of_nonneg hx.le
  have hE : (q i * z) ^ 2 / 2 ≤ Real.exp (q i * z) := by nlinarith
  rw [Real.exp_neg]
  have hpos : 0 < (q i * z) ^ 2 := by positivity
  calc (Real.exp (q i * z))⁻¹ ≤ ((q i * z) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hE
    _ = 2 / z ^ 2 * (q i ^ 2)⁻¹ := by field_simp

/-- Sup bound of a mode by its weighted norm: `R_q(r)² ≤ 4 q² ‖R_q‖²` on `(0,1]`. -/
theorem graetz_mode_sq_le (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    graetzMode q r ^ 2 ≤
      4 * q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 := by
  have h := graetz_pointwise_bessel {q} (by simpa using hWall) hr
  rw [Finset.sum_singleton] at h
  have hq0 : q ≠ 0 := by linarith [graetz_series_eigenvalue_gt q hWall]
  have hD : 0 < q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 :=
    mul_pos (by positivity) (graetz_mode_norm_pos q)
  rw [div_le_iff₀ hD] at h
  linarith

end Coelestis.ChemicalEngineering
