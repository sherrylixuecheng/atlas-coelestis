import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.LeftRight
import Coelestis.Microstructure.ParabolicGrainGrowth

/-!
# Hillert's self-similar grain-size distribution in three dimensions (MK-07 extension)

**Theory.** Hillert's mean-field model of normal grain growth: a grain of radius `R` in a
polycrystal whose critical radius is `R_cr(t)` grows at

  `dR/dt = α M γ (1 / R_cr − 1 / R)`,

with mobility `M > 0`, boundary energy `γ > 0` and a geometric constant `α > 0`. Grains larger than
`R_cr` grow, smaller ones shrink. In the self-similar regime `R_cr² − R_cr,0² = α M γ t / 2`, which
is the MK-07 parabolic law `parabolicRadius (α / 4) M γ R_cr,0`. In the reduced size `u = R / R_cr`
and the logarithmic time `τ = ln R_cr` each grain drifts with

  `du/dτ = v(u) = 4 (1 − 1/u) − u = −(2 − u)² / u`   (`hillertVelocity`).

For a general growth rate `d(R_cr²)/dt = c` the drift is `k (1 − 1/u) − u` with `k = 2 α M γ / c`.
Hillert's selection requires that no grain moves through the largest size: `k (1 − 1/u) − u ≤ 0` for
all `u > 0` with a zero somewhere. Then `k = 4` and the zero is the double root `u = 2`, so the size
distribution is supported in `0 < u < 2`.

**Three dimensions.** With `f(R, t) dR = N(t) P(R / R_cr) dR / R_cr` the continuity equation
`∂f/∂t + ∂(Ṙ f)/∂R = 0` and conservation of the total grain volume `N R_cr³ = const` reduce, for a
stationary `P`, to `d(v P)/du = 3 P`. Its solution on `(0, 2)` with total weight one is

  `P(u) = 24 e³ u (2 − u)⁻⁵ exp(−6 / (2 − u))`   (`hillertDensity`),

the case `β = 3` of `β (2e)^β u (2 − u)^(−(2+β)) exp(−2β / (2 − u))`. This reduction is model
input, stated in words here; the file proves the reduced equations themselves.

**Statements.**
1. *Reduced drift* (`hillertVelocity_eq`, `hillertVelocity_neg`, `hillertVelocity_two`):
   `v(u) = −(2 − u)² / u` for `u ≠ 0`, `v < 0` for `0 < u ≠ 2`, `v(2) = 0`.
2. *Selection* (`hillert_selection`): for `k > 0`, `k (1 − 1/u) − u ≤ 0` for all `u > 0` with
   a zero at some `u > 0` iff `k = 4`.
3. *Critical radius and reduced trajectories* (`hillertCriticalRadius_sq`, `hillert_reduced_drift`):
   with `R_cr = parabolicRadius (α / 4) M γ R_cr,0` (MK-07), `R_cr² − R_cr,0² = α M γ t / 2`, and every
   grain obeying the growth law has `d(R / R_cr)/dt = α M γ / (4 R_cr²) · v(R / R_cr)`.
4. *Stationary continuity equation* (`hillert_continuity`): `d(v P)/du = 3 P` on `(0, 2)`;
   the flux is `v P = 3 (F − 1)` (`hillertVelocity_mul_density`) with the distribution function
   `F(u) = 1 − 8 e³ (2 − u)⁻³ exp(−6 / (2 − u))` (`hillertCDF`, `F' = P`).
5. *Distribution* (`hillertDensity_pos`, `hillertDensity_tendsto_two`, `hillertCDF_zero`,
   `hillertCDF_tendsto_two`, `hillertDensity_integral_eq_cdf`, `hillertDensity_integral`):
   `P > 0` on `(0, 2)`, `P(u) → 0` as `u → 2⁻`, `∫₀ᵘ P = F(u)` for `0 ≤ u < 2`, and `∫₀² P = 1`.
6. *Mean size* (`hillertDensity_mean`): `∫₀² u P = 8/9`, i.e. the mean radius is `8/9` of the
   critical radius. The mean reduced size is not `1` in three dimensions (it is `1` in two).
7. *Second moment and variance* (`hillertDensity_second_moment`, `hillertDensity_variance`):
   `∫₀² u² P = 8/9`, equal to the mean, so `R_cr = ⟨R²⟩ / ⟨R⟩` (the volume-conservation
   condition); the variance of `u` is `8/81`.

**Proof sketch.** With `y = (2 − u)⁻¹`, `dy/du = y²` and `u = 2 − 1/y`; every function here is a
polynomial in `y` times `exp(−6 y)`, so the derivatives are checked by `linear_combination` against
`y (2 − u) = 1`. The integrals use the fundamental theorem of calculus with the antiderivatives
`F`, `−e³ (16 y³ − 8 y² + 4 y/3 + 2/9) exp(−6 y)` and
`−e³ (32 y³ − 32 y² + 40 y/3 − 16/9) exp(−6 y)`; the limits at `u → 2⁻` reduce to
`yⁿ exp(−6 y) → 0` as `y → ∞`. Integrability of `P` follows because it is the nonnegative derivative
of the continuous `F` on `[0, 2]`. The reduced drift is the quotient rule with MK-07.3.

**Not covered.** The derivation of the stationary equation from the continuity equation, the
self-similar ansatz and volume conservation (stated above in words); the derivation of the growth
law, of `α` and of `R_cr` from the boundary network; uniqueness of the stationary solution among
non-negative densities; the stability of the self-similar state and convergence of arbitrary
initial distributions; the two-dimensional Hillert distribution (`β = 2`); moments above the second;
comparison with measured or simulated grain-size distributions; the LSW distribution (MK-10).

Sources to be checked: Hillert (1965), Acta Metallurgica, on the theory of normal and abnormal
grain growth.

Catalogue id: MK-53 (extension of MK-07). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Real Set Filter Topology MeasureTheory

/-- Hillert's reduced drift in three dimensions, `v(u) = 4 (1 − 1/u) − u` for the reduced size
`u = R / R_cr` and the time `τ = ln R_cr`. -/
noncomputable def hillertVelocity (u : ℝ) : ℝ := 4 * (1 - 1 / u) - u

/-- The three-dimensional Hillert distribution `P(u) = 24 e³ u (2 − u)⁻⁵ exp(−6 / (2 − u))`,
meant on `0 < u < 2`. -/
noncomputable def hillertDensity (u : ℝ) : ℝ :=
  24 * exp 3 * u * (2 - u)⁻¹ ^ 5 * exp (-6 * (2 - u)⁻¹)

/-- The distribution function of the Hillert distribution,
`F(u) = 1 − 8 e³ (2 − u)⁻³ exp(−6 / (2 − u))`, meant on `0 ≤ u ≤ 2`. -/
noncomputable def hillertCDF (u : ℝ) : ℝ :=
  1 - 8 * exp 3 * (2 - u)⁻¹ ^ 3 * exp (-6 * (2 - u)⁻¹)

/-- Antiderivative of `u P(u)`, `−e³ (16 y³ − 8 y² + 4 y / 3 + 2/9) exp(−6 y)` with
`y = (2 − u)⁻¹`. -/
private noncomputable def hillertMeanPrimitive (u : ℝ) : ℝ :=
  -exp 3 * (16 * (2 - u)⁻¹ ^ 3 - 8 * (2 - u)⁻¹ ^ 2 + 4 / 3 * (2 - u)⁻¹ + 2 / 9) *
    exp (-6 * (2 - u)⁻¹)

/-- Antiderivative of `u² P(u)`, `−e³ (32 y³ − 32 y² + 40 y / 3 − 16/9) exp(−6 y)` with
`y = (2 − u)⁻¹`. -/
private noncomputable def hillertSecondPrimitive (u : ℝ) : ℝ :=
  -exp 3 * (32 * (2 - u)⁻¹ ^ 3 - 32 * (2 - u)⁻¹ ^ 2 + 40 / 3 * (2 - u)⁻¹ - 16 / 9) *
    exp (-6 * (2 - u)⁻¹)

/-! ### The reduced drift and Hillert's selection -/

/-- **Reduced drift.** `v(u) = −(2 − u)² / u` for `u ≠ 0`. -/
theorem hillertVelocity_eq {u : ℝ} (hu : u ≠ 0) : hillertVelocity u = -(2 - u) ^ 2 / u := by
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  unfold hillertVelocity
  rw [one_div, div_eq_mul_inv]
  linear_combination (u - 4) * hinv

/-- **The largest size is a fixed point.** `v(2) = 0`. -/
theorem hillertVelocity_two : hillertVelocity 2 = 0 := by
  unfold hillertVelocity; norm_num

/-- **All other grains fall behind.** `v(u) < 0` for `0 < u` and `u ≠ 2`. -/
theorem hillertVelocity_neg {u : ℝ} (hu0 : 0 < u) (hu2 : u ≠ 2) : hillertVelocity u < 0 := by
  rw [hillertVelocity_eq hu0.ne']
  have hne : 2 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu2)
  have hsq : 0 < (2 - u) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hsq) hu0

/-- **Hillert's selection.** For `k > 0` the drift `k (1 − 1/u) − u` is nowhere positive on
`u > 0` and vanishes somewhere there exactly when `k = 4`. -/
theorem hillert_selection {k : ℝ} (hk : 0 < k) :
    ((∀ u : ℝ, 0 < u → k * (1 - 1 / u) - u ≤ 0) ∧
        ∃ u : ℝ, 0 < u ∧ k * (1 - 1 / u) - u = 0) ↔ k = 4 := by
  constructor
  · rintro ⟨hle, u₀, hu₀, hzero⟩
    have hhalf : 0 < k / 2 := by positivity
    have hinv' : k / 2 * (k / 2)⁻¹ = 1 := mul_inv_cancel₀ hhalf.ne'
    have hval : k * (1 - 1 / (k / 2)) - k / 2 = k / 2 - 2 := by
      rw [one_div]; linear_combination (-2 : ℝ) * hinv'
    have hk4 : k ≤ 4 := by
      have := hle (k / 2) hhalf
      rw [hval] at this
      linarith
    have hinv : u₀ * u₀⁻¹ = 1 := mul_inv_cancel₀ hu₀.ne'
    rw [one_div] at hzero
    have h2 : k * u₀ - k - u₀ ^ 2 = 0 := by linear_combination u₀ * hzero + k * hinv
    have h1 : 1 < u₀ := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hcon), pow_pos hu₀ 2]
    have h4k : 4 ≤ k := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h1), sq_nonneg (u₀ - 2)]
    exact le_antisymm hk4 h4k
  · rintro rfl
    refine ⟨fun u hu => ?_, 2, by norm_num, by norm_num⟩
    show hillertVelocity u ≤ 0
    rw [hillertVelocity_eq hu.ne']
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hu.le

/-! ### Reduced trajectories (reusing MK-07) -/

/-- **Self-similar critical radius.** `R_cr = parabolicRadius (α / 4) M γ R_cr,0` obeys
`R_cr² − R_cr,0² = α M γ t / 2`. -/
theorem hillertCriticalRadius_sq {α M γ Rc₀ t : ℝ} (hα : 0 < α) (hM : 0 < M) (hγ : 0 < γ)
    (hRc₀ : 0 < Rc₀) (ht : 0 ≤ t) :
    parabolicRadius (α / 4) M γ Rc₀ t ^ 2 - Rc₀ ^ 2 = α * M * γ * t / 2 := by
  have hα4 : 0 < α / 4 := by positivity
  rw [parabolicRadius_sq_sub hα4 hM hγ hRc₀ ht]
  ring

/-- **Reduced drift of a grain.** If `R` obeys Hillert's growth law
`dR/dt = α M γ (1 / R_cr − 1 / R)` at time `t ≥ 0` with `R(t) > 0`, where
`R_cr = parabolicRadius (α / 4) M γ R_cr,0`, then `u = R / R_cr` obeys
`du/dt = α M γ / (4 R_cr²) · v(u)`. -/
theorem hillert_reduced_drift {α M γ Rc₀ t : ℝ} (R : ℝ → ℝ) (hα : 0 < α) (hM : 0 < M)
    (hγ : 0 < γ) (hRc₀ : 0 < Rc₀) (ht : 0 ≤ t) (hR : 0 < R t)
    (hgrowth : HasDerivAt R
      (α * M * γ * (1 / parabolicRadius (α / 4) M γ Rc₀ t - 1 / R t)) t) :
    HasDerivAt (fun s => R s / parabolicRadius (α / 4) M γ Rc₀ s)
      (α * M * γ / (4 * parabolicRadius (α / 4) M γ Rc₀ t ^ 2) *
        hillertVelocity (R t / parabolicRadius (α / 4) M γ Rc₀ t)) t := by
  have hα4 : 0 < α / 4 := by positivity
  have hpos : 0 < parabolicRadius (α / 4) M γ Rc₀ t := parabolicRadius_pos hα4 hM hγ hRc₀ ht
  have hd := parabolicRadius_hasDerivAt hα4 hM hγ hRc₀ ht
  rw [meanField_rate] at hd
  refine (hgrowth.fun_div hd hpos.ne').congr_deriv ?_
  generalize hc : parabolicRadius (α / 4) M γ Rc₀ t = c
  have hcne : c ≠ 0 := by rw [← hc]; exact hpos.ne'
  generalize hr : R t = r
  have hRne : r ≠ 0 := by rw [← hr]; exact hR.ne'
  unfold hillertVelocity
  field_simp

/-! ### Derivatives in `y = (2 − u)⁻¹` -/

private lemma hasDerivAt_two_sub_inv {u : ℝ} (hne : 2 - u ≠ 0) :
    HasDerivAt (fun x : ℝ => (2 - x)⁻¹) ((2 - u)⁻¹ ^ 2) u :=
  (((hasDerivAt_id' u).const_sub 2).fun_inv hne).congr_deriv (by rw [neg_neg, one_div, inv_pow])

private lemma hasDerivAt_two_sub_inv_cube {u : ℝ} (hne : 2 - u ≠ 0) :
    HasDerivAt (fun x : ℝ => (2 - x)⁻¹ ^ 3) (3 * (2 - u)⁻¹ ^ 4) u :=
  ((hasDerivAt_two_sub_inv hne).fun_pow 3).congr_deriv
    (by rw [show (3 : ℕ) - 1 = 2 from rfl]; push_cast; ring)

private lemma hasDerivAt_exp_two_sub_inv {u : ℝ} (hne : 2 - u ≠ 0) :
    HasDerivAt (fun x : ℝ => exp (-6 * (2 - x)⁻¹))
      (-6 * (2 - u)⁻¹ ^ 2 * exp (-6 * (2 - u)⁻¹)) u :=
  ((hasDerivAt_two_sub_inv hne).const_mul (-6)).exp.congr_deriv (by ring)

/-- **The distribution function is an antiderivative of the density.** `F' = P` for `u ≠ 2`. -/
theorem hillertCDF_hasDerivAt {u : ℝ} (hu : u ≠ 2) :
    HasDerivAt hillertCDF (hillertDensity u) u := by
  have hne : 2 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have h := (((hasDerivAt_two_sub_inv_cube hne).const_mul (8 * exp 3)).fun_mul
    (hasDerivAt_exp_two_sub_inv hne)).const_sub 1
  refine h.congr_deriv ?_
  unfold hillertDensity
  generalize exp (-6 * (2 - u)⁻¹) = E
  generalize hy : (2 - u)⁻¹ = y
  have hyu : y * (2 - u) = 1 := by rw [← hy]; exact inv_mul_cancel₀ hne
  linear_combination (24 * exp 3 * y ^ 4 * E) * hyu

private lemma hillertMeanPrimitive_hasDerivAt {u : ℝ} (hu : u ≠ 2) :
    HasDerivAt hillertMeanPrimitive (u * hillertDensity u) u := by
  have hne : 2 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hy := hasDerivAt_two_sub_inv hne
  have hy2 : HasDerivAt (fun x : ℝ => (2 - x)⁻¹ ^ 2) (2 * (2 - u)⁻¹ ^ 3) u :=
    (hy.fun_pow 2).congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl]; push_cast; ring)
  have hpoly : HasDerivAt
      (fun x : ℝ => 16 * (2 - x)⁻¹ ^ 3 - 8 * (2 - x)⁻¹ ^ 2 + 4 / 3 * (2 - x)⁻¹ + 2 / 9)
      (16 * (3 * (2 - u)⁻¹ ^ 4) - 8 * (2 * (2 - u)⁻¹ ^ 3) + 4 / 3 * (2 - u)⁻¹ ^ 2) u :=
    ((((hasDerivAt_two_sub_inv_cube hne).const_mul 16).fun_sub (hy2.const_mul 8)).fun_add
      (hy.const_mul (4 / 3))).add_const (2 / 9)
  have h := (hpoly.const_mul (-exp 3)).fun_mul (hasDerivAt_exp_two_sub_inv hne)
  refine h.congr_deriv ?_
  unfold hillertDensity
  generalize exp (-6 * (2 - u)⁻¹) = E
  generalize hy' : (2 - u)⁻¹ = y
  have hyu : y * (2 - u) = 1 := by rw [← hy']; exact inv_mul_cancel₀ hne
  linear_combination (24 * exp 3 * y ^ 3 * E * (2 * y - 1 + u * y)) * hyu

private lemma hillertSecondPrimitive_hasDerivAt {u : ℝ} (hu : u ≠ 2) :
    HasDerivAt hillertSecondPrimitive (u ^ 2 * hillertDensity u) u := by
  have hne : 2 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hy := hasDerivAt_two_sub_inv hne
  have hy2 : HasDerivAt (fun x : ℝ => (2 - x)⁻¹ ^ 2) (2 * (2 - u)⁻¹ ^ 3) u :=
    (hy.fun_pow 2).congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl]; push_cast; ring)
  have hpoly : HasDerivAt
      (fun x : ℝ => 32 * (2 - x)⁻¹ ^ 3 - 32 * (2 - x)⁻¹ ^ 2 + 40 / 3 * (2 - x)⁻¹ - 16 / 9)
      (32 * (3 * (2 - u)⁻¹ ^ 4) - 32 * (2 * (2 - u)⁻¹ ^ 3) + 40 / 3 * (2 - u)⁻¹ ^ 2) u :=
    ((((hasDerivAt_two_sub_inv_cube hne).const_mul 32).fun_sub (hy2.const_mul 32)).fun_add
      (hy.const_mul (40 / 3))).sub_const (16 / 9)
  have h := (hpoly.const_mul (-exp 3)).fun_mul (hasDerivAt_exp_two_sub_inv hne)
  refine h.congr_deriv ?_
  unfold hillertDensity
  generalize exp (-6 * (2 - u)⁻¹) = E
  generalize hy' : (2 - u)⁻¹ = y
  have hyu : y * (2 - u) = 1 := by rw [← hy']; exact inv_mul_cancel₀ hne
  linear_combination
    (24 * exp 3 * y ^ 2 * E * ((2 * y - 1) ^ 2 + (2 * y - 1) * u * y + u ^ 2 * y ^ 2)) * hyu

/-! ### Limits at the largest size `u → 2⁻` -/

private lemma tendsto_inv_two_sub : Tendsto (fun u : ℝ => (2 - u)⁻¹) (𝓝[<] 2) atTop := by
  have h1 : Tendsto (fun u : ℝ => 2 - u) (𝓝 2) (𝓝 (2 - 2)) := tendsto_const_nhds.sub tendsto_id
  rw [sub_self] at h1
  have h : Tendsto (fun u : ℝ => 2 - u) (𝓝[<] 2) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact sub_pos.mpr (Set.mem_Iio.mp hu)
  exact tendsto_inv_nhdsGT_zero.comp h

private lemma tendsto_pow_mul_exp_inv (n : ℕ) :
    Tendsto (fun u : ℝ => (2 - u)⁻¹ ^ n * exp (-6 * (2 - u)⁻¹)) (𝓝[<] 2) (𝓝 0) := by
  have h6 : Tendsto (fun y : ℝ => y ^ n * exp (-6 * y)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6))).const_mul ((6 : ℝ) ^ n)⁻¹
    rw [mul_zero] at h
    refine h.congr fun y => ?_
    simp only [Function.comp_apply, id]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (6 : ℝ) ≠ 0)), one_mul,
      neg_mul]
  exact h6.comp tendsto_inv_two_sub

/-- **The density vanishes at the largest size.** `P(u) → 0` as `u → 2⁻`. -/
theorem hillertDensity_tendsto_two : Tendsto hillertDensity (𝓝[<] 2) (𝓝 0) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[<] 2) (𝓝 2) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hu.mul (tendsto_pow_mul_exp_inv 5)).const_mul (24 * exp 3)
  rw [mul_zero, mul_zero] at h
  refine h.congr fun u => ?_
  simp only [hillertDensity, mul_assoc]

/-- **All grains lie below the largest size.** `F(u) → 1` as `u → 2⁻`. -/
theorem hillertCDF_tendsto_two : Tendsto hillertCDF (𝓝[<] 2) (𝓝 1) := by
  have h : Tendsto (fun u : ℝ => 1 - 8 * exp 3 * ((2 - u)⁻¹ ^ 3 * exp (-6 * (2 - u)⁻¹)))
      (𝓝[<] 2) (𝓝 (1 - 8 * exp 3 * 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_mul_exp_inv 3).const_mul _)
  rw [mul_zero, sub_zero] at h
  refine h.congr fun u => ?_
  simp only [hillertCDF, mul_assoc]

private lemma hillertMeanPrimitive_tendsto_two :
    Tendsto hillertMeanPrimitive (𝓝[<] 2) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => -exp 3 *
      (16 * ((2 - u)⁻¹ ^ 3 * exp (-6 * (2 - u)⁻¹)) - 8 * ((2 - u)⁻¹ ^ 2 * exp (-6 * (2 - u)⁻¹)) +
        4 / 3 * ((2 - u)⁻¹ ^ 1 * exp (-6 * (2 - u)⁻¹)) +
        2 / 9 * ((2 - u)⁻¹ ^ 0 * exp (-6 * (2 - u)⁻¹))))
      (𝓝[<] 2) (𝓝 (-exp 3 * (16 * 0 - 8 * 0 + 4 / 3 * 0 + 2 / 9 * 0))) :=
    (((((tendsto_pow_mul_exp_inv 3).const_mul _).sub ((tendsto_pow_mul_exp_inv 2).const_mul _)).add
      ((tendsto_pow_mul_exp_inv 1).const_mul _)).add
        ((tendsto_pow_mul_exp_inv 0).const_mul _)).const_mul _
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr fun u => ?_
  simp only [hillertMeanPrimitive]
  ring

private lemma hillertSecondPrimitive_tendsto_two :
    Tendsto hillertSecondPrimitive (𝓝[<] 2) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => -exp 3 *
      (32 * ((2 - u)⁻¹ ^ 3 * exp (-6 * (2 - u)⁻¹)) - 32 * ((2 - u)⁻¹ ^ 2 * exp (-6 * (2 - u)⁻¹)) +
        40 / 3 * ((2 - u)⁻¹ ^ 1 * exp (-6 * (2 - u)⁻¹)) -
        16 / 9 * ((2 - u)⁻¹ ^ 0 * exp (-6 * (2 - u)⁻¹))))
      (𝓝[<] 2) (𝓝 (-exp 3 * (32 * 0 - 32 * 0 + 40 / 3 * 0 - 16 / 9 * 0))) :=
    (((((tendsto_pow_mul_exp_inv 3).const_mul _).sub ((tendsto_pow_mul_exp_inv 2).const_mul _)).add
      ((tendsto_pow_mul_exp_inv 1).const_mul _)).sub
        ((tendsto_pow_mul_exp_inv 0).const_mul _)).const_mul _
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr fun u => ?_
  simp only [hillertSecondPrimitive]
  ring

/-! ### Values at `u = 0` and `u = 2` -/

/-- **No grains of zero size.** `F(0) = 0`. -/
theorem hillertCDF_zero : hillertCDF 0 = 0 := by
  have h : (2 - (0 : ℝ))⁻¹ = 1 / 2 := by norm_num
  have h3 : exp 3 * exp (-3) = 1 := by rw [← Real.exp_add]; norm_num
  unfold hillertCDF
  rw [h, show (-6 : ℝ) * (1 / 2) = -3 by norm_num]
  linear_combination (-1 : ℝ) * h3

private lemma hillertCDF_two : hillertCDF 2 = 1 := by
  unfold hillertCDF; norm_num

private lemma hillertMeanPrimitive_zero : hillertMeanPrimitive 0 = -(8 / 9) := by
  have h : (2 - (0 : ℝ))⁻¹ = 1 / 2 := by norm_num
  have h3 : exp 3 * exp (-3) = 1 := by rw [← Real.exp_add]; norm_num
  unfold hillertMeanPrimitive
  rw [h, show (-6 : ℝ) * (1 / 2) = -3 by norm_num]
  linear_combination (-(8 / 9) : ℝ) * h3

private lemma hillertSecondPrimitive_zero : hillertSecondPrimitive 0 = -(8 / 9) := by
  have h : (2 - (0 : ℝ))⁻¹ = 1 / 2 := by norm_num
  have h3 : exp 3 * exp (-3) = 1 := by rw [← Real.exp_add]; norm_num
  unfold hillertSecondPrimitive
  rw [h, show (-6 : ℝ) * (1 / 2) = -3 by norm_num]
  linear_combination (-(8 / 9) : ℝ) * h3

/-! ### The stationary continuity equation -/

/-- **Positivity.** `P(u) > 0` for `0 < u < 2`. -/
theorem hillertDensity_pos {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) : 0 < hillertDensity u := by
  have hy : 0 < (2 - u)⁻¹ := inv_pos.mpr (sub_pos.mpr hu2)
  unfold hillertDensity
  exact mul_pos (mul_pos (mul_pos (by positivity) hu0) (pow_pos hy 5)) (exp_pos _)

/-- **Grain flux.** `v(u) P(u) = 3 (F(u) − 1)` for `u ≠ 0, 2`: the flux of grains in size space
is minus three times the fraction of grains larger than `u`. -/
theorem hillertVelocity_mul_density {u : ℝ} (hu0 : u ≠ 0) (hu2 : u ≠ 2) :
    hillertVelocity u * hillertDensity u = 3 * (hillertCDF u - 1) := by
  have hne : 2 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu2)
  unfold hillertVelocity hillertDensity hillertCDF
  rw [one_div]
  generalize exp (-6 * (2 - u)⁻¹) = E
  generalize hy : (2 - u)⁻¹ = y
  have hyu : y * (2 - u) = 1 := by rw [← hy]; exact inv_mul_cancel₀ hne
  generalize hz : u⁻¹ = z
  have hzu : u * z = 1 := by rw [← hz]; exact mul_inv_cancel₀ hu0
  linear_combination (-96 * exp 3 * y ^ 5 * E) * hzu +
    (-24 * exp 3 * y ^ 3 * E * (1 + y * (2 - u))) * hyu

/-- **Stationary continuity equation.** `d(v P)/du = 3 P` on `0 < u < 2`: in self-similar
variables the Hillert distribution is stationary while the number of grains falls as `R_cr⁻³`. -/
theorem hillert_continuity {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    HasDerivAt (fun x => hillertVelocity x * hillertDensity x) (3 * hillertDensity u) u := by
  have h := ((hillertCDF_hasDerivAt hu2.ne).sub_const 1).const_mul 3
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu0 hu2] with x hx
  exact hillertVelocity_mul_density hx.1.ne' hx.2.ne

/-! ### Normalization and mean size -/

private lemma hillertCDF_continuousOn : ContinuousOn hillertCDF (Icc 0 2) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have h2 : ContinuousWithinAt hillertCDF (Iio 2) 2 := by
      unfold ContinuousWithinAt
      rw [hillertCDF_two]
      exact hillertCDF_tendsto_two
    exact (continuousWithinAt_Iio_iff_Iic.1 h2).mono Icc_subset_Iic_self
  · exact (hillertCDF_hasDerivAt hlt.ne).continuousAt.continuousWithinAt

private lemma hillertDensity_intervalIntegrable :
    IntervalIntegrable hillertDensity volume 0 2 := by
  have h := intervalIntegral.integrableOn_deriv_of_nonneg hillertCDF_continuousOn
    (fun x hx => hillertCDF_hasDerivAt hx.2.ne) (fun x hx => (hillertDensity_pos hx.1 hx.2).le)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr h

/-- **Distribution function.** `∫₀ᵘ P = F(u)` for `0 ≤ u < 2`. -/
theorem hillertDensity_integral_eq_cdf {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2) :
    ∫ x in (0 : ℝ)..u, hillertDensity x = hillertCDF u := by
  have hint : IntervalIntegrable hillertDensity volume 0 u :=
    hillertDensity_intervalIntegrable.mono_set (by
      rw [uIcc_of_le hu0, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Icc_subset_Icc le_rfl hu2.le)
  have hderiv : ∀ x ∈ uIcc 0 u, HasDerivAt hillertCDF (hillertDensity x) x := by
    intro x hx
    rw [uIcc_of_le hu0] at hx
    exact hillertCDF_hasDerivAt (hx.2.trans_lt hu2).ne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hillertCDF_zero, sub_zero]

/-- **Normalization.** `∫₀² P = 1`. -/
theorem hillertDensity_integral : ∫ u in (0 : ℝ)..2, hillertDensity u = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hillertCDF_continuousOn
    (fun x hx => hillertCDF_hasDerivAt hx.2.ne) hillertDensity_intervalIntegrable,
    hillertCDF_two, hillertCDF_zero, sub_zero]

/-- **Mean size.** `∫₀² u P(u) du = 8/9`: the mean grain radius is `8/9` of the critical
radius. -/
theorem hillertDensity_mean : ∫ u in (0 : ℝ)..2, u * hillertDensity u = 8 / 9 := by
  have hint : IntervalIntegrable (fun u => u * hillertDensity u) volume 0 2 :=
    hillertDensity_intervalIntegrable.continuousOn_mul continuous_id'.continuousOn
  have h0 : Tendsto hillertMeanPrimitive (𝓝[>] 0) (𝓝 (-(8 / 9))) := by
    have h := (hillertMeanPrimitive_hasDerivAt (by norm_num : (0 : ℝ) ≠ 2)).continuousAt.tendsto
    rw [hillertMeanPrimitive_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num)
    (fun x hx => hillertMeanPrimitive_hasDerivAt hx.2.ne) hint h0 hillertMeanPrimitive_tendsto_two]
  norm_num

/-- **Second moment.** `∫₀² u² P(u) du = 8/9`, equal to the mean: `⟨R²⟩ / ⟨R⟩ = R_cr`, the
condition that the total grain volume is conserved. The variance of `u` is
`8/9 − (8/9)² = 8/81`. -/
theorem hillertDensity_second_moment :
    ∫ u in (0 : ℝ)..2, u ^ 2 * hillertDensity u = 8 / 9 := by
  have hint : IntervalIntegrable (fun u => u ^ 2 * hillertDensity u) volume 0 2 :=
    hillertDensity_intervalIntegrable.continuousOn_mul (continuous_pow 2).continuousOn
  have h0 : Tendsto hillertSecondPrimitive (𝓝[>] 0) (𝓝 (-(8 / 9))) := by
    have h :=
      (hillertSecondPrimitive_hasDerivAt (by norm_num : (0 : ℝ) ≠ 2)).continuousAt.tendsto
    rw [hillertSecondPrimitive_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num)
    (fun x hx => hillertSecondPrimitive_hasDerivAt hx.2.ne) hint h0
    hillertSecondPrimitive_tendsto_two]
  norm_num

/-- **Variance.** `∫₀² u² P − (∫₀² u P)² = 8/81`. -/
theorem hillertDensity_variance :
    (∫ u in (0 : ℝ)..2, u ^ 2 * hillertDensity u) -
      (∫ u in (0 : ℝ)..2, u * hillertDensity u) ^ 2 = 8 / 81 := by
  rw [hillertDensity_second_moment, hillertDensity_mean]
  norm_num

end Coelestis.Microstructure
