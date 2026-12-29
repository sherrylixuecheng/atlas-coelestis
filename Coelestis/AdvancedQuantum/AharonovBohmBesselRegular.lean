import Coelestis.AdvancedQuantum.AharonovBohmGeneralFluxRegular
import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# QA-11 · Aharonov–Bohm channels at general flux: existence of the regular solution

The radial equation of the channel of order `ν` is `−r² f'' − r f' + ν² f = k² r² f` on `r > 0`
(`abRadialKinetic`). Round 4 (`AharonovBohmGeneralFluxRegular`) proved, for every non-integer flux,
that regular solutions are unique up to scale and have a well-defined asymptotic phase, but assumed
a nonzero regular solution exists. This module constructs it.

* **Bessel series (`ν > 0`, `k > 0`).** `abBesselSeries ν k r = Σₙ (−1)ⁿ (kr/2)^{2n+ν} / (n! Γ(n+ν+1))`,
  the series of `J_ν(kr)` (DLMF 10.2.2). It converges for `r > 0`, may be differentiated term by
  term, solves the radial equation, is bounded on `(0, 1]` and is not identically zero.
  Proof: for `r > 0` the series equals `Re J_ν(kr)` with Mathlib's `Complex.besselJ`
  (`(x/2)^ν ₀F₁(ν+1; −x²/4)`, an everywhere-convergent power series). Bessel's equation
  `x² J'' + x J' = (ν² − x²) J` (DLMF 10.2.1) follows from Mathlib's recurrences
  `x J_ν' = ν J_ν − x J_{ν+1}` and `x J_{ν+1}' = x J_ν − (ν+1) J_{ν+1}` (DLMF 10.6.2); the real part
  of `w ↦ J_ν(k w)` along the positive axis then solves the radial equation. Boundedness:
  `|f(r)| ≤ (k/2)^ν · max_{[0,1]} |₀F₁|`. Nonvanishing: `f(r) = (kr/2)^ν · Re ₀F₁(ν+1; −(kr/2)²)` and
  `₀F₁(ν+1; 0) = 1/Γ(ν+1) > 0`. Term-by-term differentiation: the series of term derivatives is
  `Σ (2n+ν) Tₙ / r`; reindexing `Σ n Tₙ = −(kr/2) Σ Uₘ` (`Uₘ` the terms of order `ν+1`) gives
  `(ν J_ν − kr J_{ν+1}) / r = k J_ν'(kr)`.
* **Flux channels.** Combined with round 4 (`ab_flux_channel_regular_phase`): for non-integer `α` and every channel `m`,
  the series of order `|m − α|` has a nonzero asymptotic standing wave and every regular solution
  of the channel is a real multiple of it; the existence hypothesis of `ab_flux_channel_regular_phase` is discharged.

Not covered: the value of the phase (the regular solution's standing wave is
`∝ cos(kr − νπ/2 − π/4)`, DLMF 10.17.3; it needs a connection formula such as an integral
representation, which Mathlib does not yet provide); `ν = 0` (integer flux); free channels
`J_{|m|}` as such; the operator domain and the planar amplitude.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set Complex
open scoped Topology Nat

namespace Coelestis.AdvancedQuantum

/-- The Bessel series of order `ν` at wavenumber `k`: `Σₙ (−1)ⁿ (kr/2)^{2n+ν} / (n! Γ(n+ν+1))`
(the series of `J_ν(kr)`, DLMF 10.2.2). -/
noncomputable def abBesselSeries (ν k r : ℝ) : ℝ :=
  ∑' n : ℕ, (-1) ^ n * (k * r / 2) ^ (2 * (n : ℝ) + ν) / ((n ! : ℝ) * Real.Gamma (n + ν + 1))

/-- Bessel's equation for Mathlib's `J_a` off the branch cut, from the recurrences DLMF 10.6.2:
`x² J'' + x J' = (a² − x²) J`. -/
theorem abBesselJ_ode (a : ℂ) {x : ℂ} (hx : x ∈ slitPlane) :
    ∃ D, HasDerivAt (deriv (besselJ a)) D x ∧
      x ^ 2 * D + x * deriv (besselJ a) x = (a ^ 2 - x ^ 2) * besselJ a x := by
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  have hJ : HasDerivAt (besselJ a) (deriv (besselJ a) x) x :=
    (analyticAt_besselJ a hx).differentiableAt.hasDerivAt
  have hJ1 : HasDerivAt (besselJ (a + 1)) (deriv (besselJ (a + 1)) x) x :=
    (analyticAt_besselJ (a + 1) hx).differentiableAt.hasDerivAt
  have hEq : deriv (besselJ a) =ᶠ[𝓝 x]
      fun y => (a * besselJ a y - y * besselJ (a + 1) y) / y := by
    filter_upwards [isOpen_slitPlane.mem_nhds hx] with y hy
    have h := mul_deriv_besselJ_eq_besselJ_add_one a hy
    rw [eq_div_iff (slitPlane_ne_zero hy)]
    linear_combination h
  have hG := ((hJ.const_mul a).sub ((hasDerivAt_id' (x := x)).mul hJ1)).div
    (hasDerivAt_id' (x := x)) hx0
  refine ⟨_, hG.congr_of_eventuallyEq hEq, ?_⟩
  have h1 := mul_deriv_besselJ_eq_besselJ_add_one a hx
  have h2 := mul_deriv_besselJ_eq_besselJ_sub_one (a + 1) hx
  rw [add_sub_cancel_right] at h2
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0)]
  linear_combination (a + 1) * h1 - x * h2

/-- The real part of `J_ν(k r)` solves the radial equation of order `ν`. -/
theorem abBesselRe_radial (ν k : ℝ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => (besselJ ν (k * s)).re) ((k * deriv (besselJ ν) (k * r)).re) r ∧
    DifferentiableAt ℝ (deriv fun s : ℝ => (besselJ ν (k * s)).re) r ∧
    abRadialKinetic ν (fun s : ℝ => (besselJ ν (k * s)).re) r =
      k ^ 2 * r ^ 2 * (besselJ ν (k * r)).re := by
  have hmem : ∀ s : ℝ, 0 < s → ((k : ℂ) * s) ∈ slitPlane := fun s hs => by
    rw [← ofReal_mul]; exact ofReal_mem_slitPlane.2 (mul_pos hk hs)
  have hlin : ∀ s : ℝ, HasDerivAt (fun w : ℂ => (k : ℂ) * w) (k : ℂ) (s : ℂ) := fun s => by
    simpa using (hasDerivAt_id' (x := (s : ℂ))).const_mul (k : ℂ)
  have hd1 : ∀ s : ℝ, 0 < s → HasDerivAt (fun x : ℝ => (besselJ ν (k * x)).re)
      ((k * deriv (besselJ ν) (k * s)).re) s := fun s hs => by
    have h := ((analyticAt_besselJ (ν : ℂ) (hmem s hs)).differentiableAt.hasDerivAt).comp
      (s : ℂ) (hlin s)
    have h' := h.real_of_complex
    convert h' using 1
    · rfl
    · exact congrArg Complex.re (mul_comm _ _)
  obtain ⟨D, hD, hode⟩ := abBesselJ_ode (ν : ℂ) (hmem r hr)
  have hd2 : HasDerivAt (fun x : ℝ => (k * deriv (besselJ ν) (k * x)).re) (k * (D * k)).re r := by
    have h := (hD.comp (r : ℂ) (hlin r)).const_mul (k : ℂ)
    exact h.real_of_complex
  have hEq : deriv (fun s : ℝ => (besselJ ν (k * s)).re) =ᶠ[𝓝 r]
      fun x : ℝ => (k * deriv (besselJ ν) (k * x)).re := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (hd1 s hs).deriv
  have hd2' := hd2.congr_of_eventuallyEq hEq
  refine ⟨hd1 r hr, hd2'.differentiableAt, ?_⟩
  unfold abRadialKinetic
  rw [hd2'.deriv, (hd1 r hr).deriv]
  have key := congrArg Complex.re hode
  simp only [mul_re, ofReal_re, ofReal_im, sub_re, add_re, pow_two, mul_im, sub_im] at key ⊢
  simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add] at key ⊢
  linear_combination (-1 : ℝ) * key

/-- The `n`-th term of Mathlib's hypergeometric form of `J_ν(t)` is the real series term. -/
theorem abBesselJ_term (ν : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ((t : ℂ) / 2) ^ (ν : ℂ) *
      ((-((t : ℂ) / 2) ^ 2) ^ n * regularizedHGFunCoeff 0 {(ν : ℂ) + 1} n) =
      (((-1) ^ n * (t / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1)) : ℝ) : ℂ) := by
  have hG : Gamma ((ν : ℂ) + 1 + n) = ((Real.Gamma (n + ν + 1) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  have hc : ((t : ℂ) / 2) ^ (ν : ℂ) = (((t / 2) ^ ν : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity), ofReal_div, ofReal_ofNat]
  have hr : (t / 2 : ℝ) ^ (2 * (n : ℝ) + ν) = (t / 2) ^ (2 * n) * (t / 2) ^ ν := by
    rw [Real.rpow_add (by positivity),
      show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton]
  rw [hG, hc, hr, neg_pow, ← pow_mul]
  push_cast
  ring

/-- `₀F₁` as an explicit power series. -/
theorem abHG_eq_tsum (b : ℂ) (z : ℂ) :
    regularizedHGFun 0 {b} z = ∑' n : ℕ, z ^ n * regularizedHGFunCoeff 0 {b} n := by
  rw [regularizedHGFun, regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  exact tsum_congr fun n => by rw [smul_eq_mul, mul_comm]

/-- For `t > 0`, Mathlib's `J_ν(t)` is the real Bessel series (which converges). -/
theorem abBesselJ_ofReal_eq_tsum (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (-1) ^ n * (t / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1))) ∧
    besselJ ν t = ((∑' n : ℕ, (-1) ^ n * (t / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1)) : ℝ) : ℂ) := by
  have hsumC := (summable_pow_mul_regularizedHGFunCoeff_zero (b := {(ν : ℂ) + 1})
    (-((t : ℂ) / 2) ^ 2)).mul_left (((t : ℂ) / 2) ^ (ν : ℂ))
  refine ⟨Complex.summable_ofReal.1 (hsumC.congr (abBesselJ_term ν ht)), ?_⟩
  rw [besselJ, abHG_eq_tsum, Complex.ofReal_tsum, ← tsum_congr (abBesselJ_term ν ht),
    tsum_mul_left]

/-- On `r > 0` the series is the real part of Mathlib's `J_ν(kr)`. -/
theorem abBesselSeries_eq_re (ν k : ℝ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    abBesselSeries ν k r = (besselJ ν (k * r)).re := by
  rw [← ofReal_mul, (abBesselJ_ofReal_eq_tsum ν (mul_pos hk hr)).2, ofReal_re]
  rfl

/-- `Re J_ν(kr) = (kr/2)^ν · Re ₀F₁(ν+1; −(kr/2)²)`. -/
theorem abBesselRe_factor (ν k : ℝ) {r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (besselJ ν (k * r)).re = (k * r / 2) ^ ν *
      (regularizedHGFun 0 {(ν : ℂ) + 1} (-(((k * r : ℝ) : ℂ) / 2) ^ 2)).re := by
  rw [besselJ, ← ofReal_mul, ← re_ofReal_mul, Complex.ofReal_cpow (by positivity),
    ofReal_div, ofReal_ofNat]

/-- **`ab_bessel_series_regular` (proposed).** For every real order `ν > 0` and `k > 0` the Bessel series
`f(r) = Σ (−1)ⁿ (kr/2)^{2n+ν} / (n! Γ(n+ν+1))` converges on `r > 0`, is twice differentiable there,
solves the radial equation `−r² f'' − r f' + ν² f = k² r² f`, is bounded on `(0, 1]` and is not
identically zero: a nonzero regular solution exists in every channel of positive order. -/
theorem ab_bessel_series_regular (ν k : ℝ) (hν : 0 < ν) (hk : 0 < k) :
    (∀ r, 0 < r → Summable (fun n : ℕ => (-1) ^ n * (k * r / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1)))) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (abBesselSeries ν k) r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (deriv (abBesselSeries ν k)) r) ∧
    (∀ r, 0 < r → abRadialKinetic ν (abBesselSeries ν k) r =
      k ^ 2 * r ^ 2 * abBesselSeries ν k r) ∧
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |abBesselSeries ν k r| ≤ C) ∧
    (∃ r, 0 < r ∧ abBesselSeries ν k r ≠ 0) := by
  have hEqOn : ∀ r, 0 < r →
      abBesselSeries ν k =ᶠ[𝓝 r] fun s : ℝ => (besselJ ν (k * s)).re := fun r hr => by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact abBesselSeries_eq_re ν k hk hs
  set g : ℝ → ℝ := fun s => (regularizedHGFun 0 {(ν : ℂ) + 1} (-(((k * s : ℝ) : ℂ) / 2) ^ 2)).re
    with hg
  have hFc : Continuous (regularizedHGFun 0 {(ν : ℂ) + 1}) :=
    continuousOn_univ.1 analyticOnNhd_regularizedHGFun_zero.continuousOn
  have hgc : Continuous g := Complex.continuous_re.comp (hFc.comp (by fun_prop))
  refine ⟨fun r hr => (abBesselJ_ofReal_eq_tsum ν (mul_pos hk hr)).1, fun r hr => ?_,
    fun r hr => ?_, fun r hr => ?_, ?_, ?_⟩
  · exact ((abBesselRe_radial ν k hk hr).1.differentiableAt).congr_of_eventuallyEq (hEqOn r hr)
  · exact (abBesselRe_radial ν k hk hr).2.1.congr_of_eventuallyEq (hEqOn r hr).deriv
  · have h := (abBesselRe_radial ν k hk hr).2.2
    unfold abRadialKinetic at h ⊢
    rw [((hEqOn r hr).deriv).deriv_eq, (hEqOn r hr).deriv_eq, abBesselSeries_eq_re ν k hk hr]
    exact h
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hgc.continuousOn (s := Icc (0 : ℝ) 1))
    refine ⟨(k / 2) ^ ν * M, fun r hr hr1 => ?_⟩
    rw [abBesselSeries_eq_re ν k hk hr, abBesselRe_factor ν k hk hr, abs_mul,
      abs_of_nonneg (by positivity)]
    have hM' := hM r ⟨hr.le, hr1⟩
    rw [Real.norm_eq_abs] at hM'
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hM'
    have hkr : k * r / 2 ≤ k / 2 := by linarith [mul_le_of_le_one_right hk.le hr1]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hkr hν.le) hM' (abs_nonneg _)
      (by positivity)
  · have hΓ : Gamma ((ν : ℂ) + 1) = ((Real.Gamma (ν + 1) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal, ofReal_add, ofReal_one]
    have hC : regularizedHGFunCoeff 0 {(ν : ℂ) + 1} 0 = (((Real.Gamma (ν + 1))⁻¹ : ℝ) : ℂ) := by
      simp [regularizedHGFunCoeff, hΓ]
    have h0 : (-(((k * 0 : ℝ) : ℂ) / 2) ^ 2) = 0 := by simp
    have hg0 : 0 < g 0 := by
      rw [hg]
      dsimp only
      rw [h0, regularizedHGFun_zero, hC, ofReal_re]
      exact inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g s ∧ 0 < s :=
      (((hgc.tendsto 0).eventually (lt_mem_nhds hg0)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin
    obtain ⟨r, hr1, hr⟩ := hev.exists
    refine ⟨r, hr, ?_⟩
    rw [abBesselSeries_eq_re ν k hk hr, abBesselRe_factor ν k hk hr]
    exact (mul_pos (by positivity) hr1).ne'

/-- **Unnumbered helper.** Term-by-term differentiation of the Bessel series on `r > 0`: every
term is differentiable, the series of the term derivatives converges, and its sum is the
derivative of the series. -/
theorem abBesselSeries_hasDerivAt_termwise (ν k : ℝ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    (∀ n : ℕ, HasDerivAt (fun s : ℝ => (-1) ^ n * (k * s / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1)))
      ((-1) ^ n * (2 * (n : ℝ) + ν) * (k / 2) * (k * r / 2) ^ (2 * (n : ℝ) + ν - 1) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1))) r) ∧
    Summable (fun n : ℕ => (-1) ^ n * (2 * (n : ℝ) + ν) * (k / 2) *
        (k * r / 2) ^ (2 * (n : ℝ) + ν - 1) / ((n ! : ℝ) * Real.Gamma (n + ν + 1))) ∧
    HasDerivAt (abBesselSeries ν k) (∑' n : ℕ, (-1) ^ n * (2 * (n : ℝ) + ν) * (k / 2) *
        (k * r / 2) ^ (2 * (n : ℝ) + ν - 1) / ((n ! : ℝ) * Real.Gamma (n + ν + 1))) r := by
  have hx0 : 0 < k * r / 2 := by positivity
  obtain ⟨hTs, hTJ⟩ := abBesselJ_ofReal_eq_tsum ν (mul_pos hk hr)
  obtain ⟨hUs, hUJ⟩ := abBesselJ_ofReal_eq_tsum (ν + 1) (mul_pos hk hr)
  set T : ℕ → ℝ := fun n => (-1) ^ n * (k * r / 2) ^ (2 * (n : ℝ) + ν) /
    ((n ! : ℝ) * Real.Gamma (n + ν + 1)) with hT
  set U : ℕ → ℝ := fun m => (-1) ^ m * (k * r / 2) ^ (2 * (m : ℝ) + (ν + 1)) /
    ((m ! : ℝ) * Real.Gamma (m + (ν + 1) + 1)) with hU
  have hTs' : Summable T := hTs
  have hUs' : Summable U := hUs
  have hshift : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * T (m + 1) = -(k * r / 2) * U m := by
    intro m
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    simp only [hT, hU]
    rw [show 2 * (((m + 1 : ℕ) : ℝ)) + ν = (2 * m + (ν + 1)) + 1 by push_cast; ring,
      Real.rpow_add_one hx0.ne',
      show (((m + 1 : ℕ) : ℝ)) + ν + 1 = m + (ν + 1) + 1 by push_cast; ring,
      Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hnT : Summable fun n : ℕ => (n : ℝ) * T n := by
    rw [← summable_nat_add_iff 1]
    exact (hUs'.mul_left (-(k * r / 2))).congr fun m => (hshift m).symm
  have hnTsum : ∑' n : ℕ, (n : ℝ) * T n = -(k * r / 2) * ∑' m, U m := by
    rw [hnT.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add, ← tsum_mul_left]
    exact tsum_congr hshift
  have hd : ∀ n : ℕ, (-1) ^ n * (2 * (n : ℝ) + ν) * (k / 2) *
      (k * r / 2) ^ (2 * (n : ℝ) + ν - 1) / ((n ! : ℝ) * Real.Gamma (n + ν + 1)) =
      (2 / r) * ((n : ℝ) * T n) + (ν / r) * T n := by
    intro n
    simp only [hT]
    rw [Real.rpow_sub_one hx0.ne']
    field_simp
  have hterm : ∀ n : ℕ, HasDerivAt (fun s : ℝ => (-1) ^ n * (k * s / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1)))
      ((-1) ^ n * (2 * (n : ℝ) + ν) * (k / 2) * (k * r / 2) ^ (2 * (n : ℝ) + ν - 1) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1))) r := by
    intro n
    have hlin : HasDerivAt (fun s : ℝ => k * s / 2) (k / 2) r := by
      simpa using ((hasDerivAt_id' (x := r)).const_mul k).div_const 2
    have h := ((hlin.rpow_const (p := 2 * (n : ℝ) + ν) (Or.inl hx0.ne')).const_mul
      ((-1 : ℝ) ^ n)).div_const ((n ! : ℝ) * Real.Gamma (n + ν + 1))
    convert h using 1
    ring
  refine ⟨hterm, ((hnT.mul_left (2 / r)).add (hTs'.mul_left (ν / r))).congr fun n => (hd n).symm,
    ?_⟩
  have hmem : ((k : ℂ) * r) ∈ slitPlane := by
    rw [← ofReal_mul]; exact ofReal_mem_slitPlane.2 (mul_pos hk hr)
  have hEqOn : abBesselSeries ν k =ᶠ[𝓝 r] fun s : ℝ => (besselJ ν (k * s)).re := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact abBesselSeries_eq_re ν k hk hs
  have hder := (abBesselRe_radial ν k hk hr).1.congr_of_eventuallyEq hEqOn
  convert hder using 1
  rw [tsum_congr hd, (hnT.mul_left (2 / r)).tsum_add (hTs'.mul_left (ν / r)), tsum_mul_left, tsum_mul_left,
    hnTsum]
  have hJ0 : (besselJ ν (k * r)).re = ∑' n, T n := by
    rw [← ofReal_mul, hTJ, ofReal_re]
  have hJ1 : (besselJ ((ν : ℂ) + 1) (k * r)).re = ∑' m, U m := by
    rw [← ofReal_mul, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, hUJ, ofReal_re]
  have hrec := congrArg Complex.re (mul_deriv_besselJ_eq_besselJ_add_one (ν : ℂ) hmem)
  simp only [mul_re, mul_im, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_zero,
    add_zero] at hrec ⊢
  rw [hJ0, hJ1] at hrec
  refine mul_right_cancel₀ hr.ne' ?_
  have e1 : (2 / r * (-(k * r / 2) * ∑' m, U m) + ν / r * ∑' n, T n) * r =
      ν * ∑' n, T n - k * r * ∑' m, U m := by
    field_simp
    ring
  rw [e1]
  linear_combination -hrec

/-- **`ab_flux_channel_regular_exists`.** Non-integer flux, every channel `m`: the Bessel series of order
`|m − α|` has a nonzero asymptotic standing wave `A cos kr + B sin kr + O(1/r)`, and every regular
radial solution of the channel is a real multiple of it. This is `ab_flux_channel_regular_phase` with its existence
hypothesis discharged by `ab_bessel_series_regular`. -/
theorem ab_flux_channel_regular_exists (α : ℝ) (hα : ∀ n : ℤ, (n : ℝ) ≠ α) (m : ℤ) (k : ℝ)
    (hk : 0 < k) :
    (∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ r, 1 ≤ r →
        |Real.sqrt r * abBesselSeries |(m : ℝ) - α| k r -
          (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, ∀ r, 0 < r → f' r = c * abBesselSeries |(m : ℝ) - α| k r := by
  have hν : 0 < |(m : ℝ) - α| := abs_pos.2 (sub_ne_zero.2 (hα m))
  obtain ⟨-, hD, hD2, hR, hB, hne⟩ := ab_bessel_series_regular _ k hν hk
  exact ab_flux_channel_regular_phase α hα m k hk _ hD hD2 hR hB hne

end Coelestis.AdvancedQuantum
