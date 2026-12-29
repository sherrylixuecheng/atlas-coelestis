import Coelestis.Spectroscopy.KuboContinuousPathLineShape

/-!
# SP-13 · Kubo's general Gaussian dephasing formula and line shape

**Theory.** Kubo's stochastic line shape for Gaussian frequency modulation (Kubo 1954):
if the transition frequency is `ω₀ + X(t)` with `X` a stationary, centered Gaussian
process of covariance `C`, then the phase factor averages to
`E[exp(i ∫ₛᵗ X)] = exp(-∫₀^{t-s} (t - s - r) C(r) dr)`
(the second cumulant is exact for a Gaussian phase). The dipole correlation is
`exp(iω₀ x) exp(-φ_C(|x|))` with `φ_C(L) = ∫₀ᴸ (L - r) C(r) dr`, and the absorption line
shape is its Fourier transform (Wiener–Khinchin). The exponential covariance
`Δ² e^{-|r|/τ}` of `KuboContinuousPathLineShape` is the special case
`φ_C(L) = Δ²τ²(e^{-L/τ} + L/τ - 1)`.

**Setting.** Probability space `(Ω, P)`; a real process `X ω u` that is a Gaussian
process in Mathlib's sense, centered, with continuous sample paths, and whose covariance
`E[X(u) X(v)] = C(v - u)` depends only on the lag through a continuous function `C`
(wide-sense stationarity). Evenness of `C` is derived, not assumed. The line-shape
theorems also take measurable time slices and a linear lower bound
`γ L - b ≤ φ_C(L)` (`γ > 0`) for the L¹ kernel; this bound is derived from
`C, r C(r) ∈ L¹(0, ∞)` with `∫₀^∞ C > 0` (finite correlation time, nonzero
motional-narrowing width).

**Proof sketch.** Uniform left Riemann sums of `X ω` converge pathwise; each is Gaussian
with variance a double Riemann sum of `C`, which converges to `∫₀ᴸ∫₀ᴸ C(v - u)` by
uniform continuity of `C` on `[-L, L]`. With `P(x) = ∫₀ˣ C` odd (since `C` is even),
the inner integral is `P(L - u) + P(u)`, and integration by parts gives
`∫₀ᴸ P = φ_C(L)`, so the double integral is `2 φ_C(L)`. Dominated convergence of the
characteristic functions finishes the dephasing formula. The rest follows SP-13.2–SP-13.4.

**Not covered.** Non-Gaussian modulation (higher cumulants), quantum detailed balance,
a model-free Wiener–Khinchin theorem, and the Hamiltonian derivation of SP-20's
first-order amplitude equation. Continuity of `C` is kept as a hypothesis (it is implied
by continuous paths for a Gaussian process, but that is not proved here).

Catalogue: SP-13 (parent), SP-13.7–SP-13.9; builds on SP-13.1–SP-13.4, SP-20, SP-23.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

namespace Coelestis.Spectroscopy

/-- Kubo's Gaussian phase exponent `φ_C(L) = ∫₀ᴸ (L - r) C(r) dr` of a covariance `C`. -/
noncomputable def kuboGaussianPhaseExponent (C : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..L, (L - r) * C r

/-- Kubo dipole covariance kernel `exp(iω₀ x) exp(-φ_C(|x|))` for covariance `C`. -/
noncomputable def kuboGaussianCovarianceKernel (ω₀ : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(ω₀ * x) : ℂ)) *
    (Real.exp (-kuboGaussianPhaseExponent C |x|) : ℂ)

/-- Error of a uniform left Riemann sum, controlled by the oscillation on each cell. -/
private lemma riemann_sum_sub_integral_le (f : ℝ → ℝ) (hf : Continuous f) (a h ε : ℝ)
    (hh : 0 ≤ h) (N : ℕ)
    (hosc : ∀ k < N, ∀ u ∈ Icc (a + k * h) (a + (k + 1) * h), |f u - f (a + k * h)| ≤ ε) :
    |(∑ k ∈ Finset.range N, h * f (a + k * h)) - ∫ u in a..a + N * h, f u| ≤ N * h * ε := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun k hk => hosc k (Nat.lt_succ_of_lt hk))
    have hle : a + N * h ≤ a + ((N + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hcell : |h * f (a + N * h) - ∫ u in a + N * h..a + ((N + 1 : ℕ) : ℝ) * h, f u|
        ≤ h * ε := by
      have hconst : h * f (a + N * h) =
          ∫ _ in a + N * h..a + ((N + 1 : ℕ) : ℝ) * h, f (a + N * h) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hf.intervalIntegrable _ _)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a + N * h) (b := a + ((N + 1 : ℕ) : ℝ) * h) (C := ε)
        (f := fun u => f (a + N * h) - f u) (fun u hu => by
          rw [uIoc_of_le hle] at hu
          rw [Real.norm_eq_abs, abs_sub_comm]
          refine hosc N (Nat.lt_succ_self N) u ⟨hu.1.le, ?_⟩
          have := hu.2
          push_cast at this
          exact this)
      rw [Real.norm_eq_abs] at hb
      calc _ ≤ ε * |a + ((N + 1 : ℕ) : ℝ) * h - (a + N * h)| := hb
        _ = h * ε := by
          push_cast
          rw [show a + ((N : ℝ) + 1) * h - (a + N * h) = h by ring, abs_of_nonneg hh]
          ring
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a (a + N * h)) (hf.intervalIntegrable _ _)]
    calc _ = |((∑ k ∈ Finset.range N, h * f (a + k * h)) - ∫ u in a..a + N * h, f u) +
          (h * f (a + N * h) - ∫ u in a + N * h..a + ((N + 1 : ℕ) : ℝ) * h, f u)| := by
          congr 1; ring
      _ ≤ N * h * ε + h * ε := (abs_add_le _ _).trans (add_le_add ih' hcell)
      _ = ((N + 1 : ℕ) : ℝ) * h * ε := by push_cast; ring

/-- Uniform left Riemann sums of a continuous function converge to its integral on `[s, t]`. -/
private lemma tendsto_riemann_sum (f : ℝ → ℝ) (hf : Continuous f) {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
      ((t - s) / ((n : ℝ) + 1)) * f (s + k * ((t - s) / ((n : ℝ) + 1))))
      atTop (𝓝 (∫ u in s..t, f u)) := by
  have hUC : UniformContinuousOn f (Icc s t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL : 0 ≤ t - s := sub_nonneg.mpr hst
  obtain ⟨δ, hδ, hUCδ⟩ := hUC (ε / (t - s + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h := (t - s) / ((n : ℝ) + 1) with hh_def
  have hh : 0 ≤ h := div_nonneg hL hn1.le
  have hhδ : h < δ := by
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (t - s) / δ < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ] at h1
    rw [hh_def, div_lt_iff₀ hn1]
    linarith
  have hnh : ((n + 1 : ℕ) : ℝ) * h = t - s := by
    rw [hh_def]; push_cast; field_simp
  have hend : s + ((n + 1 : ℕ) : ℝ) * h = t := by rw [hnh]; ring
  have hbound := riemann_sum_sub_integral_le f hf s h (ε / (t - s + 1)) hh (n + 1)
    (fun k hk u hu => by
      have hk' : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      have hkh : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
      have hk1 : ((k : ℝ) + 1) * h ≤ ((n + 1 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right hk' hh
      have hu_mem : u ∈ Icc s t := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hk_mem : s + k * h ∈ Icc s t := ⟨by linarith, by nlinarith⟩
      have hd : dist u (s + k * h) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
        nlinarith [hu.2]
      have := hUCδ u hu_mem (s + k * h) hk_mem hd
      rw [Real.dist_eq] at this
      exact this.le)
  rw [hend, hnh] at hbound
  rw [Real.dist_eq]
  calc _ ≤ (t - s) * (ε / (t - s + 1)) := hbound
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- Characteristic function at one of a centered real Gaussian variable. -/
private lemma integral_exp_I_of_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : HasGaussianLaw Y P)
    (hMean : (∫ ω, Y ω ∂P) = 0) :
    (∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂P) = (Real.exp (-(Var[Y; P] / 2)) : ℂ) := by
  have hLaw : HasLaw Y (gaussianReal (∫ ω, Y ω ∂P) (Var[Y; P]).toNNReal) P :=
    ⟨hY.aemeasurable, hY.map_eq_gaussianReal⟩
  change complexMGF Y P Complex.I = _
  rw [complexMGF_gaussianReal hLaw, hMean, Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.I_sq,
    Real.coe_toNNReal', max_eq_left (variance_nonneg Y P)]
  push_cast
  ring

/-- Uniform double Riemann sums of a continuous covariance converge to its square integral. -/
private lemma tendsto_cov_double_sum (c : ℝ → ℝ) (hc : Continuous c) {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (L / ((n : ℝ) + 1)) * (L / ((n : ℝ) + 1)) *
        c (k * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))))
      atTop (𝓝 (∫ u in (0 : ℝ)..L, ∫ v in (0 : ℝ)..L, c (v - u))) := by
  set G : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..L, c (v - u) with hG_def
  have hGc : Continuous G := by
    rw [hG_def]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => c (v - u)) (by fun_prop) 0 L
  have hOuter := tendsto_riemann_sum G hGc hL
  simp only [sub_zero, zero_add] at hOuter
  have hDiff : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (L / ((n : ℝ) + 1)) * (L / ((n : ℝ) + 1)) *
        c (k * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1)))) -
      ∑ j ∈ Finset.range (n + 1), (L / ((n : ℝ) + 1)) * G (j * (L / ((n : ℝ) + 1))))
      atTop (𝓝 0) := by
    have hUC : UniformContinuousOn c (Icc (-L) L) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hUC
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hUCδ⟩ := hUC (ε / (L * L + 1)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (L / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set h := L / ((n : ℝ) + 1) with hh_def
    have hh : 0 ≤ h := div_nonneg hL hn1.le
    have hhδ : h < δ := by
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : L / δ < (n : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hδ] at h1
      rw [hh_def, div_lt_iff₀ hn1]
      linarith
    have hnh : ((n + 1 : ℕ) : ℝ) * h = L := by rw [hh_def]; push_cast; field_simp
    have hInner : ∀ j ∈ Finset.range (n + 1),
        |(∑ k ∈ Finset.range (n + 1), h * c (k * h - j * h)) - G (j * h)| ≤
          L * (ε / (L * L + 1)) := by
      intro j hj
      have hjn : (j : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hj1 : ((j : ℝ) + 1) * h ≤ ((n + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hjn hh
      have hj0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh
      have hR := riemann_sum_sub_integral_le (fun v => c (v - j * h))
        (hc.comp (continuous_id.sub continuous_const)) 0 h (ε / (L * L + 1)) hh (n + 1)
        (fun k hk u hu => by
          have hk' : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
          have hkh : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
          have hk1 : ((k : ℝ) + 1) * h ≤ ((n + 1 : ℕ) : ℝ) * h :=
            mul_le_mul_of_nonneg_right hk' hh
          have hu1 : 0 + k * h ≤ u := hu.1
          have hu2 : u ≤ 0 + (k + 1) * h := hu.2
          have hmem1 : u - j * h ∈ Icc (-L) L := ⟨by nlinarith, by nlinarith⟩
          have hmem2 : 0 + k * h - j * h ∈ Icc (-L) L := ⟨by nlinarith, by nlinarith⟩
          have hd : dist (u - j * h) (0 + k * h - j * h) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            nlinarith
          have hcl := hUCδ _ hmem1 _ hmem2 hd
          rw [Real.dist_eq] at hcl
          exact hcl.le)
      simp only [zero_add] at hR
      rw [hnh] at hR
      exact hR
    have hSplit : (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        h * h * c (k * h - j * h)) - ∑ j ∈ Finset.range (n + 1), h * G (j * h) =
        ∑ j ∈ Finset.range (n + 1),
          h * ((∑ k ∈ Finset.range (n + 1), h * c (k * h - j * h)) - G (j * h)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [Real.dist_eq, sub_zero, hSplit]
    calc _ ≤ ∑ j ∈ Finset.range (n + 1),
          |h * ((∑ k ∈ Finset.range (n + 1), h * c (k * h - j * h)) - G (j * h))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), h * (L * (ε / (L * L + 1))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_nonneg hh]
          exact mul_le_mul_of_nonneg_left (hInner j hj) hh
      _ = L * L * (ε / (L * L + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnh]; ring
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hSum := hDiff.add hOuter
  simp only [sub_add_cancel, zero_add] at hSum
  exact hSum

/-- For an even continuous covariance the square integral is twice Kubo's exponent. -/
private lemma double_integral_even (c : ℝ → ℝ) (hc : Continuous c)
    (hEven : ∀ r, c (-r) = c r) (L : ℝ) :
    (∫ u in (0 : ℝ)..L, ∫ v in (0 : ℝ)..L, c (v - u)) = 2 * kuboGaussianPhaseExponent c L := by
  set Pr : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, c r with hPr
  have hPrc : Continuous Pr :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have hOdd : ∀ u, Pr (-u) = -Pr u := by
    intro u
    simp only [hPr]
    have h1 : (∫ r in (0 : ℝ)..u, c (-r)) = ∫ r in -u..-0, c r :=
      intervalIntegral.integral_comp_neg (f := c)
    rw [neg_zero] at h1
    simp_rw [hEven] at h1
    rw [h1, intervalIntegral.integral_symm]
  have hInner : ∀ u, (∫ v in (0 : ℝ)..L, c (v - u)) = Pr (L - u) + Pr u := by
    intro u
    rw [intervalIntegral.integral_comp_sub_right (f := c), zero_sub]
    rw [← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (L - u))
      (hc.intervalIntegrable 0 (-u))]
    change Pr (L - u) - Pr (-u) = Pr (L - u) + Pr u
    rw [hOdd]; ring
  simp_rw [hInner]
  have hi1 : IntervalIntegrable (fun u => Pr (L - u)) volume 0 L :=
    (hPrc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u => Pr u) volume 0 L := hPrc.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  have hRefl : (∫ u in (0 : ℝ)..L, Pr (L - u)) = ∫ u in (0 : ℝ)..L, Pr u := by
    rw [intervalIntegral.integral_comp_sub_left (f := Pr), sub_self, sub_zero]
  rw [hRefl]
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (u := Pr) (u' := c) (v := fun x => x - L) (v' := fun _ => (1 : ℝ))
    (fun x _ => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt)
    (fun x _ => (hasDerivAt_id x).sub_const L)
    (hc.intervalIntegrable _ _) intervalIntegrable_const
  have hPr0 : Pr 0 = 0 := by
    show (∫ r in (0 : ℝ)..0, c r) = 0
    exact intervalIntegral.integral_same
  rw [hPr0] at hParts
  simp only [mul_one, sub_self, mul_zero, zero_mul, zero_sub] at hParts
  have hFlip : (∫ x in (0 : ℝ)..L, (L - x) * c x) = -∫ x in (0 : ℝ)..L, c x * (x - L) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext x
    ring
  unfold kuboGaussianPhaseExponent
  rw [hParts, hFlip]
  ring

/-- **Kubo's general Gaussian dephasing formula.** For a centered Gaussian frequency
process with continuous sample paths and stationary continuous covariance `C`,
`E[exp(i∫ₛᵗ X)] = exp(-∫₀^{t-s} (t - s - r) C(r) dr)`. The Gaussian law of the phase,
its quadrature and the evenness of `C` are derived, not assumed. -/
theorem kubo_gaussian_increment_dephasing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (C : ℝ → ℝ) (hC : Continuous C)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    {s t : ℝ} (hst : s ≤ t) :
    (∫ ω, Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) ∂P) =
      (Real.exp (-kuboGaussianPhaseExponent C (t - s)) : ℂ) := by
  have hL : 0 ≤ t - s := sub_nonneg.mpr hst
  have hEven : ∀ r, C (-r) = C r := by
    intro r
    have h1 := hCov r 0
    have h2 := hCov 0 r
    rw [zero_sub] at h1
    rw [sub_zero] at h2
    rw [← h1, ← h2]
    congr 1
    funext ω
    ring
  set h : ℕ → ℝ := fun n => (t - s) / ((n : ℝ) + 1) with hh_def
  set S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (n + 1), h n * X ω (s + k * h n)
    with hS_def
  have hL2 : ∀ u, MemLp (fun ω => X ω u) 2 P := fun u => (hX.hasGaussianLaw_eval u).memLp_two
  have hGauss : ∀ n, HasGaussianLaw (S n) P := by
    intro n
    have := ((hX.comp_right (fun k : ℕ => s + k * h n)).smul (fun _ => h n)).hasGaussianLaw_fun_sum
      (I := Finset.range (n + 1))
    simpa only [smul_eq_mul, Function.comp_def] using this
  have hMean : ∀ n, (∫ ω, S n ω ∂P) = 0 := by
    intro n
    rw [hS_def]
    dsimp only
    rw [integral_finsetSum _ (fun k _ => ((hL2 _).integrable one_le_two).const_mul _)]
    simp [integral_const_mul, hCenter]
  have hVar : ∀ n, Var[S n; P] = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      h n * h n * C (k * h n - j * h n) := by
    intro n
    have hProd : ∀ j k : ℕ, Integrable (fun ω => h n * X ω (s + j * h n) *
        (h n * X ω (s + k * h n))) P := fun j k =>
      ((hL2 _).const_mul (h n)).integrable_mul ((hL2 _).const_mul (h n))
    rw [variance_eq_integral (hGauss n).aemeasurable, hMean n]
    simp only [sub_zero, hS_def, pow_two, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hProd j k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => hProd j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc := hCov (s + j * h n) (s + k * h n)
    rw [show (fun ω => h n * X ω (s + j * h n) * (h n * X ω (s + k * h n))) =
        fun ω => (h n * h n) * (X ω (s + j * h n) * X ω (s + k * h n)) by
          funext ω; ring, integral_const_mul, hc,
      show s + k * h n - (s + j * h n) = k * h n - j * h n by ring]
  have hChar : ∀ n, (∫ ω, Complex.exp (Complex.I * (S n ω : ℂ)) ∂P) =
      (Real.exp (-(Var[S n; P] / 2)) : ℂ) := fun n =>
    integral_exp_I_of_gaussian P (S n) (hGauss n) (hMean n)
  have hVarLim : Tendsto (fun n => Var[S n; P]) atTop
      (𝓝 (2 * kuboGaussianPhaseExponent C (t - s))) := by
    simp_rw [hVar]
    rw [← double_integral_even C hC hEven (t - s)]
    exact tendsto_cov_double_sum C hC hL
  have hRight : Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * (S n ω : ℂ)) ∂P)) atTop
      (𝓝 (Real.exp (-kuboGaussianPhaseExponent C (t - s)) : ℂ)) := by
    simp_rw [hChar]
    have h2 : Tendsto (fun n => (Real.exp (-(Var[S n; P] / 2)) : ℂ)) atTop
        (𝓝 (Real.exp (-(2 * kuboGaussianPhaseExponent C (t - s) / 2)) : ℂ)) :=
      (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
        ((hVarLim.div_const 2).neg)
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at h2
  have hLeft : Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * (S n ω : ℂ)) ∂P)) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) ∂P)) := by
    have hPhase : Continuous (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) := by fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => hPhase.comp_aestronglyMeasurable (hGauss n).aemeasurable.aestronglyMeasurable)
      (integrable_const 1) (fun n => Eventually.of_forall fun ω => ?_) ?_
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · refine Eventually.of_forall fun ω => ?_
      exact (hPhase.tendsto _).comp (tendsto_riemann_sum (X ω) (hCont ω) hst)
  exact tendsto_nhds_unique hLeft hRight

/-- Two-time correlation of the phase-modulated dipole for a continuous Gaussian frequency
process with stationary continuous covariance `C`: the Kubo kernel at the lag `t - s`. -/
theorem kubo_gaussian_phase_dipole_correlation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ : ℝ) (C : ℝ → ℝ) (hC : Continuous C)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
      kuboGaussianCovarianceKernel ω₀ C (t - s) := by
  have hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b :=
    fun ω a b => (hCont ω).intervalIntegrable a b
  have hOrdered (t s : ℝ) (hst : s ≤ t) :
      (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
        Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) *
          (Real.exp (-kuboGaussianPhaseExponent C (t - s)) : ℂ) := by
    have hProduct (ω : Ω) :
        kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) =
          Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) *
            Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) := by
      rw [kubo_phase_dipole_product X ω₀ hPath, Complex.ofReal_add, mul_add, Complex.exp_add]
    simp_rw [hProduct]
    rw [integral_const_mul,
      kubo_gaussian_increment_dephasing P X hX hCont C hC hCenter hCov hst]
  unfold kuboGaussianCovarianceKernel
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hOrdered t s hst
  · have hSwap (ω : Ω) :
        kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) =
          conj (kuboPhaseDipole X ω₀ ω s * conj (kuboPhaseDipole X ω₀ ω t)) := by
      rw [map_mul, Complex.conj_conj, mul_comm]
    have hCarrier :
        conj (Complex.exp (Complex.I * (↑(ω₀ * (s - t)) : ℂ))) =
          Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) := by
      have hOpp : ω₀ * (s - t) = -(ω₀ * (t - s)) := by ring
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        hOpp, Complex.ofReal_neg, neg_mul_neg]
    simp_rw [hSwap]
    rw [integral_conj, hOrdered s t hts, map_mul, hCarrier, Complex.conj_ofReal]
    simp only [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]

/-- `φ_C(L) = L ∫₀ᴸ C - ∫₀ᴸ r C(r) dr`. -/
private lemma kuboGaussianPhaseExponent_eq (C : ℝ → ℝ) (hC : Continuous C) (L : ℝ) :
    kuboGaussianPhaseExponent C L =
      L * (∫ r in (0 : ℝ)..L, C r) - ∫ r in (0 : ℝ)..L, r * C r := by
  unfold kuboGaussianPhaseExponent
  have hi1 : IntervalIntegrable (fun r => L * C r) volume 0 L :=
    (continuous_const.mul hC).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun r => r * C r) volume 0 L :=
    (continuous_id.mul hC).intervalIntegrable 0 L
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
  congr 1
  funext r
  ring

private lemma continuous_kuboGaussianPhaseExponent (C : ℝ → ℝ) (hC : Continuous C) :
    Continuous (kuboGaussianPhaseExponent C) := by
  have hEq : kuboGaussianPhaseExponent C =
      fun L => L * (∫ r in (0 : ℝ)..L, C r) - ∫ r in (0 : ℝ)..L, r * C r :=
    funext (kuboGaussianPhaseExponent_eq C hC)
  rw [hEq]
  exact (continuous_id.mul (intervalIntegral.continuous_primitive
      (fun a b => hC.intervalIntegrable a b) 0)).sub
    (intervalIntegral.continuous_primitive
      (fun a b => (continuous_id.mul hC).intervalIntegrable a b) 0)

/-- The Kubo kernel is integrable when the phase exponent grows at least linearly. -/
theorem kubo_gaussian_covariance_kernel_integrable (ω₀ : ℝ) (C : ℝ → ℝ) (hC : Continuous C)
    {γ b : ℝ} (hγ : 0 < γ)
    (hGrowth : ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L) :
    Integrable (kuboGaussianCovarianceKernel ω₀ C) := by
  have hDom : Integrable (fun u : ℝ => Real.exp b * Real.exp (-γ * |u|)) :=
    (kubo_covariance_envelope_integrable γ hγ).const_mul _
  have hφ := continuous_kuboGaussianPhaseExponent C hC
  refine hDom.mono' ?_ (Eventually.of_forall fun u => ?_)
  · unfold kuboGaussianCovarianceKernel
    exact (Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (hφ.comp continuous_abs).neg))).aestronglyMeasurable
  · unfold kuboGaussianCovarianceKernel
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hGrowth |u| (abs_nonneg u)])

private lemma abs_intervalIntegral_le_Ioi (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0))
    {L : ℝ} (hL : 0 ≤ L) :
    |∫ r in (0 : ℝ)..L, f r| ≤ ∫ r in Ioi (0 : ℝ), |f r| := by
  rw [intervalIntegral.integral_of_le hL]
  calc |∫ r in Ioc 0 L, f r| ≤ ∫ r in Ioc 0 L, |f r| := abs_integral_le_integral_abs
    _ ≤ ∫ r in Ioi (0 : ℝ), |f r| :=
      setIntegral_mono_set hf.abs (Eventually.of_forall fun _ => abs_nonneg _)
        (ae_of_all _ fun _ hx => Ioc_subset_Ioi_self hx)

/-- Finite correlation time gives linear growth of Kubo's exponent: if `C` and `r C(r)`
are integrable on `(0, ∞)` and `∫₀^∞ C > 0`, then `γ L - b ≤ φ_C(L)` for some `γ > 0`. -/
theorem kubo_gaussian_phase_exponent_linear_growth (C : ℝ → ℝ) (hC : Continuous C)
    (hInt : IntegrableOn C (Ioi 0)) (hMom : IntegrableOn (fun r => r * C r) (Ioi 0))
    (hPos : 0 < ∫ r in Ioi (0 : ℝ), C r) :
    ∃ γ b : ℝ, 0 < γ ∧ ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L := by
  set I := ∫ r in Ioi (0 : ℝ), C r with hI
  set A := ∫ r in Ioi (0 : ℝ), |C r| with hA
  set M := ∫ r in Ioi (0 : ℝ), |r * C r| with hM
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  have hT := intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    (hT.eventually (lt_mem_nhds (half_lt_self hPos)))
  set L₁ := max L₀ 0 with hL₁
  refine ⟨I / 2, I / 2 * L₁ + L₁ * A + M, half_pos hPos, fun L hL => ?_⟩
  have hJ : |∫ r in (0 : ℝ)..L, r * C r| ≤ M := abs_intervalIntegral_le_Ioi _ hMom hL
  have hIA : |∫ r in (0 : ℝ)..L, C r| ≤ A := abs_intervalIntegral_le_Ioi _ hInt hL
  rw [kuboGaussianPhaseExponent_eq C hC L]
  have hJ' := (abs_le.mp hJ).2
  have hIA' := (abs_le.mp hIA).1
  have hL₁0 : 0 ≤ L₁ := le_max_right _ _
  rcases le_total L₁ L with hLL | hLL
  · have hbig := (hL₀ L (le_trans (le_max_left _ _) hLL)).le
    have hprod : L * (I / 2) ≤ L * ∫ r in (0 : ℝ)..L, C r := mul_le_mul_of_nonneg_left hbig hL
    nlinarith [mul_nonneg hL₁0 hA0, mul_nonneg hL₁0 (half_pos hPos).le]
  · have hprod : -(L * A) ≤ L * ∫ r in (0 : ℝ)..L, C r := by nlinarith
    have hLA : L * A ≤ L₁ * A := mul_le_mul_of_nonneg_right hLL hA0
    have hLI : I / 2 * L ≤ I / 2 * L₁ := mul_le_mul_of_nonneg_left hLL (half_pos hPos).le
    linarith

/-- **Kubo/Wiener–Khinchin line shape for general Gaussian modulation.** The normalized
expected periodogram of the phase-modulated dipole converges to the Fourier transform of
the Kubo kernel `exp(iω₀ x) exp(-φ_C(|x|))`, which is real and nonnegative. -/
theorem kubo_gaussian_line_shape_and_spectrum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ) (C : ℝ → ℝ) (hC : Continuous C)
    {γ b : ℝ} (hγ : 0 < γ)
    (hGrowth : ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν)) ∧
      (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν).im = 0 ∧
      0 ≤ (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν).re := by
  have hK := kubo_gaussian_covariance_kernel_integrable ω₀ C hC hγ hGrowth
  have hJoint := kubo_phase_dipole_kernel_integrable_of_continuous P X ω₀ ν hCont hMeasX
  have hStat := kubo_gaussian_phase_dipole_correlation P X ω₀ C hC hX hCont hCenter hCov
  exact ⟨kubo_wiener_khinchin_limit P X ω₀ ν _ hK hJoint hStat,
    stationary_dipole_spectrum_nonnegative P (kuboPhaseDipole X ω₀) _ ν hK hJoint hStat⟩

/-- Weak-drive absorption rate for general Gaussian modulation: for the first-order
rotating-wave amplitude equation with zero initial amplitude, the mean transition
probability per unit time converges to `|g|²` times the Fourier transform of the Kubo
kernel. -/
theorem kubo_gaussian_weak_drive_absorption
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ) (C : ℝ → ℝ) (hC : Continuous C)
    {γ b : ℝ} (hγ : 0 < γ)
    (hGrowth : ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    (a : Ω → ℝ → ℂ) (g : ℂ) (hInitial : ∀ ω, a ω 0 = 0)
    (hDrive : ∀ ω t, HasDerivAt (a ω)
      (g * demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t) t) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖a ω ((n : ℝ) + 1)‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) * 𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν)) := by
  have hPrim : ∀ ω, Continuous (fun t => ∫ u in (0 : ℝ)..t, X ω u) := fun ω =>
    intervalIntegral.continuous_primitive (fun a b => (hCont ω).intervalIntegrable a b) 0
  have hD : ∀ ω, Continuous (kuboPhaseDipole X ω₀ ω) := by
    intro ω
    unfold kuboPhaseDipole
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add (hPrim ω))))
  exact weak_drive_absorption_rate P (kuboPhaseDipole X ω₀) a (kuboGaussianCovarianceKernel ω₀ C)
    ν g hD (kubo_gaussian_covariance_kernel_integrable ω₀ C hC hγ hGrowth) hInitial hDrive
    (kubo_phase_dipole_kernel_integrable_of_continuous P X ω₀ ν hCont hMeasX)
    (kubo_gaussian_phase_dipole_correlation P X ω₀ C hC hX hCont hCenter hCov)

/-- The exponential covariance `Δ² e^{-|r|/τ}` gives Kubo's exponent
`Δ²τ²(e^{-L/τ} + L/τ - 1)`, so the general kernel reduces to `kuboCovarianceKernel`. -/
theorem kuboGaussianPhaseExponent_exponential (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {L : ℝ} (hL : 0 ≤ L) :
    kuboGaussianPhaseExponent (fun r => Δ ^ 2 * Real.exp (-|r| / τ)) L =
      Δ ^ 2 * τ ^ 2 * (Real.exp (-L / τ) + L / τ - 1) := by
  have hc : Continuous (fun r : ℝ => Δ ^ 2 * Real.exp (-|r| / τ)) := by fun_prop
  have hEven : ∀ r : ℝ, (fun r : ℝ => Δ ^ 2 * Real.exp (-|r| / τ)) (-r) =
      (fun r : ℝ => Δ ^ 2 * Real.exp (-|r| / τ)) r := fun r => by simp only [abs_neg]
  have h2 := double_integral_even _ hc hEven L
  have hR := kubo_covariance_rectangle Δ hτ hL
  have hEq : (∫ u in (0 : ℝ)..L, ∫ v in (0 : ℝ)..L,
      (fun r : ℝ => Δ ^ 2 * Real.exp (-|r| / τ)) (v - u)) =
      ∫ u in Icc 0 L, ∫ v in Icc 0 L, Δ ^ 2 * Real.exp (-|v - u| / τ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
    congr 1
    funext u
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  rw [hEq, hR] at h2
  linarith

/-- For the exponential covariance the general Kubo kernel is `kuboCovarianceKernel`. -/
theorem kuboGaussianCovarianceKernel_exponential (ω₀ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    kuboGaussianCovarianceKernel ω₀ (fun r => Δ ^ 2 * Real.exp (-|r| / τ)) =
      kuboCovarianceKernel ω₀ Δ τ := by
  funext x
  unfold kuboGaussianCovarianceKernel kuboCovarianceKernel kuboRelaxationEnvelope
  rw [kuboGaussianPhaseExponent_exponential Δ hτ (abs_nonneg x)]

/-- The exponential covariance satisfies the linear-growth hypothesis with
`γ = Δ²τ`, `b = Δ²τ²`. -/
theorem kubo_exponential_phase_exponent_growth (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) (L : ℝ)
    (hL : 0 ≤ L) :
    Δ ^ 2 * τ * L - Δ ^ 2 * τ ^ 2 ≤
      kuboGaussianPhaseExponent (fun r => Δ ^ 2 * Real.exp (-|r| / τ)) L := by
  rw [kuboGaussianPhaseExponent_exponential Δ hτ hL]
  have hnon : 0 ≤ Δ ^ 2 * τ ^ 2 * Real.exp (-L / τ) := by positivity
  have hEq : Δ ^ 2 * τ ^ 2 * (Real.exp (-L / τ) + L / τ - 1) =
      Δ ^ 2 * τ ^ 2 * Real.exp (-L / τ) + Δ ^ 2 * τ * L - Δ ^ 2 * τ ^ 2 := by
    field_simp
  linarith

end Coelestis.Spectroscopy
