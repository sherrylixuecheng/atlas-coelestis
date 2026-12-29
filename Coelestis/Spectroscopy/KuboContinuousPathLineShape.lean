import Coelestis.Spectroscopy.KuboParentAssembly

/-!
# SP-13 · Kubo line shape from a continuous Gaussian frequency process

**Theory.** Kubo's stochastic line shape (Kubo 1954): a transition frequency
`ω₀ + X(t)` modulated by a stationary centered Gaussian process with covariance
`Δ² exp(-|t - s|/τ)` gives the dipole correlation
`⟨μ(t) μ(s)*⟩ = exp(iω₀(t - s)) exp(-Δ²τ²(e^{-|t-s|/τ} + |t-s|/τ - 1))`,
and by Wiener–Khinchin the absorption line shape is its Fourier transform.

**Setting.** Probability space `(Ω, P)`, a real process `X ω u` that is a Gaussian
process in Mathlib's sense, centered, with the exponential covariance above
(`τ > 0`), whose sample paths `u ↦ X ω u` are continuous and whose time slices
`ω ↦ X ω u` are measurable. The dipole is the unit-amplitude phase-modulated trace
`kuboPhaseDipole X ω₀`.

**What this removes.** The parent assembly `KuboParentAssembly` reaches the same
conclusions only under
* `hQuad`: a dominated almost-sure quadrature of every translated phase integral,
  with an `L²` envelope;
* `hFirst`, `hPair`: joint integrability of the process and of its products on
  every translated observation window;
* `hPath`: pathwise interval integrability;
* `hMeas`, `hBound`: measurability and an essential bound of the demodulated
  finite-window kernel.
Here all of them follow from continuity of sample paths and measurability of
time slices. The phase increment `∫_s^t X` is the pointwise limit of uniform
Riemann sums; each sum is Gaussian with variance equal to a double Riemann sum
of the covariance, which converges to the square integral because the
exponential covariance is Lipschitz. Dominated convergence of the characteristic
functions then gives the exact Kubo factor without assuming a Gaussian phase.
The kernel has modulus one and is jointly measurable (Carathéodory), which gives
the finite-window integrability.

**Not covered.** Existence of such a process (e.g. a continuous
Ornstein–Uhlenbeck modification) is not constructed; `Δ ≠ 0` is needed for the
`L¹` covariance (for `Δ = 0` the line is a delta function). Quantum detailed
balance and the derivation of the first-order amplitude equation from a
Hamiltonian are outside this version.

Catalogue: SP-13 (parent), building on SP-20, SP-21, SP-22, SP-23.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

namespace Coelestis.Spectroscopy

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

/-- `x ↦ e^{-x}` is `1`-Lipschitz on the nonnegative half-line. -/
private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b with H
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact H hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-(b - a))
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : 0 < Real.exp (-a) := Real.exp_pos _
  have h5 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [h1, abs_of_nonneg (by nlinarith), abs_of_nonpos (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h5)]

/-- The exponential covariance `Δ² e^{-|x|/τ}` is `Δ²/τ`-Lipschitz. -/
private lemma kubo_cov_lipschitz (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    |Δ ^ 2 * Real.exp (-|x| / τ) - Δ ^ 2 * Real.exp (-|y| / τ)| ≤ Δ ^ 2 / τ * |x - y| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg Δ), neg_div, neg_div]
  have h := abs_exp_neg_sub_le (div_nonneg (abs_nonneg x) hτ.le)
    (div_nonneg (abs_nonneg y) hτ.le)
  have h2 : |(|x| / τ) - |y| / τ| ≤ |x - y| / τ := by
    rw [← sub_div, abs_div, abs_of_pos hτ, div_le_div_iff_of_pos_right hτ]
    exact abs_abs_sub_abs_le_abs_sub x y
  calc Δ ^ 2 * |Real.exp (-(|x| / τ)) - Real.exp (-(|y| / τ))|
      ≤ Δ ^ 2 * (|x - y| / τ) := mul_le_mul_of_nonneg_left (h.trans h2) (sq_nonneg Δ)
    _ = Δ ^ 2 / τ * |x - y| := by ring

/-- Uniform double Riemann sums of the exponential covariance converge to twice
the Kubo exponent. -/
private lemma tendsto_kubo_cov_double_sum (Δ : ℝ) {τ L : ℝ} (hτ : 0 < τ) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (L / ((n : ℝ) + 1)) * (L / ((n : ℝ) + 1)) *
        (Δ ^ 2 * Real.exp (-|k * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))| / τ)))
      atTop (𝓝 (2 * (Δ ^ 2 * τ ^ 2 * (Real.exp (-L / τ) + L / τ - 1)))) := by
  set K := Δ ^ 2 / τ with hK_def
  have hK : 0 ≤ K := div_nonneg (sq_nonneg Δ) hτ.le
  set c : ℝ → ℝ := fun x => Δ ^ 2 * Real.exp (-|x| / τ) with hc_def
  have hc : Continuous c := by rw [hc_def]; fun_prop
  set G : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..L, c (v - u) with hG_def
  have hGLip : ∀ u u', |G u - G u'| ≤ L * K * |u - u'| := by
    intro u u'
    rw [hG_def]
    dsimp only
    rw [← intervalIntegral.integral_sub (f := fun v => c (v - u)) (g := fun v => c (v - u'))
      ((hc.comp (continuous_sub_right u)).intervalIntegrable _ _)
      ((hc.comp (continuous_sub_right u')).intervalIntegrable _ _)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := L) (C := K * |u - u'|)
      (f := fun v => c (v - u) - c (v - u')) (fun v _ => by
        rw [Real.norm_eq_abs]
        have := kubo_cov_lipschitz Δ hτ (v - u) (v - u')
        rw [show v - u - (v - u') = u' - u by ring, abs_sub_comm u' u] at this
        exact this)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hL] at hb
    linarith
  have hGc : Continuous G := by
    rw [hG_def]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => c (v - u)) (by fun_prop) 0 L
  set I : ℝ := ∫ u in (0 : ℝ)..L, G u with hI_def
  have hI : I = 2 * (Δ ^ 2 * τ ^ 2 * (Real.exp (-L / τ) + L / τ - 1)) := by
    rw [← kubo_covariance_rectangle Δ hτ hL, hI_def, hG_def, hc_def]
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
    congr 1
    funext u
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  rw [← hI]
  have hbound : ∀ n : ℕ, ‖(∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (L / ((n : ℝ) + 1)) * (L / ((n : ℝ) + 1)) *
        (Δ ^ 2 * Real.exp (-|k * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))| / τ))) - I‖
      ≤ 2 * L ^ 2 * K * (L / ((n : ℝ) + 1)) := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set h := L / ((n : ℝ) + 1) with hh_def
    have hh : 0 ≤ h := div_nonneg hL hn1.le
    have hnh : ((n + 1 : ℕ) : ℝ) * h = L := by rw [hh_def]; push_cast; field_simp
    have hcell : ∀ k : ℕ, ∀ u ∈ Icc ((0 : ℝ) + k * h) (0 + (k + 1) * h),
        |u - (0 + k * h)| ≤ h := by
      intro k u hu
      rw [abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.2]
    have hInner : ∀ j : ℕ, |(∑ k ∈ Finset.range (n + 1), h * c (k * h - j * h)) -
        G (j * h)| ≤ L * K * h := by
      intro j
      have hR := riemann_sum_sub_integral_le (fun v => c (v - j * h))
        (hc.comp (continuous_id.sub continuous_const)) 0 h (K * h) hh (n + 1)
        (fun k _ u hu => by
          have hl := kubo_cov_lipschitz Δ hτ (u - j * h) (0 + k * h - j * h)
          have hcu := hcell k u hu
          rw [show u - j * h - (0 + k * h - j * h) = u - (0 + k * h) by ring] at hl
          calc |c (u - j * h) - c (0 + k * h - j * h)| ≤ K * |u - (0 + k * h)| := hl
            _ ≤ K * h := mul_le_mul_of_nonneg_left hcu hK)
      simp only [zero_add] at hR
      rw [hnh] at hR
      refine le_of_le_of_eq hR ?_
      ring
    have hOuter : |(∑ j ∈ Finset.range (n + 1), h * G (j * h)) - I| ≤ L * (L * K * h) := by
      have hR := riemann_sum_sub_integral_le G hGc 0 h (L * K * h) hh (n + 1)
        (fun k _ u hu => by
          have hcu := hcell k u hu
          calc |G u - G (0 + k * h)| ≤ L * K * |u - (0 + k * h)| := hGLip _ _
            _ ≤ L * K * h := mul_le_mul_of_nonneg_left hcu (mul_nonneg hL hK))
      simp only [zero_add] at hR
      rw [hnh] at hR
      exact hR
    have hSplit : (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        h * h * (Δ ^ 2 * Real.exp (-|k * h - j * h| / τ))) - I =
        (∑ j ∈ Finset.range (n + 1),
          h * ((∑ k ∈ Finset.range (n + 1), h * c (k * h - j * h)) - G (j * h))) +
        ((∑ j ∈ Finset.range (n + 1), h * G (j * h)) - I) := by
      have hTerm : ∀ j : ℕ, (∑ k ∈ Finset.range (n + 1),
          h * h * (Δ ^ 2 * Real.exp (-|k * h - j * h| / τ))) =
          h * ((∑ k ∈ Finset.range (n + 1), h * c (k * h - j * h)) - G (j * h)) +
            h * G (j * h) := by
        intro j
        rw [mul_sub, Finset.mul_sum, sub_add_cancel]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hc_def]; ring
      simp_rw [hTerm, Finset.sum_add_distrib]
      ring
    have hFirst : |∑ j ∈ Finset.range (n + 1),
        h * ((∑ k ∈ Finset.range (n + 1), h * c (k * h - j * h)) - G (j * h))|
        ≤ L * (L * K * h) := by
      calc _ ≤ ∑ j ∈ Finset.range (n + 1),
            |h * ((∑ k ∈ Finset.range (n + 1), h * c (k * h - j * h)) - G (j * h))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (n + 1), h * (L * K * h) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg hh]
            exact mul_le_mul_of_nonneg_left (hInner j) hh
        _ = L * (L * K * h) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← hnh]
    rw [Real.norm_eq_abs, hSplit]
    calc _ ≤ L * (L * K * h) + L * (L * K * h) := (abs_add_le _ _).trans (add_le_add hFirst hOuter)
      _ = 2 * L ^ 2 * K * h := by ring
  have hZero : Tendsto (fun n : ℕ => 2 * L ^ 2 * K * (L / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * L ^ 2 * K * L)
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    ring
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) hbound hZero)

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

/-- Kubo's dephasing factor for the phase increment of a centered Gaussian frequency
process with exponential covariance and continuous sample paths. The Gaussian law of
the increment, its quadrature and its integrability are derived, not assumed. -/
theorem kubo_continuous_increment_dephasing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    {s t : ℝ} (hst : s ≤ t) :
    (∫ ω, Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) ∂P) =
      (Real.exp (-(Δ ^ 2 * τ ^ 2 * (Real.exp (-(t - s) / τ) + (t - s) / τ - 1))) : ℂ) := by
  have hL : 0 ≤ t - s := sub_nonneg.mpr hst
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
      h n * h n * (Δ ^ 2 * Real.exp (-|k * h n - j * h n| / τ)) := by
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
    ring
  have hChar : ∀ n, (∫ ω, Complex.exp (Complex.I * (S n ω : ℂ)) ∂P) =
      (Real.exp (-(Var[S n; P] / 2)) : ℂ) := fun n =>
    integral_exp_I_of_gaussian P (S n) (hGauss n) (hMean n)
  have hVarLim : Tendsto (fun n => Var[S n; P]) atTop
      (𝓝 (2 * (Δ ^ 2 * τ ^ 2 * (Real.exp (-(t - s) / τ) + (t - s) / τ - 1)))) := by
    simp_rw [hVar]
    exact tendsto_kubo_cov_double_sum Δ hτ hL
  have hRight : Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * (S n ω : ℂ)) ∂P)) atTop
      (𝓝 (Real.exp (-(Δ ^ 2 * τ ^ 2 * (Real.exp (-(t - s) / τ) + (t - s) / τ - 1))) : ℂ)) := by
    simp_rw [hChar]
    have h2 : Tendsto (fun n => (Real.exp (-(Var[S n; P] / 2)) : ℂ)) atTop
        (𝓝 (Real.exp (-(2 * (Δ ^ 2 * τ ^ 2 * (Real.exp (-(t - s) / τ) + (t - s) / τ - 1)) / 2))
          : ℂ)) :=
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

/-- Two-time correlation of the phase-modulated dipole for a continuous Gaussian
frequency process: the stationary Kubo covariance kernel at the lag `t - s`. -/
theorem kubo_phase_dipole_correlation_of_continuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
      kuboCovarianceKernel ω₀ Δ τ (t - s) := by
  have hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b :=
    fun ω a b => (hCont ω).intervalIntegrable a b
  have hOrdered (t s : ℝ) (hst : s ≤ t) :
      (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
        Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) *
          (Real.exp (-(Δ ^ 2 * τ ^ 2 *
            (Real.exp (-(t - s) / τ) + (t - s) / τ - 1))) : ℂ) := by
    have hProduct (ω : Ω) :
        kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) =
          Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) *
            Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) := by
      rw [kubo_phase_dipole_product X ω₀ hPath, Complex.ofReal_add, mul_add, Complex.exp_add]
    simp_rw [hProduct]
    rw [integral_const_mul,
      kubo_continuous_increment_dephasing P X hX hCont Δ hτ hCenter hCov hst]
  unfold kuboCovarianceKernel kuboRelaxationEnvelope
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

/-- Carathéodory: continuous in time and measurable in the sample gives joint measurability. -/
private lemma measurable_of_continuous_of_measurable_slices {Ω : Type*} [MeasurableSpace Ω]
    (D : Ω → ℝ → ℂ) (hc : ∀ ω, Continuous (D ω)) (hm : ∀ t, Measurable fun ω => D ω t) :
    Measurable (fun p : Ω × ℝ => D p.1 p.2) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t ω => D ω t) hc hm).comp
    measurable_swap

/-- Joint measurability of the finite-window demodulated kernel. -/
private lemma measurable_demodulated_kernel {Ω : Type*} [MeasurableSpace Ω]
    (D : Ω → ℝ → ℂ) (hD : Measurable (fun p : Ω × ℝ => D p.1 p.2)) (ν : ℝ) :
    Measurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2)) := by
  have hPhaseMeas : Measurable (fun t : ℝ => dipolePeriodogramPhase ν t) := by
    unfold dipolePeriodogramPhase
    exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (↑(-2 * Real.pi * t * ν) * Complex.I)).measurable
  have hT1 : Measurable (fun p : Ω × (ℝ × ℝ) => (p.1, p.2.1)) := by fun_prop
  have hT2 : Measurable (fun p : Ω × (ℝ × ℝ) => (p.1, p.2.2)) := by fun_prop
  have h1 : Measurable (fun p : Ω × (ℝ × ℝ) => demodulatedDipole D ν p.1 p.2.1) :=
    (hPhaseMeas.comp (measurable_fst.comp measurable_snd)).mul (hD.comp hT1)
  have h2 : Measurable (fun p : Ω × (ℝ × ℝ) => demodulatedDipole D ν p.1 p.2.2) :=
    (hPhaseMeas.comp (measurable_snd.comp measurable_snd)).mul (hD.comp hT2)
  exact h1.mul (Complex.continuous_conj.measurable.comp h2)

/-- The phase-modulated dipole is jointly measurable in sample and time. -/
private lemma measurable_kuboPhaseDipole {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ → ℝ) (ω₀ : ℝ)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u) :
    Measurable (fun p : Ω × ℝ => kuboPhaseDipole X ω₀ p.1 p.2) := by
  have hPrim : ∀ ω, Continuous (fun t => ∫ u in (0 : ℝ)..t, X ω u) := fun ω =>
    intervalIntegral.continuous_primitive (fun a b => (hCont ω).intervalIntegrable a b) 0
  have hSumMeas : ∀ (a b : ℝ) (n : ℕ), Measurable (fun ω => ∑ k ∈ Finset.range (n + 1),
      ((b - a) / ((n : ℝ) + 1)) * X ω (a + k * ((b - a) / ((n : ℝ) + 1)))) :=
    fun a b n => Finset.measurable_sum _ (fun k _ => (hMeasX _).const_mul _)
  have hIncMeas : ∀ a b : ℝ, a ≤ b → Measurable (fun ω => ∫ u in a..b, X ω u) := fun a b hab =>
    measurable_of_tendsto_metrizable (hSumMeas a b)
      (tendsto_pi_nhds.mpr fun ω => tendsto_riemann_sum (X ω) (hCont ω) hab)
  have hPhiMeas : ∀ t, Measurable (fun ω => ∫ u in (0 : ℝ)..t, X ω u) := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact hIncMeas 0 t ht
    · have hEq : (fun ω => ∫ u in (0 : ℝ)..t, X ω u) = fun ω => -∫ u in t..0, X ω u := by
        funext ω; exact intervalIntegral.integral_symm _ _
      rw [hEq]
      exact (hIncMeas t 0 ht).neg
  have hDcont : ∀ ω, Continuous (fun t => kuboPhaseDipole X ω₀ ω t) := by
    intro ω
    unfold kuboPhaseDipole
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add (hPrim ω))))
  have hDmeasT : ∀ t, Measurable (fun ω => kuboPhaseDipole X ω₀ ω t) := by
    intro t
    unfold kuboPhaseDipole
    exact Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_const.add (hPhiMeas t))))
  exact measurable_of_continuous_of_measurable_slices (kuboPhaseDipole X ω₀) hDcont hDmeasT

/-- The demodulated phase-modulated dipole has unit modulus. -/
private lemma norm_demodulated_kuboPhaseDipole {Ω : Type*} (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ)
    (ω : Ω) (t : ℝ) : ‖demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ = 1 := by
  unfold demodulatedDipole dipolePeriodogramPhase kuboPhaseDipole
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The finite-window demodulated kernel of the phase-modulated dipole is integrable,
from continuity of sample paths and measurability of time slices. -/
theorem kubo_phase_dipole_kernel_integrable_of_continuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (n : ℕ) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))) := by
  refine demodulated_dipole_kernel_integrable_of_bound _ (kuboPhaseDipole X ω₀) ν 1
    (measurable_demodulated_kernel (kuboPhaseDipole X ω₀)
      (measurable_kuboPhaseDipole X ω₀ hCont hMeasX) ν).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul, Complex.norm_conj, norm_demodulated_kuboPhaseDipole,
    norm_demodulated_kuboPhaseDipole, one_mul]

/-- Kubo/Wiener–Khinchin line shape for a continuous Gaussian frequency process: the
normalized expected periodogram of the phase-modulated dipole converges to the Fourier
transform of the Kubo covariance kernel, which is real and nonnegative. -/
theorem kubo_line_shape_and_spectrum_of_continuous_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ) (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) ∧
      (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).im = 0 ∧
      0 ≤ (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).re := by
  have hC := kubo_gaussian_covariance_integrable ω₀ Δ τ hΔ hτ
  have hJoint := kubo_phase_dipole_kernel_integrable_of_continuous P X ω₀ ν hCont hMeasX
  have hStat := kubo_phase_dipole_correlation_of_continuous P X ω₀ Δ hτ hX hCont hCenter hCov
  exact ⟨kubo_relaxation_line_shape P X ω₀ ν Δ τ hC hJoint hStat,
    stationary_dipole_spectrum_nonnegative P (kuboPhaseDipole X ω₀)
      (kuboCovarianceKernel ω₀ Δ τ) ν hC hJoint hStat⟩

/-- Weak-drive absorption rate of the Kubo phase-modulated dipole: for the first-order
rotating-wave amplitude equation with zero initial amplitude, the mean transition
probability per unit time converges to the squared coupling times the Fourier transform
of the Kubo covariance kernel. -/
theorem kubo_weak_drive_absorption_of_continuous_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ) (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (a : Ω → ℝ → ℂ) (g : ℂ) (hInitial : ∀ ω, a ω 0 = 0)
    (hDrive : ∀ ω t, HasDerivAt (a ω)
      (g * demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t) t) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖a ω ((n : ℝ) + 1)‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) * 𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) := by
  have hPrim : ∀ ω, Continuous (fun t => ∫ u in (0 : ℝ)..t, X ω u) := fun ω =>
    intervalIntegral.continuous_primitive (fun a b => (hCont ω).intervalIntegrable a b) 0
  have hD : ∀ ω, Continuous (kuboPhaseDipole X ω₀ ω) := by
    intro ω
    unfold kuboPhaseDipole
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add (hPrim ω))))
  exact weak_drive_absorption_rate P (kuboPhaseDipole X ω₀) a (kuboCovarianceKernel ω₀ Δ τ)
    ν g hD (kubo_gaussian_covariance_integrable ω₀ Δ τ hΔ hτ) hInitial hDrive
    (kubo_phase_dipole_kernel_integrable_of_continuous P X ω₀ ν hCont hMeasX)
    (kubo_phase_dipole_correlation_of_continuous P X ω₀ Δ hτ hX hCont hCenter hCov)

end Coelestis.Spectroscopy
