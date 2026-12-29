import Coelestis.AdvancedQuantum.JostExponentialDecayLevinson

/-!
# QA-07 · Levinson's theorem for short-range s-wave potentials (`∫ r|V| < ∞`)

**Theory.** For the s-wave radial equation `-φ'' + V φ = k² φ` on `[0, ∞)` with a potential that
is only short-range, `∫₀^∞ r |V(r)| dr < ∞` (no exponential decay), let
`F = jostFunctionInf V` be the limit of the cut-off Jost functions (`JostExponentialDecay`,
normalised so that the free Jost function is `-1`). Then:
* the limit exists on the closed upper half-plane, uniformly there, with the rate
  `|F - F_R| ≤ e^P (P - ∫₀ᴿ r|V|)`, `P = ∫₀^∞ r|V|`;
* `F` is continuous on `Im k ≥ 0`, holomorphic on `Im k > 0`, and `F → -1` at high energy;
* for real `V`: `F(-k̄) = conj F(k)`, `|F(k)|² ≥ exp(-(∫₀¹|V| + P)/|k|)` for real `k ≠ 0`,
  every zero with `Im k > 0` is `iκ` (and `κ² ≤ M` for any `M ≥ -V`), and it is simple;
* at a zero `iκ`, `κ > 0`, the regular solution decays like `e^{-κ r}` uniformly in the cut-off
  (complex `V` allowed);
* **non-exceptional case** `F(0) ≠ 0`: finitely many zeros in the closed upper half-plane, and
  **Levinson's theorem** `θ(∞) - θ(0+) = π N` for any continuous argument `θ` of `F` on `(0, ∞)`.

**Setting and assumptions** (explicit hypotheses): `V : ℝ → ℂ` continuous on `[0, ∞)`,
`IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)`; `Im V = 0` where stated; `F(0) ≠ 0` for the
finiteness and the count. s-wave only.

**Proof sketch.**
* Gronwall (`regularSolution_norm_le_gronwall`) gives `|φ_R(k, s)| ≤ s e^{Im k s} e^P` for every cut-off, so
  `|F_{R'} - F_R| = |∫_R^{R'} e^{iks} V φ| ≤ e^P ∫_R^{R'} s|V|` on `Im k ≥ 0`: uniform Cauchy
  estimate. Continuity, holomorphy, the high-energy limit, the reflection symmetry and the
  real-axis energy bound (`jostFunction_norm_sq_ge`) pass to the uniform limit.
* A second Gronwall bound with the kernel `|sin(k x)/k| ≤ e^{|Im k| x}/|k|` gives
  `|φ(k, s)| ≤ e^{|Im k| s} |k|⁻¹ exp(∫₀ˢ|V|/|k|)`, with no factor `s`.
* Decay at `F(iκ) = 0`: write `2κ φ = (φ' + κφ) + (κφ - φ')`, with `φ' + κφ = -e^{κs} F_s(iκ)`,
  `F_s(iκ) = ∫_s^∞ e^{-κt} V φ`, and `((κφ - φ') e^{κs})' = -e^{κs} V φ`. In the weight
  `w_R(s) = e^{κ|s-R| - κR}` (log-Lipschitz with constant `κ`) a bound `|φ| ≤ M w_R` beyond a
  point `r₁` with `∫_{r₁}^∞ r|V| ≤ κ/2` improves to `|φ| ≤ (D + M/2) w_R`; iterating from the
  a priori bound and taking `R = s` gives `|φ(s)| ≤ 2D e^{-κs}`.
* Simplicity: the derivative identity (`jostFunction_deriv_identity`) at `iκ`, with the decay,
  `R e^{2κR} |F_R(iκ)| ≤ A ∫_R^∞ r|V| → 0`, and the Cauchy estimate for `∂ₖφ(R)` on a circle of
  radius `1/R` (bounded by `c R e^{κR}`), forces `∫₀ᴿ φ² → 0`; but `∫₀¹ φ² > 0`.
* Zeros on the imaginary axis: Hurwitz on a small disc inside the open upper half-plane, where the
  convergence is uniform, plus QA-44 for the cut-offs.
* Finiteness when `F(0) ≠ 0`: the zeros lie in a compact set; an accumulation point is a zero
  (continuity on the closed half-plane); it is not real (no real zeros, `F(0) ≠ 0`) and not in the
  open half-plane (identity theorem).
* Count: the round-2 winding argument (`JostLevinson`), copied here with differentiability required
  only at the zeros (all in the open half-plane) and continuity on the closed half-plane.

**Not covered.** The exceptional case `F(0) = 0` (threshold behaviour `F(k) ~ c k`, finiteness of
the bound states and the `π/2` term; for `∫ r|V| < ∞` this needs the small-`k` analysis of the
Jost solution, Aktosun–Klaus–Weder arXiv:1105.1794 §6 [UNVERIFIED locations]), Bargmann's bound,
higher partial waves, the Jost solution `f(k, r)` itself.

Catalogue: QA-07.32–QA-07.40 (drafts). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-! ### Helper lemmas -/

private lemma jsr_clamped_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : Continuous (clampedPotential R V) :=
  hV.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun s => clampedPotential_arg_mem hR s)

private lemma jsr_clamped_eq {R : ℝ} {V : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc 0 R) :
    clampedPotential R V s = V s := by
  simp only [clampedPotential, min_eq_right hs.2, max_eq_right hs.1]

private lemma jsr_phi_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) : Continuous (regularSolution R V k) :=
  continuous_iff_continuousAt.mpr fun r =>
    (regularSolution_hasDerivAt R V hR hV k r).1.continuousAt

private lemma jsr_phid_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) : Continuous (regularSolutionDeriv R V k) :=
  continuous_iff_continuousAt.mpr fun r =>
    (regularSolution_hasDerivAt R V hR hV k r).2.continuousAt

private lemma jsr_ii {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (fun s => s * ‖V s‖) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ((continuousOn_id.mul hV.norm).mono ?_)
  intro x hx
  rw [Set.mem_uIcc] at hx
  show 0 ≤ x
  rcases hx with h | h <;> linarith [h.1]

private lemma jsr_iiV {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (fun s => ‖V s‖) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable (hV.norm.mono ?_)
  intro x hx
  rw [Set.mem_uIcc] at hx
  show 0 ≤ x
  rcases hx with h | h <;> linarith [h.1]

/-- `∫₀ᵇ s|V| ≤ ∫₀^∞ s|V|`. -/
private lemma jsr_int_le_P {V : ℝ → ℂ} (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, s * ‖V s‖ ≤ ∫ s in Ioi (0 : ℝ), s * ‖V s‖ := by
  rw [intervalIntegral.integral_of_le hb]
  refine MeasureTheory.setIntegral_mono_set hInt ?_
    (MeasureTheory.ae_of_all _ fun x (hx : x ∈ Ioc (0 : ℝ) b) =>
      (Ioc_subset_Ioi_self hx : x ∈ Ioi (0 : ℝ)))
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
    (MeasureTheory.ae_of_all _ fun s (hs : 0 < s) => ?_)
  exact mul_nonneg hs.le (norm_nonneg _)

private lemma jsr_P_nonneg {V : ℝ → ℂ} (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    0 ≤ ∫ s in Ioi (0 : ℝ), s * ‖V s‖ := by
  have h := jsr_int_le_P hInt le_rfl
  simpa using h

/-- `∫ₐᵇ s|V| ≤ P - ∫₀ᵃ s|V|` for `0 ≤ a ≤ b`. -/
private lemma jsr_tail_le {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, s * ‖V s‖ ≤
      (∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..a, s * ‖V s‖ := by
  have h := intervalIntegral.integral_interval_sub_left (jsr_ii hV le_rfl (ha.trans hab))
    (jsr_ii hV le_rfl ha)
  have h2 := jsr_int_le_P hInt (ha.trans hab)
  linarith

private lemma jsr_tail_nonneg {V : ℝ → ℂ} (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..a, s * ‖V s‖ := by
  linarith [jsr_int_le_P hInt ha]

private lemma jsr_tail_tendsto {V : ℝ → ℂ} (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    Tendsto (fun R : ℝ => (∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..R, s * ‖V s‖)
      atTop (𝓝 0) := by
  have h := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := MeasureTheory.volume) 0
    hInt tendsto_id
  have h2 := h.const_sub (∫ s in Ioi (0 : ℝ), s * ‖V s‖)
  rw [sub_self] at h2
  exact h2

/-- `∫ₐᵇ |V| ≤ (P - ∫₀ᵃ s|V|)/a` for `0 < a ≤ b`. -/
private lemma jsr_mass_tail {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, ‖V s‖ ≤
      ((∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..a, s * ‖V s‖) / a := by
  have h1 : ∫ s in a..b, ‖V s‖ ≤ ∫ s in a..b, a⁻¹ * (s * ‖V s‖) := by
    refine intervalIntegral.integral_mono_on hab (jsr_iiV hV ha.le (ha.le.trans hab))
      ((jsr_ii hV ha.le (ha.le.trans hab)).const_mul _) fun s hs => ?_
    have hs0 : 0 < s := ha.trans_le hs.1
    rw [← mul_assoc]
    have : 1 ≤ a⁻¹ * s := by rw [← div_eq_inv_mul, le_div_iff₀ ha]; linarith [hs.1]
    nlinarith [norm_nonneg (V s)]
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := jsr_tail_le hV hInt ha.le hab
  rw [div_eq_inv_mul]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ha.le))

/-- `∫₀ᴿ |V| ≤ ∫₀¹ |V| + P`. -/
private lemma jsr_mass_le {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {R : ℝ} (hR : 0 ≤ R) :
    ∫ s in (0 : ℝ)..R, ‖V s‖ ≤ (∫ s in (0 : ℝ)..1, ‖V s‖) + ∫ s in Ioi (0 : ℝ), s * ‖V s‖ := by
  have hP := jsr_P_nonneg hInt
  rcases le_total R 1 with h | h
  · have := intervalIntegral.integral_mono_interval (c := 0) (d := 1) le_rfl hR h
      (MeasureTheory.ae_of_all _ fun x => norm_nonneg (V x)) (jsr_iiV hV le_rfl zero_le_one)
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (jsr_iiV hV le_rfl zero_le_one) (jsr_iiV hV zero_le_one hR)
    have h2 := jsr_mass_tail hV hInt one_pos h
    have h3 := jsr_int_le_P hInt zero_le_one
    have h4 : 0 ≤ ∫ s in (0 : ℝ)..1, s * ‖V s‖ :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs => mul_nonneg hs.1 (norm_nonneg _)
    rw [div_one] at h2
    linarith

/-- `F_{R'} - F_R = -∫_R^{R'} e^{iks} V φ_{R'}` for `0 ≤ R ≤ R'`. -/
private lemma jsr_jost_sub_eq {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) (k : ℂ) {R R' : ℝ}
    (hR : 0 ≤ R) (hRR : R ≤ R') :
    jostFunction R' V k - jostFunction R V k =
      -∫ s in R..R', exp (I * k * s) * V s * regularSolution R' V k s := by
  have hR' : 0 ≤ R' := hR.trans hRR
  have hVR' : ContinuousOn V (Icc 0 R') := hV.mono Icc_subset_Ici_self
  have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
  let g : ℝ → ℂ := fun s => exp (I * k * s) * V s * regularSolution R' V k s
  have hgc : ContinuousOn g (Icc 0 R') := by
    have h1 : Continuous (regularSolution R' V k) := jsr_phi_continuous hR' hVR' k
    have h2 : Continuous fun s : ℝ => exp (I * k * s) := by fun_prop
    exact (h2.continuousOn.mul hVR').mul h1.continuousOn
  have hF' := jostFunction_eq_neg_one_sub_integral R' V hR' hVR' k
  have hF := jostFunction_eq_neg_one_sub_integral R V hR hVR k
  have hcongr : (∫ s in (0 : ℝ)..R, exp (I * k * s) * V s * regularSolution R V k s) =
      ∫ s in (0 : ℝ)..R, g s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hR] at hs
    simp only [g, (regularSolution_eq_of_le V hR hRR hVR' k hs).1]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (ContinuousOn.intervalIntegrable_of_Icc hR (hgc.mono (Icc_subset_Icc_right hRR)))
    (ContinuousOn.intervalIntegrable_of_Icc hRR (hgc.mono (Icc_subset_Icc_left hR)))
  rw [hF', hF, hcongr]
  change -1 - (∫ s in (0 : ℝ)..R', g s) - (-1 - ∫ s in (0 : ℝ)..R, g s) = -∫ s in R..R', g s
  rw [← hsplit]; ring

private lemma jsr_norm_sin_le (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  have h : ‖(2 : ℂ) * sin z‖ ≤ Real.exp z.im + Real.exp (-z.im) := by
    rw [two_sin, norm_mul, Complex.norm_I, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.norm_exp]
    have e1 : (-z * I).re = z.im := by simp
    have e2 : (z * I).re = -z.im := by simp
    rw [e1, e2]
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  have h1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have h3 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

private lemma jsr_norm_sin_div_le (k : ℂ) (_hk : k ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    ‖sin (k * x) / k‖ ≤ Real.exp (|k.im| * x) / ‖k‖ := by
  rw [norm_div]
  refine div_le_div_of_nonneg_right ((jsr_norm_sin_le _).trans (le_of_eq ?_)) (norm_nonneg _)
  have : (k * (x : ℂ)).im = k.im * x := by simp
  rw [this, abs_mul, abs_of_nonneg hx]

/-! ### A Gronwall bound without the factor `r` -/

private lemma jsr_gronwall_ne (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) (hk : k ≠ 0) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤
      Real.exp (|k.im| * r) / ‖k‖ * Real.exp ((∫ s in (0 : ℝ)..r, ‖V s‖) / ‖k‖) := by
  set a := |k.im| with ha
  set m := ‖k‖ with hm
  have hm0 : 0 < m := norm_pos_iff.mpr hk
  have hP : Continuous (clampedPotential R V) := jsr_clamped_continuous hR hV
  have hφc : Continuous (regularSolution R V k) := jsr_phi_continuous hR hV k
  let ψ : ℝ → ℝ := fun t => ‖regularSolution R V k t‖ * Real.exp (-(a * t))
  have hψc : Continuous ψ := by fun_prop
  let w : ℝ → ℝ := fun t => ‖clampedPotential R V t‖
  have hwc : Continuous w := by fun_prop
  let J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s * ψ s
  let Wf : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s / m
  have hφeq : ∀ t, ‖regularSolution R V k t‖ = ψ t * Real.exp (a * t) := by
    intro t
    simp only [ψ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hA : ∀ t ∈ Icc 0 R, ψ t ≤ (1 + J t) / m := by
    intro t ht
    have hvol := regularSolution_volterra R V hR hV k hk t ht
    have h1 : ‖sin (k * t) / k‖ ≤ Real.exp (a * t) / m := jsr_norm_sin_div_le k hk ht.1
    have h2 : ‖∫ s in (0 : ℝ)..t, sin (k * ((t : ℂ) - (s : ℂ))) / k * V s *
        regularSolution R V k s‖ ≤ ∫ s in (0 : ℝ)..t, Real.exp (a * t) / m * (w s * ψ s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs => ?_) ?_
      · have hsI : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hsin := jsr_norm_sin_div_le k hk (x := t - s) (by linarith [hs.2])
        push_cast at hsin
        rw [norm_mul, norm_mul]
        have hVs : ‖V s‖ = w s := by simp only [w, jsr_clamped_eq hsI]
        rw [hVs, hφeq s]
        have hw0 : 0 ≤ w s := norm_nonneg _
        have hψ0 : 0 ≤ ψ s := by positivity
        have hes : 0 ≤ ψ s * Real.exp (a * s) := by positivity
        calc ‖sin (k * ((t : ℂ) - (s : ℂ))) / k‖ * w s * (ψ s * Real.exp (a * s))
            ≤ (Real.exp (a * (t - s)) / m) * w s * (ψ s * Real.exp (a * s)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsin hw0) hes
          _ = Real.exp (a * t) / m * (w s * ψ s) := by
              rw [show a * t = a * (t - s) + a * s by ring, Real.exp_add]; ring
      · exact (by fun_prop : Continuous fun s => Real.exp (a * t) / m * (w s * ψ s)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 : ‖regularSolution R V k t‖ ≤
        Real.exp (a * t) / m + Real.exp (a * t) / m * J t := by
      rw [hvol]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [hφeq t] at h3
    have hpos := Real.exp_pos (a * t)
    have h4 : ψ t * Real.exp (a * t) ≤ (1 + J t) / m * Real.exp (a * t) := by
      have e : Real.exp (a * t) / m + Real.exp (a * t) / m * J t =
          (1 + J t) / m * Real.exp (a * t) := by ring
      linarith
    exact le_of_mul_le_mul_right h4 hpos
  have hJd : ∀ t, HasDerivAt J (w t * ψ t) t := fun t =>
    ((hwc.mul hψc).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hWd : ∀ t, HasDerivAt Wf (w t / m) t := fun t =>
    ((hwc.div_const m).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hhd : ∀ t, HasDerivAt (fun t => (1 + J t) * Real.exp (-Wf t))
      ((w t * ψ t) * Real.exp (-Wf t) + (1 + J t) * (Real.exp (-Wf t) * (-(w t / m)))) t :=
    fun t => ((hJd t).const_add 1).mul ((hWd t).neg.exp)
  have hanti : AntitoneOn (fun t => (1 + J t) * Real.exp (-Wf t)) (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
      (fun t _ => (hhd t).continuousAt.continuousWithinAt) (fun t _ => (hhd t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hAt := hA t (Ioo_subset_Icc_self ht)
    have hw0 : 0 ≤ w t := norm_nonneg _
    have he := Real.exp_pos (-Wf t)
    have h5 : w t * ψ t ≤ w t * ((1 + J t) / m) := mul_le_mul_of_nonneg_left hAt hw0
    have h6 := mul_le_mul_of_nonneg_right h5 he.le
    have h7 : (1 + J t) * (Real.exp (-Wf t) * (-(w t / m))) =
        -(w t * ((1 + J t) / m) * Real.exp (-Wf t)) := by ring
    rw [h7]
    linarith
  have hle := hanti ⟨le_rfl, hR⟩ hr hr.1
  simp only [J, Wf, intervalIntegral.integral_same, add_zero, neg_zero, Real.exp_zero,
    mul_one] at hle
  have hJle : 1 + J r ≤ Real.exp (Wf r) := by
    have h7 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (Wf r)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h7
  have hWeq : Wf r = (∫ s in (0 : ℝ)..r, ‖V s‖) / m := by
    simp only [Wf]
    rw [intervalIntegral.integral_div]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.1] at hs
    simp only [w, jsr_clamped_eq (⟨hs.1, hs.2.trans hr.2⟩ : s ∈ Icc 0 R)]
  rw [hφeq r, ← hWeq]
  have hψr : ψ r ≤ Real.exp (Wf r) / m :=
    (hA r hr).trans (div_le_div_of_nonneg_right hJle hm0.le)
  calc ψ r * Real.exp (a * r) ≤ Real.exp (Wf r) / m * Real.exp (a * r) :=
        mul_le_mul_of_nonneg_right hψr (Real.exp_pos _).le
    _ = Real.exp (a * r) / m * Real.exp (Wf r) := by ring

/-- Gronwall bound with the kernel `|sin(k x)/k| ≤ e^{|Im k| x}/|k|`: for `k ≠ 0`,
`|φ(k, r)| ≤ e^{|Im k| r} |k|⁻¹ exp((∫₀ʳ |V|)/|k|)` on `[0, R]`. -/
theorem regularSolution_norm_le_inv_norm (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (hk : k ≠ 0) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤
      Real.exp (|k.im| * r) / ‖k‖ * Real.exp ((∫ s in (0 : ℝ)..r, ‖V s‖) / ‖k‖) :=
  jsr_gronwall_ne R V hR hV k hk r hr

/-! ### Existence and uniform convergence on the closed upper half-plane -/

/-- **Uniform Cauchy estimate.** For `∫₀^∞ r|V| < ∞`, `Im k ≥ 0` and `0 ≤ R ≤ R'`,
`|F_{R'}(k) - F_R(k)| ≤ e^P (P - ∫₀ᴿ r|V|)` with `P = ∫₀^∞ r|V|`. -/
theorem jostFunction_sub_norm_le_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) (k : ℂ) (hk : 0 ≤ k.im) {R R' : ℝ}
    (hR : 0 ≤ R) (hRR : R ≤ R') :
    ‖jostFunction R' V k - jostFunction R V k‖ ≤
      Real.exp (∫ s in Ioi (0 : ℝ), s * ‖V s‖) *
        ((∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..R, s * ‖V s‖) := by
  set P := ∫ s in Ioi (0 : ℝ), s * ‖V s‖ with hPdef
  have hR' : 0 ≤ R' := hR.trans hRR
  rw [jsr_jost_sub_eq hV k hR hRR, norm_neg]
  have hbound : ∀ s ∈ Ioc R R', ‖exp (I * k * s) * V s * regularSolution R' V k s‖ ≤
      Real.exp P * (s * ‖V s‖) := by
    intro s hs
    have hs0 : 0 ≤ s := hR.trans hs.1.le
    have hφ := regularSolution_norm_le_gronwall R' V hR' (hV.mono Icc_subset_Ici_self) k s
      ⟨hs0, hs.2⟩
    have hW := jsr_int_le_P hInt hs0
    rw [abs_of_nonneg hk] at hφ
    have hφ' : ‖regularSolution R' V k s‖ ≤ s * Real.exp (k.im * s) * Real.exp P :=
      hφ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW)
        (mul_nonneg hs0 (Real.exp_pos _).le))
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (I * k * (s : ℂ)).re = -(k.im * s) := by simp
    rw [hre]
    calc Real.exp (-(k.im * s)) * ‖V s‖ * ‖regularSolution R' V k s‖
        ≤ Real.exp (-(k.im * s)) * ‖V s‖ * (s * Real.exp (k.im * s) * Real.exp P) :=
          mul_le_mul_of_nonneg_left hφ' (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = Real.exp P * (s * ‖V s‖) * (Real.exp (-(k.im * s)) * Real.exp (k.im * s)) := by ring
      _ = Real.exp P * (s * ‖V s‖) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine (intervalIntegral.norm_integral_le_of_norm_le hRR
    (Eventually.of_forall fun s hs => hbound s hs) ((jsr_ii hV hR hR').const_mul _)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (jsr_tail_le hV hInt hR hRR) (Real.exp_pos _).le

/-- **Existence of the Jost function for `∫ r|V| < ∞`.** For `Im k ≥ 0`, `F_R(k) → F(k)` and
`|F(k) - F_R(k)| ≤ e^P (P - ∫₀ᴿ r|V|)`. -/
theorem jostFunctionInf_tendsto_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) (k : ℂ) (hk : 0 ≤ k.im) :
    Tendsto (fun R : ℝ => jostFunction R V k) atTop (𝓝 (jostFunctionInf V k)) ∧
      ∀ R, 0 ≤ R → ‖jostFunctionInf V k - jostFunction R V k‖ ≤
        Real.exp (∫ s in Ioi (0 : ℝ), s * ‖V s‖) *
          ((∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..R, s * ‖V s‖) := by
  set P := ∫ s in Ioi (0 : ℝ), s * ‖V s‖ with hPdef
  set T : ℝ → ℝ := fun R => Real.exp P * (P - ∫ s in (0 : ℝ)..R, s * ‖V s‖) with hT
  have htail : ∀ R R' : ℝ, 0 ≤ R → R ≤ R' →
      ‖jostFunction R' V k - jostFunction R V k‖ ≤ T R := fun R R' hR hRR =>
    jostFunction_sub_norm_le_shortRange V hV hInt k hk hR hRR
  have htend : Tendsto T atTop (𝓝 0) := by
    have h := (jsr_tail_tendsto hInt).const_mul (Real.exp P)
    rwa [mul_zero] at h
  have hcauchy : CauchySeq (fun R : ℝ => jostFunction R V k) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    refine ⟨max N 0, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (htail _ _ (le_max_right N 0) hn).trans_lt (hN _ (le_max_left _ _))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Tendsto (fun R : ℝ => jostFunction R V k) atTop (𝓝 (jostFunctionInf V k)) :=
    tendsto_nhds_limUnder ⟨L, hL⟩
  refine ⟨hlim, fun R hR => ?_⟩
  exact le_of_tendsto ((hlim.sub_const (jostFunction R V k)).norm)
    (eventually_atTop.mpr ⟨R, fun R' hR' => htail R R' hR hR'⟩)

/-- The cut-off Jost functions converge uniformly on the closed upper half-plane. -/
theorem jostFunctionInf_tendstoUniformlyOn_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    TendstoUniformlyOn (fun R : ℝ => jostFunction R V) (jostFunctionInf V) atTop
      {k : ℂ | 0 ≤ k.im} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend := (jsr_tail_tendsto hInt).const_mul (Real.exp (∫ s in Ioi (0 : ℝ), s * ‖V s‖))
  rw [mul_zero] at htend
  filter_upwards [htend.eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with R hR hR0 k hk
  rw [dist_eq_norm]
  exact ((jostFunctionInf_tendsto_shortRange V hV hInt k hk).2 R hR0).trans_lt hR

private lemma jsr_tlu (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    TendstoLocallyUniformlyOn (fun R : ℝ => jostFunction R V) (jostFunctionInf V) atTop
      {k : ℂ | 0 < k.im} :=
  ((jostFunctionInf_tendstoUniformlyOn_shortRange V hV hInt).mono fun k hk =>
    (le_of_lt (show 0 < k.im from hk) : (0 : ℝ) ≤ k.im)).tendstoLocallyUniformlyOn

/-- **Analytic structure.** For `∫ r|V| < ∞` the Jost function is continuous on the closed upper
half-plane and holomorphic (hence analytic) on the open upper half-plane. -/
theorem jostFunctionInf_continuousOn_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    ContinuousOn (jostFunctionInf V) {k : ℂ | 0 ≤ k.im} ∧
      DifferentiableOn ℂ (jostFunctionInf V) {k : ℂ | 0 < k.im} ∧
        AnalyticOnNhd ℂ (jostFunctionInf V) {k : ℂ | 0 < k.im} := by
  have hU : IsOpen {k : ℂ | 0 < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hc : ContinuousOn (jostFunctionInf V) {k : ℂ | 0 ≤ k.im} :=
    (jostFunctionInf_tendstoUniformlyOn_shortRange V hV hInt).continuousOn
      (eventually_atTop.mpr ⟨0, fun R hR =>
        (jostFunction_differentiable R V hR (hV.mono Icc_subset_Ici_self)).continuous.continuousOn⟩).frequently
  have hd : DifferentiableOn ℂ (jostFunctionInf V) {k : ℂ | 0 < k.im} :=
    (jsr_tlu V hV hInt).differentiableOn
      (eventually_atTop.mpr ⟨0, fun R hR =>
        (jostFunction_differentiable R V hR (hV.mono Icc_subset_Ici_self)).differentiableOn⟩) hU
  exact ⟨hc, hd, hd.analyticOnNhd hU⟩

/-- **High-energy limit** for `∫ r|V| < ∞`: `F(k) → -1` as `|k| → ∞` in `Im k ≥ 0`. -/
theorem jostFunctionInf_tendsto_neg_one_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) :
    Tendsto (jostFunctionInf V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend := (jsr_tail_tendsto hInt).const_mul (Real.exp (∫ s in Ioi (0 : ℝ), s * ‖V s‖))
  rw [mul_zero] at htend
  obtain ⟨R, hRb, hR0⟩ := ((htend.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 0)).exists
  have hEv := (jostFunction_tendsto_neg_one R V hR0 (hV.mono Icc_subset_Ici_self))
    (Metric.ball_mem_nhds (-1) (half_pos hε))
  filter_upwards [hEv, mem_inf_of_right (mem_principal_self _)] with k hk hkim
  have hkim' : (0 : ℝ) ≤ k.im := hkim
  have hb := (jostFunctionInf_tendsto_shortRange V hV hInt k hkim').2 R hR0
  have hk' : dist (jostFunction R V k) (-1) < ε / 2 := hk
  rw [dist_eq_norm] at hk' ⊢
  calc ‖jostFunctionInf V k - -1‖
      ≤ ‖jostFunctionInf V k - jostFunction R V k‖ + ‖jostFunction R V k - -1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hb.trans hRb.le) hk'
    _ = ε := add_halves ε

/-- Reflection symmetry for a real potential with `∫ r|V| < ∞`: `F(-k̄) = conj F(k)` on the
closed upper half-plane. -/
theorem jostFunctionInf_conj_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℂ) (hk : 0 ≤ k.im) :
    jostFunctionInf V (-conj k) = conj (jostFunctionInf V k) := by
  have him : (-conj k).im = k.im := by simp
  have h1 := (jostFunctionInf_tendsto_shortRange V hV hInt (-conj k) (by rw [him]; exact hk)).1
  have h2 := ((jostFunctionInf_tendsto_shortRange V hV hInt k hk).1).conj
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact (jostFunction_conj R V hR (hV.mono Icc_subset_Ici_self)
    (fun r hr => hReal r hr.1) k).symm

/-- **No real zeros** for a real potential with `∫ r|V| < ∞`: for real `k ≠ 0`,
`|F(k)|² ≥ exp(-(∫₀¹|V| + ∫₀^∞ r|V|)/|k|) > 0`. -/
theorem jostFunctionInf_ne_zero_of_real_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℝ) (hk : k ≠ 0) :
    Real.exp (-(((∫ s in (0 : ℝ)..1, ‖V s‖) + ∫ s in Ioi (0 : ℝ), s * ‖V s‖) / |k|)) ≤
        ‖jostFunctionInf V k‖ ^ 2 ∧ jostFunctionInf V k ≠ 0 := by
  have hm : 0 < |k| := abs_pos.mpr hk
  have hlim := (jostFunctionInf_tendsto_shortRange V hV hInt k (by simp)).1
  have hb : Real.exp (-(((∫ s in (0 : ℝ)..1, ‖V s‖) + ∫ s in Ioi (0 : ℝ), s * ‖V s‖) / |k|)) ≤
      ‖jostFunctionInf V k‖ ^ 2 := by
    refine ge_of_tendsto ((hlim.norm).pow 2) (eventually_atTop.mpr ⟨0, fun R hR => ?_⟩)
    refine le_trans ?_ (jostFunction_norm_sq_ge R V hR (hV.mono Icc_subset_Ici_self)
      (fun r hr => hReal r hr.1) k hk)
    exact Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_right (jsr_mass_le hV hInt hR) hm.le))
  refine ⟨hb, fun h0 => ?_⟩
  rw [h0, norm_zero] at hb
  have := Real.exp_pos (-(((∫ s in (0 : ℝ)..1, ‖V s‖) + ∫ s in Ioi (0 : ℝ), s * ‖V s‖) / |k|))
  have h2 : (0 : ℝ) ^ 2 = 0 := by norm_num
  linarith

private lemma jsr_radialSystem_lipschitz {W : ℝ → ℂ} {B : ℝ} (hWb : ∀ s, ‖W s‖ ≤ B) (E : ℂ)
    (t : ℝ) : LipschitzWith (Real.toNNReal (1 + B + ‖E‖)) (radialSystem W E t) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hWb 0)
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  have hsub : radialSystem W E t z - radialSystem W E t w = radialSystem W E t (z - w) := by
    ext
    · simp [radialSystem]
    · simp [radialSystem]; ring
  rw [dist_eq_norm, dist_eq_norm, hsub, Real.coe_toNNReal _ (by positivity)]
  have h1 : ‖(z - w).1‖ ≤ ‖z - w‖ := norm_fst_le _
  have h2 : ‖(z - w).2‖ ≤ ‖z - w‖ := norm_snd_le _
  have hz : 0 ≤ ‖z - w‖ := norm_nonneg _
  rw [radialSystem, norm_prod_le_iff]
  refine ⟨?_, ?_⟩
  · dsimp only
    nlinarith [norm_nonneg E]
  · dsimp only
    rw [norm_mul]
    have hWE : ‖W t - E‖ ≤ B + ‖E‖ := (norm_sub_le _ _).trans (by linarith [hWb t])
    calc ‖W t - E‖ * ‖(z - w).1‖ ≤ (B + ‖E‖) * ‖z - w‖ :=
          mul_le_mul hWE h1 (norm_nonneg _) (by linarith [norm_nonneg E])
      _ ≤ (1 + B + ‖E‖) * ‖z - w‖ := by nlinarith


/-- The regular solution and its derivative never vanish together (at any point `t`). -/
private lemma jsr_pair_ne_zero {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) (t : ℝ) (h1 : regularSolution R V k t = 0) (h2 : regularSolutionDeriv R V k t = 0) :
    False := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hBc : ∀ s, ‖clampedPotential R V s‖ ≤ B := fun s => hB _ (clampedPotential_arg_mem hR s)
  let g : ℝ → ℂ × ℂ := fun t => (regularSolution R V k t, regularSolutionDeriv R V k t)
  have hg : ∀ t, HasDerivAt g (radialSystem (clampedPotential R V) (k ^ 2) t (g t)) t := by
    intro t
    have h := regularSolution_hasDerivAt R V hR hV k t
    exact h.1.prodMk h.2
  have hz : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℂ × ℂ))
      (radialSystem (clampedPotential R V) (k ^ 2) t 0) t := by
    intro t
    have h0 : radialSystem (clampedPotential R V) (k ^ 2) t 0 = 0 := by
      ext <;> simp [radialSystem]
    rw [h0]
    exact hasDerivAt_const t _
  have heq := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := t)
    (fun t => (jsr_radialSystem_lipschitz hBc (k ^ 2) t).lipschitzOnWith)
    (fun t => ⟨hg t, trivial⟩) (fun t => ⟨hz t, trivial⟩) (by simp [g, h1, h2])
  have h0 := congrArg (fun f => (f 0).2) heq
  simp [g, (regularSolution_zero R V k).2] at h0


/-- For a real potential the regular solution at `k = iκ` is real. -/
private lemma jsr_phi_real {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (κ : ℝ) (r : ℝ) :
    regularSolution R V (I * κ) r = ((regularSolution R V (I * κ) r).re : ℂ) := by
  have hc : conj (I * (κ : ℂ)) = -(I * κ) := by simp [map_mul, conj_ofReal]
  have h1 := (regularSolution_conj R V hR hV hReal (I * κ) r).1
  rw [hc, (regularSolution_neg R V (I * κ) r).1] at h1
  exact (Complex.conj_eq_iff_re.mp h1.symm).symm


/-- If `f_R → g` uniformly on a closed disc, the `f_R` are entire, `g(z₀) = 0` and `g ≠ 0` on
the boundary circle, then eventually `f_R` has a zero in the open disc. -/
private lemma jsr_hurwitz {f : ℝ → ℂ → ℂ} {g : ℂ → ℂ} {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hunif : TendstoUniformlyOn f g atTop (closedBall z₀ ε))
    (hdiff : ∀ᶠ R in atTop, Differentiable ℂ (f R))
    (hgc : ContinuousOn g (closedBall z₀ ε)) (hg0 : g z₀ = 0)
    (hgne : ∀ z ∈ sphere z₀ ε, g z ≠ 0) :
    ∀ᶠ R in atTop, ∃ z ∈ ball z₀ ε, f R z = 0 := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₀ ε).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hε.le) (hgc.norm.mono sphere_subset_closedBall)
  have hmpos : 0 < ‖g w‖ := norm_pos_iff.mpr (hgne w hw)
  have hev := Metric.tendstoUniformlyOn_iff.mp hunif (‖g w‖ / 2) (half_pos hmpos)
  filter_upwards [hev, hdiff] with R hR hdR
  by_contra hno
  push_neg at hno
  have hne : ∀ z ∈ closedBall z₀ ε, f R z ≠ 0 := by
    intro z hz
    rcases (mem_closedBall.mp hz).lt_or_eq with h | h
    · exact hno z (mem_ball.mpr h)
    · intro h0
      have hzs : z ∈ sphere z₀ ε := mem_sphere.mpr h
      have h1 := hR z hz
      rw [h0, dist_zero_right] at h1
      have h2 : ‖g w‖ ≤ ‖g z‖ := hmin hzs
      linarith
  have hbd : ∀ z ∈ sphere z₀ ε, ‖(f R z)⁻¹‖ ≤ 2 / ‖g w‖ := by
    intro z hz
    have h1 := hR z (sphere_subset_closedBall hz)
    have h2 : ‖g w‖ ≤ ‖g z‖ := hmin hz
    rw [dist_eq_norm] at h1
    have h3 := norm_sub_norm_le (g z) (f R z)
    have h4 : ‖g w‖ / 2 ≤ ‖f R z‖ := by linarith
    rw [norm_inv]
    calc ‖f R z‖⁻¹ ≤ (‖g w‖ / 2)⁻¹ := inv_anti₀ (half_pos hmpos) h4
      _ = 2 / ‖g w‖ := by rw [inv_div]
  have hdc : DiffContOnCl ℂ (fun z => (f R z)⁻¹) (ball z₀ ε) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hε.ne']
    exact fun z hz => ((hdR z).inv (hne z hz)).differentiableWithinAt
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
    (C := 2 / ‖g w‖) (fun z hz => hbd z (by rwa [frontier_ball z₀ hε.ne'] at hz))
    (z := z₀) (subset_closure (mem_ball_self hε))
  have h1 := hR z₀ (mem_closedBall_self hε.le)
  rw [hg0, dist_eq_norm, zero_sub, norm_neg] at h1
  have hpos : 0 < ‖f R z₀‖ := norm_pos_iff.mpr (hne z₀ (mem_closedBall_self hε.le))
  rw [norm_inv] at hmax
  have h5 : 1 ≤ 2 / ‖g w‖ * ‖f R z₀‖ := by
    have := mul_le_mul_of_nonneg_right hmax hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at this
  have h6 : 2 / ‖g w‖ * ‖f R z₀‖ < 1 := by
    calc 2 / ‖g w‖ * ‖f R z₀‖ < 2 / ‖g w‖ * (‖g w‖ / 2) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 1 := by field_simp
  linarith

private lemma jsr_far {F : ℂ → ℂ}
    (hlim : Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1))) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ k : ℂ, 0 ≤ k.im → ρ ≤ ‖k‖ → F k ≠ 0 := by
  have hball : ∀ᶠ k in Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}, F k ≠ 0 := by
    filter_upwards [hlim (Metric.ball_mem_nhds (-1) one_pos)] with k hk h0
    have h1 : dist (F k) (-1) < 1 := hk
    rw [h0] at h1
    norm_num at h1
  rw [Filter.Eventually, mem_inf_principal, ← comap_norm_atTop] at hball
  obtain ⟨t, ht, hts⟩ := hball
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
  refine ⟨max a 0, le_max_right _ _, fun k hk hkn => ?_⟩
  exact hts (ha ‖k‖ ((le_max_left _ _).trans hkn)) hk


/-- At a zero `iκ` (`κ ≥ 0`): the edge relation `φ'(t) + κ φ(t) = -e^{κ t} F_t(iκ)`. -/
private lemma jsr_edge_imag (V : ℝ → ℂ) (κ t : ℝ) :
    regularSolutionDeriv t V (I * κ) t + κ * regularSolution t V (I * κ) t =
      -((Real.exp (κ * t) : ℂ) * jostFunction t V (I * κ)) := by
  rw [jostFunction_eq_edge]
  have hI : I * (I * (κ : ℂ)) = -κ := by rw [← mul_assoc, I_mul_I]; ring
  rw [hI]
  have hE : (Real.exp (κ * t) : ℂ) * exp (-(κ : ℂ) * t) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast; ring
  linear_combination (-(regularSolutionDeriv t V (I * κ) t + κ * regularSolution t V (I * κ) t)) * hE

/-- `e^{-bR} → 0` for `b > 0`. -/
private lemma jsr_tendsto_exp {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => Real.exp (-(b * R))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hb tendsto_id)

/-! ### Zeros in the open upper half-plane lie on the imaginary axis -/

private lemma jsr_not_frequently_zero (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {z : ℂ} (hz : 0 < z.im) :
    ¬ ∃ᶠ w in 𝓝[≠] z, jostFunctionInf V w = 0 := by
  intro hfr
  have hEq := (jostFunctionInf_continuousOn_shortRange V hV hInt).2.2.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz hfr
  obtain ⟨ρ, hρ0, hρ⟩ := jsr_far (jostFunctionInf_tendsto_neg_one_shortRange V hV hInt)
  have him : (I * ((ρ + 1 : ℝ) : ℂ)).im = ρ + 1 := by simp
  have hmem : I * ((ρ + 1 : ℝ) : ℂ) ∈ {k : ℂ | 0 < k.im} := by
    show 0 < (I * ((ρ + 1 : ℝ) : ℂ)).im
    rw [him]; linarith
  refine hρ (I * ((ρ + 1 : ℝ) : ℂ)) (by rw [him]; linarith) ?_ (hEq hmem)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  linarith

/-- **Bound states on the imaginary axis** for a real potential with `∫ r|V| < ∞`: every zero `k`
of the Jost function with `Im k > 0` has `Re k = 0`, and `(Im k)² ≤ M` for every `M ≥ -V` on
`[0, ∞)` (no such `M` need exist, since `V` need not be bounded below). -/
theorem jostFunctionInf_upper_zero_eq_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℂ) (hk : 0 < k.im)
    (hZero : jostFunctionInf V k = 0) :
    k.re = 0 ∧ ∀ M : ℝ, (∀ r, 0 ≤ r → -(V r).re ≤ M) → k.im ^ 2 ≤ M := by
  have hev : ∀ᶠ w in 𝓝[≠] k, jostFunctionInf V w ≠ 0 :=
    not_frequently.mp (jsr_not_frequently_zero V hV hInt hk)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hε₀w⟩ := hev
  have hUnif := jostFunctionInf_tendstoUniformlyOn_shortRange V hV hInt
  have hCont := (jostFunctionInf_continuousOn_shortRange V hV hInt).1
  have hsmall : ∀ ε, 0 < ε → ε < min ε₀ k.im → |k.re| < ε ∧
      ∀ M : ℝ, (∀ r, 0 ≤ r → -(V r).re ≤ M) → (k.im - ε) ^ 2 < M := by
    intro ε hε hεlt
    have hε1 : ε < ε₀ := hεlt.trans_le (min_le_left _ _)
    have hε2 : ε < k.im := hεlt.trans_le (min_le_right _ _)
    have hball_im : ∀ w ∈ closedBall k ε, k.im - ε ≤ w.im := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have h := Complex.abs_im_le_norm (w - k)
      rw [Complex.sub_im] at h
      linarith [neg_abs_le (w.im - k.im)]
    have hsub : closedBall k ε ⊆ {k : ℂ | 0 ≤ k.im} := fun w hw => by
      show 0 ≤ w.im
      linarith [hball_im w hw]
    have hgne : ∀ z ∈ sphere k ε, jostFunctionInf V z ≠ 0 := by
      intro z hz
      have hzk : z ≠ k := by
        intro h; rw [h, mem_sphere, dist_self] at hz; linarith
      exact hε₀w (show dist z k < ε₀ by rw [mem_sphere] at hz; rw [hz]; exact hε1) hzk
    have hH := jsr_hurwitz hε (hUnif.mono hsub)
      (eventually_atTop.mpr ⟨0, fun R hR =>
        jostFunction_differentiable R V hR (hV.mono Icc_subset_Ici_self)⟩)
      (hCont.mono hsub) hZero hgne
    obtain ⟨R, ⟨z, hz, hFz⟩, hR⟩ := (hH.and (eventually_ge_atTop 0)).exists
    have hzim : 0 < z.im := by linarith [hball_im z (ball_subset_closedBall hz)]
    have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hVR
    have hBM : ∀ r ∈ Icc 0 R, -(V r).re ≤ B := fun r hr =>
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hB r hr))
    obtain ⟨κ, hκ, -, rfl⟩ := jostFunction_upper_zero_eq R V hR hVR
      (fun r hr => hReal r hr.1) B hBM z hzim hFz
    have hdist : ‖k - I * κ‖ < ε := by rw [mem_ball, dist_eq_norm] at hz; rwa [norm_sub_rev]
    have hre := Complex.abs_re_le_norm (k - I * κ)
    have him := Complex.abs_im_le_norm (k - I * κ)
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    refine ⟨by simpa using hre.trans_lt hdist, fun M hM => ?_⟩
    obtain ⟨κ', -, hκM, hκeq⟩ := jostFunction_upper_zero_eq R V hR hVR
      (fun r hr => hReal r hr.1) M (fun r hr => hM r hr.1) (I * κ) hzim hFz
    have hκκ : κ' = κ := by
      have := congrArg Complex.im hκeq
      simpa using this.symm
    rw [hκκ] at hκM
    have h1 : k.im - ε < κ := by
      have := (le_abs_self _).trans him
      simp at this
      linarith
    have h2 : 0 < k.im - ε := by linarith
    calc (k.im - ε) ^ 2 < κ ^ 2 := by nlinarith
      _ < M := hκM
  have hδ : 0 < min ε₀ k.im := lt_min hε₀ hk
  have hevε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |k.re| < ε ∧
      ∀ M : ℝ, (∀ r, 0 ≤ r → -(V r).re ≤ M) → (k.im - ε) ^ 2 < M := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact hsmall ε hε.1 hε.2
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun ε : ℝ => (k.im - ε) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (k.im ^ 2)) := by
    have hc : Continuous fun ε : ℝ => (k.im - ε) ^ 2 := by fun_prop
    have h := hc.tendsto 0
    simp only [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hre0 : |k.re| ≤ 0 := ge_of_tendsto hid (hevε.mono fun ε h => h.1.le)
  exact ⟨abs_nonpos_iff.mp hre0,
    fun M hM => le_of_tendsto hsq (hevε.mono fun ε h => (h.2 M hM).le)⟩

/-! ### Decay of the regular solution at a bound-state zero -/

private lemma jsr_apriori (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0)) {B : ℝ}
    (hB : ∀ R, 0 ≤ R → ∫ s in (0 : ℝ)..R, ‖V s‖ ≤ B) {κ : ℝ} (hκ : 0 < κ) :
    ∀ R s, 0 ≤ s → s ≤ R → ‖regularSolution R V (I * κ) s‖ ≤
      Real.exp (B / κ) / κ * Real.exp (κ * s) := by
  intro R s hs hsR
  have hR := hs.trans hsR
  have hk0 : I * (κ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hκ.ne')
  have h := regularSolution_norm_le_inv_norm R V hR (hV.mono Icc_subset_Ici_self) (I * κ) hk0 s
    ⟨hs, hsR⟩
  have h1 : |(I * (κ : ℂ)).im| = κ := by simp [abs_of_pos hκ]
  have h2 : ‖I * (κ : ℂ)‖ = κ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
  rw [h1, h2] at h
  have hm := hB s hs
  calc ‖regularSolution R V (I * κ) s‖
      ≤ Real.exp (κ * s) / κ * Real.exp ((∫ t in (0 : ℝ)..s, ‖V t‖) / κ) := h
    _ ≤ Real.exp (κ * s) / κ * Real.exp (B / κ) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        exact div_le_div_of_nonneg_right hm hκ.le
    _ = Real.exp (B / κ) / κ * Real.exp (κ * s) := by ring

/-- One improvement step in the weight `w_R(s) = e^{κ|s - R| - κR}`. -/
private lemma jsr_step (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0)) {κ : ℝ} (hκ : 0 < κ)
    (hZero : jostFunctionInf V (I * κ) = 0)
    (hlim : Tendsto (fun R : ℝ => jostFunction R V (I * κ)) atTop
      (𝓝 (jostFunctionInf V (I * κ))))
    {r₁ τ : ℝ} (hr₁ : 0 ≤ r₁) (hτ : ∀ a b, r₁ ≤ a → a ≤ b → ∫ s in a..b, ‖V s‖ ≤ τ)
    (hτκ : τ ≤ κ / 2) {R M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ R' s, r₁ ≤ s → s ≤ R' → ‖regularSolution R' V (I * κ) s‖ ≤
      M * Real.exp (κ * |s - R| - κ * R)) :
    ∀ R' s, r₁ ≤ s → s ≤ R' → ‖regularSolution R' V (I * κ) s‖ ≤
      (‖((κ : ℂ) * regularSolution r₁ V (I * κ) r₁ - regularSolutionDeriv r₁ V (I * κ) r₁) *
        (Real.exp (κ * r₁) : ℂ)‖ / (2 * κ) + M / 2) * Real.exp (κ * |s - R| - κ * R) := by
  intro R' s hs hsR'
  set w : ℝ → ℝ := fun t => Real.exp (κ * |t - R| - κ * R) with hw
  have hwpos : ∀ t, 0 < w t := fun t => Real.exp_pos _
  have hw1 : ∀ t, t ≤ s → Real.exp (κ * t) * w t ≤ Real.exp (κ * s) * w s := by
    intro t hts
    simp only [hw, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : |t - R| ≤ |s - R| + (s - t) := by
      have := abs_sub_le t s R
      rw [abs_of_nonpos (by linarith : t - s ≤ 0)] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hκ.le]
  have hw2 : ∀ t, s ≤ t → Real.exp (-(κ * t)) * w t ≤ Real.exp (-(κ * s)) * w s := by
    intro t hst
    simp only [hw, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : |t - R| ≤ |s - R| + (t - s) := by
      have := abs_sub_le t s R
      rw [abs_of_nonneg (by linarith : 0 ≤ t - s)] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hκ.le]
  have hw3 : Real.exp (-(κ * s)) ≤ w s := by
    simp only [hw]
    apply Real.exp_le_exp.mpr
    have h1 : R - s ≤ |s - R| := by rw [abs_sub_comm]; exact le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_left h1 hκ.le]
  have hs0 : 0 ≤ s := hr₁.trans hs
  have hR' : 0 ≤ R' := hs0.trans hsR'
  have hVR' : ContinuousOn V (Icc 0 R') := hV.mono Icc_subset_Ici_self
  -- (i) the tail of the Jost function at `s`
  have hFs : ‖jostFunction s V (I * κ)‖ ≤ M * τ * (Real.exp (-(κ * s)) * w s) := by
    have hl : Tendsto (fun R3 => ‖jostFunction R3 V (I * κ) - jostFunction s V (I * κ)‖) atTop
        (𝓝 ‖jostFunction s V (I * κ)‖) := by
      have := (hlim.sub_const (jostFunction s V (I * κ))).norm
      rwa [hZero, zero_sub, norm_neg] at this
    refine le_of_tendsto hl (eventually_atTop.mpr ⟨s, fun R3 hR3 => ?_⟩)
    rw [jsr_jost_sub_eq hV (I * κ) hs0 hR3, norm_neg]
    have hb : ∀ t ∈ Ioc s R3,
        ‖exp (I * (I * κ) * t) * V t * regularSolution R3 V (I * κ) t‖ ≤
          M * (Real.exp (-(κ * s)) * w s) * ‖V t‖ := by
      intro t ht
      have hφ := hH R3 t (hs.trans ht.1.le) ht.2
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hre : (I * (I * (κ : ℂ)) * (t : ℂ)).re = -(κ * t) := by simp
      rw [hre]
      have hwt := hw2 t ht.1.le
      calc Real.exp (-(κ * t)) * ‖V t‖ * ‖regularSolution R3 V (I * κ) t‖
          ≤ Real.exp (-(κ * t)) * ‖V t‖ * (M * w t) :=
            mul_le_mul_of_nonneg_left hφ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        _ = M * (Real.exp (-(κ * t)) * w t) * ‖V t‖ := by ring
        _ ≤ M * (Real.exp (-(κ * s)) * w s) * ‖V t‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt hM) (norm_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le hR3
      (Eventually.of_forall fun t ht => hb t ht)
      ((jsr_iiV hV hs0 (hs0.trans hR3)).const_mul _)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    have hτs := hτ s R3 hs hR3
    calc M * (Real.exp (-(κ * s)) * w s) * ∫ t in s..R3, ‖V t‖
        ≤ M * (Real.exp (-(κ * s)) * w s) * τ :=
          mul_le_mul_of_nonneg_left hτs
            (mul_nonneg hM (mul_nonneg (Real.exp_pos _).le (hwpos s).le))
      _ = M * τ * (Real.exp (-(κ * s)) * w s) := by ring
  -- (ii) the edge relation at `s`
  obtain ⟨e1, e2⟩ := regularSolution_eq_of_le V hs0 hsR' hVR' (I * κ) ⟨hs0, le_rfl⟩
  have hedge : regularSolutionDeriv R' V (I * κ) s + κ * regularSolution R' V (I * κ) s =
      -((Real.exp (κ * s) : ℂ) * jostFunction s V (I * κ)) := by
    rw [← e1, ← e2]; exact jsr_edge_imag V κ s
  have hA1 : ‖regularSolutionDeriv R' V (I * κ) s + κ * regularSolution R' V (I * κ) s‖ ≤
      M * τ * w s := by
    rw [hedge, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (κ * s) * ‖jostFunction s V (I * κ)‖
        ≤ Real.exp (κ * s) * (M * τ * (Real.exp (-(κ * s)) * w s)) :=
          mul_le_mul_of_nonneg_left hFs (Real.exp_pos _).le
      _ = M * τ * w s * (Real.exp (κ * s) * Real.exp (-(κ * s))) := by ring
      _ = M * τ * w s := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  -- (iii) the coefficient `b = (κ φ - φ') e^{κ t}` of the decaying exponential
  have hκc : (I * (κ : ℂ)) ^ 2 = -(κ : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
  have hPc := jsr_clamped_continuous hR' hVR'
  have hφc := jsr_phi_continuous hR' hVR' (I * κ)
  let b : ℝ → ℂ := fun t => ((κ : ℂ) * regularSolution R' V (I * κ) t -
    regularSolutionDeriv R' V (I * κ) t) * (Real.exp (κ * t) : ℂ)
  let b' : ℝ → ℂ := fun t =>
    -((Real.exp (κ * t) : ℂ) * clampedPotential R' V t * regularSolution R' V (I * κ) t)
  have hbd : ∀ t, HasDerivAt b (b' t) t := by
    intro t
    obtain ⟨d1, d2⟩ := regularSolution_hasDerivAt R' V hR' hVR' (I * κ) t
    have he : HasDerivAt (fun t : ℝ => (Real.exp (κ * t) : ℂ))
        ((Real.exp (κ * t) * κ : ℝ) : ℂ) t := by
      have h := (((hasDerivAt_id' t).const_mul κ).exp).ofReal_comp
      refine h.congr_deriv ?_
      simp
    have h := ((d1.const_mul (κ : ℂ)).sub d2).mul he
    refine h.congr_deriv ?_
    simp only [b', Pi.sub_apply]
    rw [hκc]
    push_cast
    ring
  have hb'c : Continuous b' := by
    simp only [b']
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r₁) (b := s)
    (fun t _ => hbd t) (hb'c.intervalIntegrable r₁ s)
  have hb'b : ∀ t ∈ Ioc r₁ s, ‖b' t‖ ≤ M * (Real.exp (κ * s) * w s) * ‖V t‖ := by
    intro t ht
    have ht0 : 0 ≤ t := hr₁.trans ht.1.le
    have htR : t ≤ R' := ht.2.trans hsR'
    have hφ := hH R' t ht.1.le htR
    simp only [b']
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), jsr_clamped_eq ⟨ht0, htR⟩]
    have hwt := hw1 t ht.2
    calc Real.exp (κ * t) * ‖V t‖ * ‖regularSolution R' V (I * κ) t‖
        ≤ Real.exp (κ * t) * ‖V t‖ * (M * w t) :=
          mul_le_mul_of_nonneg_left hφ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = M * (Real.exp (κ * t) * w t) * ‖V t‖ := by ring
      _ ≤ M * (Real.exp (κ * s) * w s) * ‖V t‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt hM) (norm_nonneg _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le hs
    (Eventually.of_forall fun t ht => hb'b t ht)
    ((jsr_iiV hV hr₁ hs0).const_mul (M * (Real.exp (κ * s) * w s)))
  rw [intervalIntegral.integral_const_mul, hFTC] at hint
  have hint2 : ‖b s - b r₁‖ ≤ M * τ * (Real.exp (κ * s) * w s) := by
    refine hint.trans ?_
    have hτs := hτ r₁ s le_rfl hs
    calc M * (Real.exp (κ * s) * w s) * ∫ t in r₁..s, ‖V t‖
        ≤ M * (Real.exp (κ * s) * w s) * τ :=
          mul_le_mul_of_nonneg_left hτs
            (mul_nonneg hM (mul_nonneg (Real.exp_pos _).le (hwpos s).le))
      _ = M * τ * (Real.exp (κ * s) * w s) := by ring
  set N := ‖((κ : ℂ) * regularSolution r₁ V (I * κ) r₁ - regularSolutionDeriv r₁ V (I * κ) r₁) *
    (Real.exp (κ * r₁) : ℂ)‖ with hN
  have hbr : ‖b r₁‖ = N := by
    obtain ⟨f1, f2⟩ := regularSolution_eq_of_le V hr₁ (hs.trans hsR') hVR' (I * κ)
      ⟨hr₁, le_rfl⟩
    simp only [b]
    rw [← f1, ← f2]
  have hbs : ‖b s‖ = ‖(κ : ℂ) * regularSolution R' V (I * κ) s -
      regularSolutionDeriv R' V (I * κ) s‖ * Real.exp (κ * s) := by
    simp only [b]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (κ * s) * Real.exp (-(κ * s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hB2 : ‖(κ : ℂ) * regularSolution R' V (I * κ) s - regularSolutionDeriv R' V (I * κ) s‖ ≤
      N * w s + M * τ * w s := by
    have h1 : ‖b s‖ ≤ N + M * τ * (Real.exp (κ * s) * w s) := by
      have := norm_sub_norm_le (b s) (b r₁)
      rw [hbr] at this
      linarith
    have hX : ‖(κ : ℂ) * regularSolution R' V (I * κ) s - regularSolutionDeriv R' V (I * κ) s‖ =
        ‖b s‖ * Real.exp (-(κ * s)) := by rw [hbs, mul_assoc, he, mul_one]
    rw [hX]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(κ * s))).le
    have h3 := mul_le_mul_of_nonneg_left hw3 (norm_nonneg ((((κ : ℂ) *
      regularSolution r₁ V (I * κ) r₁ - regularSolutionDeriv r₁ V (I * κ) r₁) *
        (Real.exp (κ * r₁) : ℂ))))
    have h4 : (N + M * τ * (Real.exp (κ * s) * w s)) * Real.exp (-(κ * s)) =
        N * Real.exp (-(κ * s)) + M * τ * w s * (Real.exp (κ * s) * Real.exp (-(κ * s))) := by
      ring
    rw [he, mul_one] at h4
    rw [← hN] at h3
    linarith
  -- (iv) combine: `2κ φ = (φ' + κ φ) + (κ φ - φ')`
  have hsum : ((2 * κ : ℝ) : ℂ) * regularSolution R' V (I * κ) s =
      (regularSolutionDeriv R' V (I * κ) s + κ * regularSolution R' V (I * κ) s) +
        ((κ : ℂ) * regularSolution R' V (I * κ) s - regularSolutionDeriv R' V (I * κ) s) := by
    push_cast; ring
  have hκ2 : 0 < 2 * κ := by linarith
  have hn2 : ‖((2 * κ : ℝ) : ℂ) * regularSolution R' V (I * κ) s‖ =
      2 * κ * ‖regularSolution R' V (I * κ) s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ2]
  have htot : 2 * κ * ‖regularSolution R' V (I * κ) s‖ ≤ M * τ * w s + (N * w s + M * τ * w s) := by
    rw [← hn2, hsum]
    exact (norm_add_le _ _).trans (add_le_add hA1 hB2)
  have hwτ : M * τ * w s ≤ M * κ * w s / 2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτκ hM) (hwpos s).le
    linarith
  have heq : 2 * κ * ((N / (2 * κ) + M / 2) * w s) = N * w s + M * κ * w s := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hκ2
  rw [heq]
  linarith

/-- **Decay at a bound-state zero** for `∫ r|V| < ∞` (complex `V` allowed): if `F(iκ) = 0` with
`κ > 0`, the regular solution of every cut-off obeys `|φ(iκ, s)| ≤ A e^{-κ s}` on `[0, R]`, with
`A` independent of `R`. -/
theorem regularSolution_bound_state_decay_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {κ : ℝ} (hκ : 0 < κ)
    (hZero : jostFunctionInf V (I * κ) = 0) :
    ∃ A : ℝ, ∀ R s, 0 ≤ s → s ≤ R →
      ‖regularSolution R V (I * κ) s‖ ≤ A * Real.exp (-(κ * s)) := by
  set B := (∫ s in (0 : ℝ)..1, ‖V s‖) + ∫ s in Ioi (0 : ℝ), s * ‖V s‖ with hBdef
  have hB : ∀ R, 0 ≤ R → ∫ s in (0 : ℝ)..R, ‖V s‖ ≤ B := fun R hR => jsr_mass_le hV hInt hR
  have hap := jsr_apriori V hV hB hκ
  set K := Real.exp (B / κ) / κ with hK
  have hK0 : 0 ≤ K := by positivity
  set P := ∫ s in Ioi (0 : ℝ), s * ‖V s‖ with hP
  have hlim := (jostFunctionInf_tendsto_shortRange V hV hInt (I * κ) (by simp [hκ.le])).1
  obtain ⟨r₁, hr₁τ, hr₁1⟩ := (((jsr_tail_tendsto hInt).eventually
    (Iic_mem_nhds (half_pos hκ))).and (eventually_ge_atTop (1 : ℝ))).exists
  have hr₁ : 0 ≤ r₁ := zero_le_one.trans hr₁1
  set τ := P - ∫ s in (0 : ℝ)..r₁, s * ‖V s‖ with hτdef
  have hτκ : τ ≤ κ / 2 := hr₁τ
  have hτ : ∀ a b, r₁ ≤ a → a ≤ b → ∫ s in a..b, ‖V s‖ ≤ τ := by
    intro a b ha hab
    have ha1 : 1 ≤ a := hr₁1.trans ha
    have h1 := jsr_mass_tail hV hInt (zero_lt_one.trans_le ha1) hab
    have hT0 := jsr_tail_nonneg hInt (zero_le_one.trans ha1)
    have h2 : (P - ∫ s in (0 : ℝ)..a, s * ‖V s‖) / a ≤ P - ∫ s in (0 : ℝ)..a, s * ‖V s‖ :=
      div_le_self hT0 ha1
    have h3 : ∫ s in (0 : ℝ)..r₁, s * ‖V s‖ ≤ ∫ s in (0 : ℝ)..a, s * ‖V s‖ :=
      intervalIntegral.integral_mono_interval le_rfl hr₁ ha
        ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
          (MeasureTheory.ae_of_all _ fun x hx => mul_nonneg hx.1.le (norm_nonneg _)))
        (jsr_ii hV le_rfl (hr₁.trans ha))
    linarith
  set D := ‖((κ : ℂ) * regularSolution r₁ V (I * κ) r₁ - regularSolutionDeriv r₁ V (I * κ) r₁) *
    (Real.exp (κ * r₁) : ℂ)‖ / (2 * κ) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hfar : ∀ R s, r₁ ≤ s → s ≤ R →
      ‖regularSolution R V (I * κ) s‖ ≤ 2 * D * Real.exp (-(κ * s)) := by
    intro R s hs hsR
    have hind : ∀ n : ℕ, ∀ R' t, r₁ ≤ t → t ≤ R' → ‖regularSolution R' V (I * κ) t‖ ≤
        (2 * D + K * Real.exp (2 * κ * s) * (1 / 2) ^ n) * Real.exp (κ * |t - s| - κ * s) := by
      intro n
      induction n with
      | zero =>
        intro R' t ht htR'
        have h := hap R' t (hr₁.trans ht) htR'
        have hw : Real.exp (κ * t) ≤
            Real.exp (2 * κ * s) * Real.exp (κ * |t - s| - κ * s) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : t - s ≤ |t - s| := le_abs_self _
          nlinarith [mul_le_mul_of_nonneg_left this hκ.le]
        have hW := Real.exp_pos (κ * |t - s| - κ * s)
        calc ‖regularSolution R' V (I * κ) t‖ ≤ K * Real.exp (κ * t) := h
          _ ≤ K * (Real.exp (2 * κ * s) * Real.exp (κ * |t - s| - κ * s)) :=
              mul_le_mul_of_nonneg_left hw hK0
          _ ≤ (2 * D + K * Real.exp (2 * κ * s) * (1 / 2) ^ 0) *
                Real.exp (κ * |t - s| - κ * s) := by
              rw [pow_zero, mul_one]
              nlinarith [mul_nonneg hD0 hW.le]
      | succ n ih =>
        have hM : 0 ≤ 2 * D + K * Real.exp (2 * κ * s) * (1 / 2) ^ n :=
          add_nonneg (by linarith) (mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le)
            (pow_nonneg (by norm_num) _))
        have h := jsr_step V hV hκ hZero hlim hr₁ hτ hτκ hM ih
        intro R' t ht htR'
        refine (h R' t ht htR').trans (le_of_eq ?_)
        rw [hD]
        ring
    have hlimn : Tendsto (fun n : ℕ => (2 * D + K * Real.exp (2 * κ * s) * (1 / 2) ^ n) *
        Real.exp (κ * |s - s| - κ * s)) atTop
        (𝓝 ((2 * D + K * Real.exp (2 * κ * s) * 0) * Real.exp (κ * |s - s| - κ * s))) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add
        _).mul_const _
    have hle := ge_of_tendsto' hlimn fun n => hind n R s hs hsR
    simp only [sub_self, abs_zero, mul_zero, zero_sub, add_zero] at hle
    exact hle
  refine ⟨max (2 * D) (K * Real.exp (2 * κ * r₁)), fun R s hs hsR => ?_⟩
  rcases le_total r₁ s with h | h
  · exact (hfar R s h hsR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 := hap R s hs hsR
    have hw : Real.exp (κ * s) ≤ Real.exp (2 * κ * r₁) * Real.exp (-(κ * s)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h hκ.le])
    calc ‖regularSolution R V (I * κ) s‖ ≤ K * Real.exp (κ * s) := h1
      _ ≤ K * (Real.exp (2 * κ * r₁) * Real.exp (-(κ * s))) := mul_le_mul_of_nonneg_left hw hK0
      _ = K * Real.exp (2 * κ * r₁) * Real.exp (-(κ * s)) := by ring
      _ ≤ max (2 * D) (K * Real.exp (2 * κ * r₁)) * Real.exp (-(κ * s)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ### Simplicity of the bound-state zeros -/

/-- At a zero `iκ` with decay `|φ| ≤ A e^{-κ s}`: `R e^{2κR} |F_R(iκ)| ≤ A (P - ∫₀ᴿ s|V|)`. -/
private lemma jsr_F_tail (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {κ : ℝ} (hκ : 0 < κ)
    (hZero : jostFunctionInf V (I * κ) = 0) {A : ℝ}
    (hA : ∀ R s, 0 ≤ s → s ≤ R → ‖regularSolution R V (I * κ) s‖ ≤ A * Real.exp (-(κ * s)))
    {R : ℝ} (hR : 0 < R) :
    R * Real.exp (2 * κ * R) * ‖jostFunction R V (I * κ)‖ ≤
      A * ((∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..R, s * ‖V s‖) := by
  set T := (∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..R, s * ‖V s‖ with hT
  have hA0 : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hA 0 0 le_rfl le_rfl)
    simpa using h
  have hl : Tendsto (fun R3 => ‖jostFunction R3 V (I * κ) - jostFunction R V (I * κ)‖) atTop
      (𝓝 ‖jostFunction R V (I * κ)‖) := by
    have := ((jostFunctionInf_tendsto_shortRange V hV hInt (I * κ) (by simp [hκ.le])).1.sub_const
      (jostFunction R V (I * κ))).norm
    rwa [hZero, zero_sub, norm_neg] at this
  have hb : ‖jostFunction R V (I * κ)‖ ≤ A * Real.exp (-(2 * κ * R)) * (T / R) := by
    refine le_of_tendsto hl (eventually_atTop.mpr ⟨R, fun R3 hR3 => ?_⟩)
    rw [jsr_jost_sub_eq hV (I * κ) hR.le hR3, norm_neg]
    have hpt : ∀ t ∈ Ioc R R3,
        ‖exp (I * (I * κ) * t) * V t * regularSolution R3 V (I * κ) t‖ ≤
          A * Real.exp (-(2 * κ * R)) * ‖V t‖ := by
      intro t ht
      have ht0 : 0 ≤ t := hR.le.trans ht.1.le
      have hφ := hA R3 t ht0 ht.2
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hre : (I * (I * (κ : ℂ)) * (t : ℂ)).re = -(κ * t) := by simp
      rw [hre]
      have he : Real.exp (-(κ * t)) * Real.exp (-(κ * t)) ≤ Real.exp (-(2 * κ * R)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht.1.le hκ.le])
      calc Real.exp (-(κ * t)) * ‖V t‖ * ‖regularSolution R3 V (I * κ) t‖
          ≤ Real.exp (-(κ * t)) * ‖V t‖ * (A * Real.exp (-(κ * t))) :=
            mul_le_mul_of_nonneg_left hφ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        _ = A * (Real.exp (-(κ * t)) * Real.exp (-(κ * t))) * ‖V t‖ := by ring
        _ ≤ A * Real.exp (-(2 * κ * R)) * ‖V t‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hA0) (norm_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le hR3
      (Eventually.of_forall fun t ht => hpt t ht)
      ((jsr_iiV hV hR.le (hR.le.trans hR3)).const_mul _)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (jsr_mass_tail hV hInt hR hR3)
      (mul_nonneg hA0 (Real.exp_pos _).le)
  have hRe : 0 ≤ R * Real.exp (2 * κ * R) := mul_nonneg hR.le (Real.exp_pos _).le
  calc R * Real.exp (2 * κ * R) * ‖jostFunction R V (I * κ)‖
      ≤ R * Real.exp (2 * κ * R) * (A * Real.exp (-(2 * κ * R)) * (T / R)) :=
        mul_le_mul_of_nonneg_left hb hRe
    _ = A * T * (Real.exp (2 * κ * R) * Real.exp (-(2 * κ * R))) * (R / R) := by ring
    _ = A * T := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_self hR.ne']
        ring

/-- Cauchy estimate for `∂ₖ φ(k, R)` at `iκ` on the circle of radius `1/R`. -/
private lemma jsr_dphi_bound (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0)) {B : ℝ}
    (hB : ∀ R, 0 ≤ R → ∫ s in (0 : ℝ)..R, ‖V s‖ ≤ B) (hB0 : 0 ≤ B) {κ : ℝ} (hκ : 0 < κ)
    {R : ℝ} (hR : 2 / κ ≤ R) :
    ‖deriv (fun q => regularSolution R V q R) (I * κ)‖ ≤
      2 / κ * Real.exp (2 * B / κ) * Real.exp 1 * (R * Real.exp (κ * R)) := by
  have hRpos : 0 < R := (by positivity : (0 : ℝ) < 2 / κ).trans_le hR
  have hR0 := hRpos.le
  have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
  have hρ : 0 < 1 / R := by positivity
  have hρκ : 1 / R ≤ κ / 2 := by
    rw [div_le_iff₀ hRpos]
    have : 2 / κ * κ = 2 := by field_simp
    nlinarith
  have hd := (regularSolution_differentiable R V hR0 hVR R).1
  have hsph : ∀ z ∈ sphere (I * (κ : ℂ)) (1 / R), ‖regularSolution R V z R‖ ≤
      Real.exp (κ * R + 1) * (2 / κ) * Real.exp (2 * B / κ) := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 := Complex.abs_im_le_norm (z - I * κ)
    have hsub : (z - I * (κ : ℂ)).im = z.im - κ := by simp
    rw [hsub, hz] at h1
    have hzim1 : κ / 2 ≤ z.im := by linarith [neg_abs_le (z.im - κ)]
    have hzim2 : |z.im| ≤ κ + 1 / R := by
      rw [abs_of_pos (by linarith)]; linarith [le_abs_self (z.im - κ)]
    have hzn : κ / 2 ≤ ‖z‖ := hzim1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hzn; linarith
    have h := regularSolution_norm_le_inv_norm R V hR0 hVR z hz0 R ⟨hR0, le_rfl⟩
    have hexp : |z.im| * R ≤ κ * R + 1 := by
      have := mul_le_mul_of_nonneg_right hzim2 hR0
      have e : (κ + 1 / R) * R = κ * R + 1 := by field_simp
      linarith
    have hinv : 1 / ‖z‖ ≤ 2 / κ := by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < κ / 2) hzn
      rwa [one_div_div] at this
    have hm := hB R hR0
    have hmass : (∫ s in (0 : ℝ)..R, ‖V s‖) / ‖z‖ ≤ 2 * B / κ := by
      have e1 : (∫ s in (0 : ℝ)..R, ‖V s‖) / ‖z‖ ≤ B / ‖z‖ :=
        div_le_div_of_nonneg_right hm (norm_nonneg _)
      have e2 : B / ‖z‖ ≤ B / (κ / 2) :=
        div_le_div_of_nonneg_left hB0 (by positivity) hzn
      have e3 : B / (κ / 2) = 2 * B / κ := by field_simp
      linarith
    have e1 : Real.exp (|z.im| * R) / ‖z‖ ≤ Real.exp (κ * R + 1) * (2 / κ) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (Real.exp_le_exp.mpr hexp) hinv (by positivity) (Real.exp_pos _).le
    have e2 : Real.exp ((∫ s in (0 : ℝ)..R, ‖V s‖) / ‖z‖) ≤ Real.exp (2 * B / κ) :=
      Real.exp_le_exp.mpr hmass
    exact h.trans (mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity))
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd.diffContOnCl hsph).trans
    (le_of_eq ?_)
  rw [Real.exp_add]
  field_simp

/-- **Bound states are simple zeros** for a real potential with `∫ r|V| < ∞`: a zero of the Jost
function at `k = iκ`, `κ > 0`, has `F'(iκ) ≠ 0`. -/
theorem jostFunctionInf_bound_state_simple_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (κ : ℝ) (hκ : 0 < κ)
    (hZero : jostFunctionInf V (I * κ) = 0) :
    deriv (jostFunctionInf V) (I * κ) ≠ 0 := by
  intro hD0
  obtain ⟨A, hA⟩ := regularSolution_bound_state_decay_shortRange V hV hInt hκ hZero
  have hA0 : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hA 0 0 le_rfl le_rfl)
    simpa using h
  set B := (∫ s in (0 : ℝ)..1, ‖V s‖) + ∫ s in Ioi (0 : ℝ), s * ‖V s‖ with hBdef
  have hB : ∀ R, 0 ≤ R → ∫ s in (0 : ℝ)..R, ‖V s‖ ≤ B := fun R hR => jsr_mass_le hV hInt hR
  have hB0 : 0 ≤ B := by simpa using hB 0 le_rfl
  set c := 2 / κ * Real.exp (2 * B / κ) * Real.exp 1 with hc
  have hc0 : 0 ≤ c := by positivity
  set T : ℝ → ℝ := fun R => (∫ s in Ioi (0 : ℝ), s * ‖V s‖) - ∫ s in (0 : ℝ)..R, s * ‖V s‖
    with hT
  have hU : IsOpen {k : ℂ | 0 < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : I * (κ : ℂ) ∈ {k : ℂ | 0 < k.im} := by
    show 0 < (I * (κ : ℂ)).im
    simpa using hκ
  have hderiv : Tendsto (fun R : ℝ => deriv (jostFunction R V) (I * κ)) atTop (𝓝 0) := by
    have h := ((jsr_tlu V hV hInt).deriv
      (eventually_atTop.mpr ⟨0, fun R hR =>
        (jostFunction_differentiable R V hR (hV.mono Icc_subset_Ici_self)).differentiableOn⟩)
      hU).tendsto_at hmem
    rw [← hD0]
    exact h
  have hkey : ∀ R, max 1 (2 / κ) ≤ R →
      2 * κ * ∫ r in (0 : ℝ)..R, (regularSolution R V (I * κ) r).re ^ 2 ≤
        A * (‖deriv (jostFunction R V) (I * κ)‖ + A * T R) + c * (A * T R) +
          A ^ 2 * Real.exp (-(2 * κ * R)) := by
    intro R hRm
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hRm
    have hRpos : 0 < R := zero_lt_one.trans_le hR1
    have hR : 0 ≤ R := hRpos.le
    have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
    have hRealR : ∀ r ∈ Icc 0 R, (V r).im = 0 := fun r hr => hReal r hr.1
    have hid := jostFunction_deriv_identity R V hR hVR (I * κ)
    have hexp : exp (-(I * (I * (κ : ℂ)) * R)) = (Real.exp (κ * R) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      rw [← mul_assoc I I, I_mul_I]
      push_cast; ring
    rw [hexp] at hid
    set p := regularSolution R V (I * κ) R with hp
    set F := jostFunction R V (I * κ) with hF
    set F' := deriv (jostFunction R V) (I * κ) with hF'
    set d := deriv (fun q => regularSolution R V q R) (I * κ) with hd
    set X := ∫ r in (0 : ℝ)..R, (regularSolution R V (I * κ) r).re ^ 2 with hX
    have hint : (∫ r in (0 : ℝ)..R, regularSolution R V (I * κ) r ^ 2) = (X : ℂ) := by
      rw [hX, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [jsr_phi_real hR hVR hRealR κ r]
      push_cast; simp
    rw [hint] at hid
    have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg hR fun r _ => sq_nonneg _
    have hXeq : 2 * (I * (κ : ℂ)) * (X : ℂ) =
        p * (Real.exp (κ * R) : ℂ) * (F' - I * R * F) - (Real.exp (κ * R) : ℂ) * F * d -
          I * p ^ 2 := by
      linear_combination -hid
    have hnX : ‖2 * (I * (κ : ℂ)) * (X : ℂ)‖ = 2 * κ * X := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hκ, abs_of_nonneg hX0]
      norm_num
    have hpA : ‖p‖ ≤ A * Real.exp (-(κ * R)) := hA R R hR le_rfl
    have hpe : ‖p‖ * Real.exp (κ * R) ≤ A := by
      calc ‖p‖ * Real.exp (κ * R) ≤ A * Real.exp (-(κ * R)) * Real.exp (κ * R) :=
            mul_le_mul_of_nonneg_right hpA (Real.exp_pos _).le
        _ = A := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hFt := jsr_F_tail V hV hInt hκ hZero hA hRpos
    have hFt' : R * Real.exp (2 * κ * R) * ‖F‖ ≤ A * T R := hFt
    have he1 : 1 ≤ Real.exp (2 * κ * R) := Real.one_le_exp (by positivity)
    have hRF : R * ‖F‖ ≤ A * T R := by
      have : R * ‖F‖ ≤ R * Real.exp (2 * κ * R) * ‖F‖ := by
        have := mul_le_mul_of_nonneg_left he1 (mul_nonneg hR (norm_nonneg F))
        nlinarith
      linarith
    have hdb := jsr_dphi_bound V hV hB hB0 hκ ((le_max_right _ _).trans hRm)
    have hen : ‖(Real.exp (κ * R) : ℂ)‖ = Real.exp (κ * R) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : ‖p * (Real.exp (κ * R) : ℂ) * (F' - I * R * F)‖ ≤ A * (‖F'‖ + A * T R) := by
      rw [norm_mul, norm_mul, hen]
      have hIRF : ‖F' - I * R * F‖ ≤ ‖F'‖ + A * T R := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hR, one_mul]
        exact hRF
      exact mul_le_mul hpe hIRF (norm_nonneg _) hA0
    have h2 : ‖(Real.exp (κ * R) : ℂ) * F * d‖ ≤ c * (A * T R) := by
      rw [norm_mul, norm_mul, hen]
      have e2 : Real.exp (2 * κ * R) = Real.exp (κ * R) * Real.exp (κ * R) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (κ * R) * ‖F‖ * ‖d‖
          ≤ Real.exp (κ * R) * ‖F‖ * (c * (R * Real.exp (κ * R))) :=
            mul_le_mul_of_nonneg_left hdb (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        _ = c * (R * Real.exp (2 * κ * R) * ‖F‖) := by rw [e2]; ring
        _ ≤ c * (A * T R) := mul_le_mul_of_nonneg_left hFt' hc0
    have h3 : ‖I * p ^ 2‖ ≤ A ^ 2 * Real.exp (-(2 * κ * R)) := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_pow]
      calc ‖p‖ ^ 2 ≤ (A * Real.exp (-(κ * R))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpA 2
        _ = A ^ 2 * Real.exp (-(2 * κ * R)) := by
            rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    rw [← hnX, hXeq]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
  have hTt : Tendsto T atTop (𝓝 0) := jsr_tail_tendsto hInt
  have hG : Tendsto (fun R : ℝ =>
      A * (‖deriv (jostFunction R V) (I * κ)‖ + A * T R) + c * (A * T R) +
        A ^ 2 * Real.exp (-(2 * κ * R))) atTop (𝓝 0) := by
    have t3 := (jsr_tendsto_exp (by positivity : (0 : ℝ) < 2 * κ)).const_mul (A ^ 2)
    have t0 := (hderiv.norm.add (hTt.const_mul A)).const_mul A
    have t2 := (hTt.const_mul A).const_mul c
    have := (t0.add t2).add t3
    have h0 : A * (‖(0 : ℂ)‖ + A * 0) + c * (A * 0) + A ^ 2 * 0 = 0 := by simp
    rw [h0] at this
    exact this
  have hV1 : ContinuousOn V (Icc 0 1) := hV.mono Icc_subset_Ici_self
  set f : ℝ → ℝ := fun r => (regularSolution 1 V (I * κ) r).re with hf
  have hfc : Continuous f := Complex.continuous_re.comp (jsr_phi_continuous zero_le_one hV1 _)
  have hpos : 0 < ∫ r in (0 : ℝ)..1, f r ^ 2 := by
    refine intervalIntegral.integral_pos zero_lt_one (hfc.pow 2).continuousOn
      (fun x _ => sq_nonneg _) ?_
    by_contra hall
    push_neg at hall
    have hzero : ∀ x ∈ Icc (0 : ℝ) 1, regularSolution 1 V (I * κ) x = 0 := by
      intro x hx
      have h := hall x hx
      have hfx : f x = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp
        (le_antisymm h (sq_nonneg _))
      rw [jsr_phi_real zero_le_one hV1 (fun r hr => hReal r hr.1) κ x]
      simp only [hf] at hfx
      rw [hfx, Complex.ofReal_zero]
    have hev : regularSolution 1 V (I * κ) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
      exact hzero x (Ioo_subset_Icc_self hx)
    have hd0 : regularSolutionDeriv 1 V (I * κ) (1 / 2) = 0 :=
      (regularSolution_hasDerivAt 1 V zero_le_one hV1 (I * κ) (1 / 2)).1.unique
        ((hasDerivAt_const (1 / 2 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev)
    exact jsr_pair_ne_zero zero_le_one hV1 (I * κ) (1 / 2)
      (hzero _ ⟨by norm_num, by norm_num⟩) hd0
  have hmono : ∀ R, 1 ≤ R → 2 * κ * ∫ r in (0 : ℝ)..1, f r ^ 2 ≤
      2 * κ * ∫ r in (0 : ℝ)..R, (regularSolution R V (I * κ) r).re ^ 2 := by
    intro R hR1
    have hR : 0 ≤ R := zero_le_one.trans hR1
    have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
    have heq : (∫ r in (0 : ℝ)..1, f r ^ 2) =
        ∫ r in (0 : ℝ)..1, (regularSolution R V (I * κ) r).re ^ 2 := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le zero_le_one] at hr
      simp only [hf, (regularSolution_eq_of_le V zero_le_one hR1 hVR (I * κ) hr).1]
    have hcR : Continuous fun r => (regularSolution R V (I * κ) r).re ^ 2 :=
      (Complex.continuous_re.comp (jsr_phi_continuous hR hVR _)).pow 2
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact intervalIntegral.integral_mono_interval le_rfl zero_le_one hR1
      (MeasureTheory.ae_of_all _ fun x => sq_nonneg _) (hcR.intervalIntegrable 0 R)
  have hle : 2 * κ * ∫ r in (0 : ℝ)..1, f r ^ 2 ≤ 0 :=
    ge_of_tendsto hG (eventually_atTop.mpr ⟨max 1 (2 / κ), fun R hR =>
      (hmono R ((le_max_left _ _).trans hR)).trans (hkey R hR)⟩)
  have : 0 < 2 * κ * ∫ r in (0 : ℝ)..1, f r ^ 2 := mul_pos (by positivity) hpos
  linarith

/-! ### Finiteness of the zeros (non-exceptional case) -/

/-- **Finitely many zeros (non-exceptional case).** For a real potential with `∫ r|V| < ∞` and
`F(0) ≠ 0`, the Jost function has finitely many zeros in the closed upper half-plane. -/
theorem jostFunctionInf_zeros_finite_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (h0 : jostFunctionInf V 0 ≠ 0) :
    Set.Finite {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} := by
  obtain ⟨hc, -, -⟩ := jostFunctionInf_continuousOn_shortRange V hV hInt
  obtain ⟨ρ, -, hρ⟩ := jsr_far (jostFunctionInf_tendsto_neg_one_shortRange V hV hInt)
  have hK : IsCompact ({k : ℂ | 0 ≤ k.im} ∩ closedBall 0 ρ) :=
    (isCompact_closedBall 0 ρ).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hsub : {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} ⊆
      {k : ℂ | 0 ≤ k.im} ∩ closedBall 0 ρ := by
    rintro k ⟨hk, hF⟩
    refine ⟨hk, mem_closedBall_zero_iff.mpr ?_⟩
    by_contra hlt
    exact hρ k hk (not_le.mp hlt).le hF
  have hclosed : IsClosed {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} :=
    hc.preimage_isClosed_of_isClosed (isClosed_le continuous_const Complex.continuous_im)
      (isClosed_singleton (x := (0 : ℂ)))
  by_contra hinf
  obtain ⟨z, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hzmem : z ∈ {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} :=
    hclosed.closure_subset (mem_closure_iff_clusterPt.mpr hacc.clusterPt)
  obtain ⟨hz0, hFz⟩ := hzmem
  rcases hz0.lt_or_eq with hpos | heq
  · have hfr : ∃ᶠ w in 𝓝[≠] z, jostFunctionInf V w = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hacc).mono fun w hw => hw.2
    exact jsr_not_frequently_zero V hV hInt hpos hfr
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← heq])
    by_cases hre : z.re = 0
    · exact h0 (by rw [hz', hre] at hFz; simpa using hFz)
    · rw [hz'] at hFz
      exact (jostFunctionInf_ne_zero_of_real_shortRange V hV hInt hReal z.re hre).2 hFz
/-! ### A continuous logarithm on a convex set -/

/-- A continuous nonvanishing function on a nonempty convex set has a continuous logarithm. -/
private lemma jsr_w_jlv_exists_continuous_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x₀ : E} (hx₀ : x₀ ∈ S) (H : E → ℂ) (hH : ContinuousOn H S)
    (hne : ∀ x ∈ S, H x ≠ 0) :
    ∃ L : E → ℂ, ContinuousOn L S ∧ ∀ x ∈ S, exp (L x) = H x := by
  have : ContractibleSpace S := hS.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  let f : C(S, ℂ) := ⟨fun k => H k, hH.domRestrict⟩
  have hf : ∀ a, f a ∈ ({0}ᶜ : Set ℂ) := fun a => hne a a.2
  obtain ⟨Lc, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (a₀ := ⟨x₀, hx₀⟩) (e₀ := log (H x₀)) (by rw [exp_log (hne x₀ hx₀)]; rfl) hf
  classical
  refine ⟨fun k => if hk : k ∈ S then Lc ⟨k, hk⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert Lc.continuous using 1
    funext a
    simp only [Set.restrict_apply, a.2, ↓reduceDIte]
  · intro k hk
    have := congrFun hL ⟨k, hk⟩
    simp only [hk, ↓reduceDIte]
    exact this

private lemma jsr_w_exists_continuous_log_uhp (H : ℂ → ℂ) (hH : ContinuousOn H {k : ℂ | 0 ≤ k.im})
    (hne : ∀ k ∈ {k : ℂ | 0 ≤ k.im}, H k ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L {k : ℂ | 0 ≤ k.im} ∧
      ∀ k ∈ {k : ℂ | 0 ≤ k.im}, exp (L k) = H k :=
  jsr_w_jlv_exists_continuous_log (convex_halfSpace_im_ge 0) (x₀ := 0) (by simp) H hH hne

/-! ### Generic lemmas -/

/-- A continuous function with values in `2πℤ` on a preconnected set is constant. -/
private lemma jsr_w_two_pi_valued_const {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsPreconnected S) {u : α → ℝ} (hu : ContinuousOn u S)
    (hint : ∀ z ∈ S, ∃ n : ℤ, u z = 2 * π * n) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    u x = u y := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  let v : α → ℝ := fun z => u z / (2 * π)
  have hv : ContinuousOn v S := hu.div_const _
  have hvint : ∀ z ∈ S, ∃ n : ℤ, v z = n := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    exact ⟨n, by simp only [v, hn]; field_simp⟩
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ v a < v b := by
    intro a ha b hb hlt
    obtain ⟨na, hna⟩ := hvint a ha
    obtain ⟨nb, hnb⟩ := hvint b hb
    rw [hna, hnb] at hlt
    have hlt' : na < nb := by exact_mod_cast hlt
    have hle : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hlt'
    obtain ⟨z, hz, hvz⟩ := hS.intermediate_value ha hb hv
      (show (na : ℝ) + 1 / 2 ∈ Icc (v a) (v b) by rw [hna, hnb]; constructor <;> linarith)
    obtain ⟨nz, hnz⟩ := hvint z hz
    rw [hnz] at hvz
    have h2 : ((2 * nz : ℤ) : ℝ) = ((2 * na + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : 2 * nz = 2 * na + 1 := by exact_mod_cast h2
    omega
  have hvv : v x = v y := le_antisymm (not_lt.mp (key y hy x hx)) (not_lt.mp (key x hx y hy))
  have := congrArg (· * (2 * π)) hvv
  simpa [v, hpi.ne'] using this

/-- A continuous function `g` with `exp ∘ g = 1` on a preconnected set is constant. -/
private lemma jsr_w_exp_eq_one_const {S : Set ℂ} (hS : IsPreconnected S) {g : ℂ → ℂ}
    (hg : ContinuousOn g S) (h1 : ∀ z ∈ S, exp (g z) = 1) {x y : ℂ} (hx : x ∈ S)
    (hy : y ∈ S) : g x = g y := by
  have hre : ∀ z ∈ S, (g z).re = 0 ∧ ∃ n : ℤ, (g z).im = 2 * π * n := by
    intro z hz
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp (h1 z hz)
    rw [hn]
    exact ⟨by simp, n, by simp; ring⟩
  have him := jsr_w_two_pi_valued_const hS (Complex.continuous_im.comp_continuousOn hg)
    (fun z hz => (hre z hz).2) hx hy
  exact Complex.ext ((hre x hx).1.trans (hre y hy).1.symm) him

/-- The part of the closed upper half-plane outside a disc is preconnected. -/
private lemma jsr_w_far_uhp_preconnected (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsPreconnected {k : ℂ | 0 ≤ k.im ∧ ρ ≤ ‖k‖} := by
  have himg : {k : ℂ | 0 ≤ k.im ∧ ρ ≤ ‖k‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ici ρ ×ˢ Icc 0 π) := by
    ext k
    constructor
    · rintro ⟨him, hn⟩
      exact ⟨(‖k‖, arg k), ⟨hn, arg_nonneg_iff.mpr him, arg_le_pi k⟩, norm_mul_exp_arg_mul_I k⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, ht0, htπ⟩, rfl⟩
      have hr0 : 0 ≤ r := hρ.trans hr
      refine ⟨?_, ?_⟩
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        exact mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ)
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hr0]
        exact hr
  rw [himg]
  exact (isPreconnected_Ici.prod isPreconnected_Icc).image _ (by fun_prop : Continuous
    fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)).continuousOn

private lemma jsr_w_arg_exp_angle (z : ℂ) : (arg (exp z) : Real.Angle) = z.im := by
  rw [arg_exp, toIocMod, Real.Angle.coe_sub, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi,
    smul_zero, sub_zero]

private lemma jsr_w_arg_prod_angle {ι : Type*} (t : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ t, f i ≠ 0) :
    (arg (∏ i ∈ t, f i) : Real.Angle) = ∑ i ∈ t, (arg (f i) : Real.Angle) := by
  classical
  revert hf
  refine Finset.induction_on t (fun _ => by simp) ?_
  intro a t ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    arg_mul_coe_angle (hf a (by simp))
      (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (by simp [hi])),
    ih fun i hi => hf i (by simp [hi])]

private lemma jsr_w_angle_coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : Real.Angle) = ∑ i ∈ t, (f i : Real.Angle) := by
  classical
  refine Finset.induction_on t (by simp) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Real.Angle.coe_add, ih]

/-! ### Limits of arguments along the real axis -/

private lemma jsr_w_tendsto_arg_add_nhds (c : ℂ) (hc : c ∈ slitPlane) :
    Tendsto (fun k : ℝ => arg ((k : ℂ) + c)) (𝓝 0) (𝓝 (arg c)) := by
  have h : Tendsto (fun k : ℝ => (k : ℂ) + c) (𝓝 0) (𝓝 c) := by
    simpa using Continuous.tendsto (f := fun k : ℝ => (k : ℂ) + c) (by fun_prop) 0
  exact (continuousAt_arg hc).tendsto.comp h

private lemma jsr_w_tendsto_arg_neg_add_nhds (c : ℂ) (hc : c ∈ slitPlane) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) (𝓝 0) (𝓝 (arg c)) := by
  have h : Tendsto (fun k : ℝ => -(k : ℂ) + c) (𝓝 0) (𝓝 c) := by
    simpa using Continuous.tendsto (f := fun k : ℝ => -(k : ℂ) + c) (by fun_prop) 0
  exact (continuousAt_arg hc).tendsto.comp h

private lemma jsr_w_tendsto_ofReal_inv_atTop :
    Tendsto (fun k : ℝ => ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℝ => ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rwa [ofReal_zero] at h

private lemma jsr_w_tendsto_arg_add_atTop (c : ℂ) :
    Tendsto (fun k : ℝ => arg ((k : ℂ) + c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℝ => 1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (jsr_w_tendsto_ofReal_inv_atTop.const_mul c).const_add 1
  have h2 : Tendsto arg (𝓝 1) (𝓝 0) := by
    simpa using (continuousAt_arg (by simp : (1 : ℂ) ∈ slitPlane)).tendsto
  refine (h2.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  simp only [Function.comp_apply]
  rw [← arg_ofReal_mul hk]
  congr 1
  push_cast
  linear_combination c * mul_inv_cancel₀ hk'

private lemma jsr_w_tendsto_arg_neg_add_atTop_of_im_pos (c : ℂ) (hc : 0 < c.im) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) atTop (𝓝 π) := by
  have h1 : Tendsto (fun k : ℝ => -1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop
      (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (jsr_w_tendsto_ofReal_inv_atTop.const_mul c).const_add (-1), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [add_im, neg_im, one_im, mul_im, ofReal_re, ofReal_im, mul_zero,
      neg_zero, zero_add]
    exact mul_nonneg hc.le (inv_nonneg.mpr hk.le)
  have h2 := tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1) (by simp) (by simp)
  refine (h2.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  simp only [Function.comp_apply]
  rw [← arg_ofReal_mul hk]
  congr 1
  push_cast
  linear_combination c * mul_inv_cancel₀ hk'

private lemma jsr_w_tendsto_arg_neg_add_atTop_of_im_neg (c : ℂ) (hc : c.im < 0) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) atTop (𝓝 (-π)) := by
  have h1 : Tendsto (fun k : ℝ => -1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop
      (𝓝[{z : ℂ | z.im < 0}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (jsr_w_tendsto_ofReal_inv_atTop.const_mul c).const_add (-1), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [add_im, neg_im, one_im, mul_im, ofReal_re, ofReal_im, mul_zero,
      neg_zero, zero_add]
    exact mul_neg_of_neg_of_pos hc (inv_pos.mpr hk)
  have h2 := tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp) (by simp)
  refine (h2.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  simp only [Function.comp_apply]
  rw [← arg_ofReal_mul hk]
  congr 1
  push_cast
  linear_combination c * mul_inv_cancel₀ hk'

/-- Limits of `arg(k + i) - arg(k - w)` along the real axis, for `w = 0` or `Im w > 0`. -/
private lemma jsr_w_arg_pair_limits (w : ℂ) (hw : w = 0 ∨ 0 < w.im) :
    ∃ A B C : ℝ,
      Tendsto (fun k : ℝ => arg ((k : ℂ) + I) - arg ((k : ℂ) - w)) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun k : ℝ => arg (-(k : ℂ) + I) - arg (-(k : ℂ) - w)) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun k : ℝ => arg ((k : ℂ) + I) - arg ((k : ℂ) - w)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℝ => arg (-(k : ℂ) + I) - arg (-(k : ℂ) - w)) atTop (𝓝 C) ∧
      A + C - B = if w = 0 then π else 2 * π := by
  have hIs : I ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hI0 := (jsr_w_tendsto_arg_add_nhds I hIs).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hI0' := (jsr_w_tendsto_arg_neg_add_nhds I hIs).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hIinf := jsr_w_tendsto_arg_add_atTop I
  have hIinf' := jsr_w_tendsto_arg_neg_add_atTop_of_im_pos I (by simp)
  rcases hw with rfl | hw
  · refine ⟨π / 2, π / 2 - π, π - π, ?_, ?_, ?_, ?_, by simp <;> ring⟩
    · rw [← arg_I, ← sub_zero (arg I)]
      refine (hI0.sub tendsto_const_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with k hk
      simp [arg_ofReal_of_nonneg (le_of_lt (mem_Ioi.mp hk))]
    · rw [← arg_I]
      refine (hI0'.sub tendsto_const_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with k hk
      have : arg (-(k : ℂ)) = π := by
        rw [← ofReal_neg]; exact arg_ofReal_of_neg (by linarith [mem_Ioi.mp hk])
      simp [this]
    · have h0 : Tendsto (fun k : ℝ => arg ((k : ℂ) - 0)) atTop (𝓝 0) := by
        simpa using jsr_w_tendsto_arg_add_atTop 0
      have := hIinf.sub h0
      simpa using this
    · refine (hIinf'.sub tendsto_const_nhds).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have : arg (-(k : ℂ)) = π := by
        rw [← ofReal_neg]; exact arg_ofReal_of_neg (by linarith)
      simp [this]
  · have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
    have hws : -w ∈ slitPlane := by simp [mem_slitPlane_iff, hw.ne']
    refine ⟨π / 2 - arg (-w), π / 2 - arg (-w), π - -π, ?_, ?_, ?_, ?_, by simp [hw0] <;> ring⟩
    · rw [← arg_I]
      simpa [sub_eq_add_neg] using hI0.sub
        ((jsr_w_tendsto_arg_add_nhds (-w) hws).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    · rw [← arg_I]
      simpa [sub_eq_add_neg] using hI0'.sub
        ((jsr_w_tendsto_arg_neg_add_nhds (-w) hws).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    · simpa [sub_eq_add_neg] using hIinf.sub (jsr_w_tendsto_arg_add_atTop (-w))
    · simpa [sub_eq_add_neg] using hIinf'.sub
        (jsr_w_tendsto_arg_neg_add_atTop_of_im_neg (-w) (by simp [hw]))

/-- **Winding count** (copied from `JostLevinson`, where it is private, with differentiability
required only in the open upper half-plane and `F(0) ≠ 0`). An `F` continuous on the closed upper
half-plane and complex-differentiable in the open one, with `F(0) ≠ 0`, with the reflection symmetry `F(-k) = conj F(k)` on the real
axis, the limit `-1` at infinity in the closed upper half-plane, finitely many zeros there, all
simple, and no zero on the positive real axis: any continuous argument `θ` of `F` on `(0, ∞)` has
limits at `0+` and at `∞`, and `θ(∞) - θ(0+) = π (N + ε/2)`, where `N` counts the zeros in the
open upper half-plane and `ε = 1` when `F(0) = 0`. -/
private lemma jsr_w_winding_count (F : ℂ → ℂ) (hF : ∀ k : ℂ, 0 < k.im → DifferentiableAt ℂ F k)
    (hFc : ContinuousOn F {k : ℂ | 0 ≤ k.im}) (hF0 : F 0 ≠ 0)
    (hsym : ∀ k : ℝ, F (-(k : ℂ)) = conj (F k))
    (hlim : Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 ≤ k.im ∧ F k = 0})
    (hsimple : ∀ k : ℂ, 0 ≤ k.im → F k = 0 → deriv F k ≠ 0)
    (hreal : ∀ k : ℝ, 0 < k → F k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → F k = ‖F k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ F k = 0} : ℝ) +
        (if F 0 = 0 then 1 / 2 else 0)) := by
  classical
  set s := hfin.toFinset with hs_def
  have hmem : ∀ k, k ∈ s ↔ 0 ≤ k.im ∧ F k = 0 := fun k => by simp [s]
  -- The zeros are `0` or lie in the open upper half-plane.
  have hdich : ∀ w ∈ s, w = 0 ∨ 0 < w.im := by
    intro w hw
    obtain ⟨him, hFw⟩ := (hmem w).mp hw
    rcases him.lt_or_eq with h | h
    · exact Or.inr h
    · left
      have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      rcases lt_trichotomy w.re 0 with hr | hr | hr
      · exfalso
        have h1 := hsym (-w.re)
        have h2 : -(((-w.re : ℝ)) : ℂ) = w := Complex.ext (by simp) (by simp [← h])
        rw [h2, hFw] at h1
        exact hreal (-w.re) (by linarith) (by simpa using h1.symm)
      · rw [hw', hr]; simp
      · rw [hw'] at hFw
        exact absurd hFw (hreal _ hr)
  set m := s.card with hm
  let Q : ℂ → ℂ := fun k => ∏ w ∈ s, (k - w)
  let Qe : ℂ → ℂ → ℂ := fun z k => ∏ w ∈ s.erase z, (k - w)
  let H : ℂ → ℂ := fun k =>
    if k ∈ s then -deriv F k * (k + I) ^ m / Qe k k else -F k * (k + I) ^ m / Q k
  have hQne : ∀ k, k ∉ s → Q k ≠ 0 := fun k hk =>
    Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => hk (h ▸ hw)
  have hQene : ∀ z k, k ∉ s.erase z → Qe z k ≠ 0 := fun z k hk =>
    Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => hk (h ▸ hw)
  have hQsplit : ∀ z ∈ s, ∀ k, Q k = (k - z) * Qe z k := fun z hz k =>
    (Finset.mul_prod_erase s (fun w => k - w) hz).symm
  have hIne : ∀ k : ℂ, 0 ≤ k.im → k + I ≠ 0 := fun k hk h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hQec : ∀ z, Continuous (Qe z) := fun z =>
    continuous_finsetProd _ fun w _ => continuous_id.sub continuous_const
  have hQc : Continuous Q := continuous_finsetProd _ fun w _ => continuous_id.sub continuous_const
  have hPc : Continuous fun x : ℂ => (x + I) ^ m := (continuous_id.add continuous_const).pow m
  -- `H` is continuous on the closed upper half-plane.
  have hHcont : ∀ k, 0 ≤ k.im → ContinuousWithinAt H {k : ℂ | 0 ≤ k.im} k := by
    intro k hk0
    by_cases hk : k ∈ s
    · have hkpos : 0 < k.im :=
        (hdich k hk).resolve_left fun h => hF0 (by have hFk := ((hmem k).mp hk).2; rwa [h] at hFk)
      refine ContinuousAt.continuousWithinAt ?_
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have hev : ∀ᶠ x in 𝓝[≠] k, -(slope F k x) * (x + I) ^ m / Qe k x = H x := by
        have h1 : ∀ᶠ x in 𝓝[≠] k, x ∉ s := by
          have : (↑(s.erase k) : Set ℂ)ᶜ ∈ 𝓝 k :=
            (s.erase k).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
          filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with x hx hxk
          intro hxs
          exact hx (Finset.mem_erase.mpr ⟨hxk, hxs⟩)
        filter_upwards [h1] with x hx
        have hFk : F k = 0 := ((hmem k).mp hk).2
        simp only [H, Q, if_neg hx, slope_def_field, hFk, sub_zero, hQsplit k hk x, div_eq_mul_inv,
          mul_inv]
        ring
      have hd := hasDerivAt_iff_tendsto_slope.mp (hF k hkpos).hasDerivAt
      have hq : Tendsto (Qe k) (𝓝[≠] k) (𝓝 (Qe k k)) :=
        (hQec k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hp : Tendsto (fun x : ℂ => (x + I) ^ m) (𝓝[≠] k) (𝓝 ((k + I) ^ m)) :=
        hPc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hne : Qe k k ≠ 0 := hQene k k (by simp)
      have hlim' := (hd.neg.mul hp).div hq hne
      simp only [H, if_pos hk]
      exact hlim'.congr' hev
    · have hopen : (↑s : Set ℂ)ᶜ ∈ 𝓝 k := s.finite_toSet.isClosed.isOpen_compl.mem_nhds hk
      have hEq : (fun x => -F x * (x + I) ^ m / Q x) =ᶠ[𝓝 k] H := by
        filter_upwards [hopen] with x hx
        simp only [H, if_neg (show x ∉ s from hx)]
      exact ((((hFc k hk0).neg.mul hPc.continuousAt.continuousWithinAt).div
        hQc.continuousAt.continuousWithinAt (hQne k hk))).congr_of_eventuallyEq
          (nhdsWithin_le_nhds hEq.symm) hEq.symm.eq_of_nhds
  -- `H` does not vanish on the closed upper half-plane.
  have hHne : ∀ k, 0 ≤ k.im → H k ≠ 0 := by
    intro k hk
    by_cases hks : k ∈ s
    · simp only [H, if_pos hks]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hsimple k hk ((hmem k).mp hks).2))
        (pow_ne_zero _ (hIne k hk))) (hQene k k (by simp))
    · simp only [H, if_neg hks]
      have hFk : F k ≠ 0 := fun h => hks ((hmem k).mpr ⟨hk, h⟩)
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hFk) (pow_ne_zero _ (hIne k hk)))
        (hQne k hks)
  -- Off the zero set, `H = -F ∏ (k + i)/(k - w)`.
  have hHform : ∀ k, k ∉ s → H k = -F k * ∏ w ∈ s, (k + I) / (k - w) := by
    intro k hk
    simp only [H, Q, if_neg hk]
    rw [Finset.prod_div_distrib, Finset.prod_const]
    ring
  obtain ⟨L, hLc, hLexp⟩ := jsr_w_exists_continuous_log_uhp H
    (fun k hk => hHcont k hk) hHne
  -- Far field: `H → 1`.
  set l := Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im} with hl
  have hne0 : ∀ᶠ k in l, k ≠ 0 :=
    mem_inf_of_left ((tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono
      fun k hk => norm_pos_iff.mp hk)
  have hnotin : ∀ᶠ k in l, k ∉ s :=
    mem_inf_of_left (Bornology.isBounded_def.mp s.finite_toSet.isBounded)
  have hratio : Tendsto (fun k => ∏ w ∈ s, (k + I) / (k - w)) l (𝓝 1) := by
    rw [show (1 : ℂ) = ∏ w ∈ s, (1 : ℂ) by simp]
    refine tendsto_finsetProd _ fun w _ => ?_
    have hinv : Tendsto (fun k : ℂ => k⁻¹) l (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have h1 : Tendsto (fun k : ℂ => (1 + I * k⁻¹) / (1 - w * k⁻¹)) l (𝓝 1) := by
      have := ((hinv.const_mul I).const_add 1).div ((hinv.const_mul w).const_sub 1) (by simp)
      simp only [mul_zero, add_zero, sub_zero, div_one] at this
      exact this
    refine h1.congr' ?_
    filter_upwards [hne0] with k hk
    rw [show (1 : ℂ) + I * k⁻¹ = (k + I) / k by rw [add_div, div_self hk, div_eq_mul_inv],
      show (1 : ℂ) - w * k⁻¹ = (k - w) / k by rw [sub_div, div_self hk, div_eq_mul_inv],
      div_div_div_cancel_right₀ hk]
  have hHlim : Tendsto H l (𝓝 1) := by
    have := hlim.neg.mul hratio
    rw [show (1 : ℂ) = -(-1) * 1 by norm_num]
    refine this.congr' ?_
    filter_upwards [hnotin] with k hk
    rw [hHform k hk]
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ k : ℂ, 0 ≤ k.im → ρ ≤ ‖k‖ → ‖H k - 1‖ < 1 := by
    have hball : ∀ᶠ k in l, ‖H k - 1‖ < 1 := by
      filter_upwards [hHlim (Metric.ball_mem_nhds 1 one_pos)] with k hk
      simpa [dist_eq_norm] using hk
    rw [hl, Filter.Eventually, mem_inf_principal, ← comap_norm_atTop] at hball
    obtain ⟨t, ht, hts⟩ := hball
    obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
    refine ⟨max a 1, le_max_right _ _, fun k hk hkn => ?_⟩
    exact hts (ha ‖k‖ ((le_max_left _ _).trans hkn)) hk
  have hslit : ∀ k : ℂ, 0 ≤ k.im → ρ ≤ ‖k‖ → H k ∈ slitPlane := by
    intro k hk hkn
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h1 := hρ k hk hkn
    have h2 := Complex.abs_re_le_norm (H k - 1)
    have h3 : (H k - 1).re = (H k).re - 1 := by simp
    rw [h3] at h2
    linarith [neg_abs_le ((H k).re - 1)]
  set D := {k : ℂ | 0 ≤ k.im ∧ ρ ≤ ‖k‖} with hD
  let g : ℂ → ℂ := fun k => L k - log (H k)
  have hgc : ContinuousOn g D := by
    refine (hLc.mono fun k (hk : k ∈ D) => hk.1).sub fun k hk => ?_
    exact (continuousAt_clog (hslit k hk.1 hk.2)).comp_continuousWithinAt
      ((hHcont k hk.1).mono fun x hx => hx.1)
  have hg1 : ∀ k ∈ D, exp (g k) = 1 := fun k hk => by
    simp only [g]
    rw [exp_sub, hLexp k hk.1, exp_log (hHne k hk.1), div_self (hHne k hk.1)]
  have hρD : ((ρ : ℝ) : ℂ) ∈ D :=
    ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]⟩
  have hgconst : ∀ k ∈ D, g k = g ρ := fun k hk =>
    jsr_w_exp_eq_one_const (jsr_w_far_uhp_preconnected ρ (by linarith)) hgc hg1 hk hρD
  set c := g ρ with hc
  have hlog1 : Tendsto log (𝓝 1) (𝓝 0) := by
    simpa using (continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto
  have hLpos : Tendsto (fun k : ℝ => L k) atTop (𝓝 c) := by
    have hto : Tendsto (fun k : ℝ => (k : ℂ)) atTop l := by
      refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_,
        tendsto_principal.mpr (Eventually.of_forall fun k => by simp)⟩
      simpa using tendsto_abs_atTop_atTop
    have hlog := hlog1.comp (hHlim.comp hto)
    have := (tendsto_const_nhds (x := c)).add hlog
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop ρ] with k hk
    have hkD : (k : ℂ) ∈ D :=
      ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hk⟩
    have := hgconst k hkD
    simp only [g, Function.comp_apply] at this ⊢
    linear_combination -this
  have hLneg : Tendsto (fun k : ℝ => L (-(k : ℂ))) atTop (𝓝 c) := by
    have hto : Tendsto (fun k : ℝ => -(k : ℂ)) atTop l := by
      refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_,
        tendsto_principal.mpr (Eventually.of_forall fun k => by simp)⟩
      simpa using tendsto_abs_atTop_atTop
    have hlog := hlog1.comp (hHlim.comp hto)
    have := (tendsto_const_nhds (x := c)).add hlog
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop ρ] with k hk
    have hkD : -(k : ℂ) ∈ D :=
      ⟨by simp, by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]; exact hk⟩
    have := hgconst _ hkD
    simp only [g, Function.comp_apply] at this ⊢
    linear_combination -this
  -- The imaginary part of `L` along the real axis.
  let Λ : ℝ → ℝ := fun k => (L k).im
  have hΛc : Continuous Λ :=
    Complex.continuous_im.comp (hLc.comp_continuous continuous_ofReal fun k => by simp)
  -- Angle bookkeeping at a real point that is not a zero.
  have hangle : ∀ x : ℝ, F x ≠ 0 → (Λ x : Real.Angle) =
      ((π + arg (F x) + ∑ w ∈ s, (arg ((x : ℂ) + I) - arg ((x : ℂ) - w)) : ℝ) : Real.Angle) := by
    intro x hFx
    have hxs : (x : ℂ) ∉ s := fun h => hFx ((hmem _).mp h).2
    have hxI : (x : ℂ) + I ≠ 0 := hIne x (by simp)
    have hxw : ∀ w ∈ s, (x : ℂ) - w ≠ 0 := fun w hw h => hxs (sub_eq_zero.mp h ▸ hw)
    have hprod_ne : ∏ w ∈ s, ((x : ℂ) + I) / ((x : ℂ) - w) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w hw => div_ne_zero hxI (hxw w hw)
    have h1 : (Λ x : Real.Angle) = arg (H x) := by
      rw [← hLexp x (by simp), jsr_w_arg_exp_angle]
    rw [h1, hHform x hxs, arg_mul_coe_angle (neg_ne_zero.mpr hFx) hprod_ne,
      arg_neg_coe_angle hFx,
      jsr_w_arg_prod_angle _ _ fun w hw => div_ne_zero hxI (hxw w hw), Real.Angle.coe_add,
      Real.Angle.coe_add, jsr_w_angle_coe_sum]
    rw [Finset.sum_congr rfl fun w hw => arg_div_coe_angle hxI (hxw w hw)]
    simp only [Real.Angle.coe_sub]
    abel
  -- The argument of `F` in terms of `θ` on both half-axes.
  have hargpos : ∀ k : ℝ, 0 < k → (arg (F k) : Real.Angle) = θ k := by
    intro k hk
    have hn : 0 < ‖F k‖ := norm_pos_iff.mpr (hreal k hk)
    rw [hθ k hk, arg_ofReal_mul hn, jsr_w_arg_exp_angle]
    simp
  have hargneg : ∀ k : ℝ, 0 < k → (arg (F (-(k : ℂ))) : Real.Angle) = -θ k := by
    intro k hk
    rw [hsym k, arg_conj_coe_angle, hargpos k hk]
  have hFneg : ∀ k : ℝ, 0 < k → F (-(k : ℂ)) ≠ 0 := by
    intro k hk h
    rw [hsym k] at h
    exact hreal k hk (by simpa using h)
  let Ep : ℝ → ℝ := fun k => ∑ w ∈ s, (arg ((k : ℂ) + I) - arg ((k : ℂ) - w))
  let En : ℝ → ℝ := fun k => ∑ w ∈ s, (arg (-(k : ℂ) + I) - arg (-(k : ℂ) - w))
  -- Continuity of the explicit arguments on `(0, ∞)`.
  have hIs : ∀ x : ℝ, (x : ℂ) + I ∈ slitPlane := fun x => by simp [mem_slitPlane_iff]
  have hEpc : ContinuousOn Ep (Ioi 0) := by
    refine continuousOn_finsetSum _ fun w hw => ?_
    intro k hk
    have hk : 0 < k := hk
    have hsl : (k : ℂ) - w ∈ slitPlane := by
      rcases hdich w hw with rfl | hw'
      · simp [mem_slitPlane_iff, hk]
      · simp [mem_slitPlane_iff, hw'.ne']
    exact (((continuousAt_arg (hIs k)).comp (f := fun k : ℝ => (k : ℂ) + I) (by fun_prop)).sub
      ((continuousAt_arg hsl).comp (f := fun k : ℝ => (k : ℂ) - w) (by fun_prop))).continuousWithinAt
  have hEnc : ContinuousOn En (Ioi 0) := by
    refine continuousOn_finsetSum _ fun w hw => ?_
    have h1 : ContinuousOn (fun k : ℝ => arg (-(k : ℂ) + I)) (Ioi 0) := fun k _ =>
      ((continuousAt_arg (by simp [mem_slitPlane_iff])).comp
        (f := fun k : ℝ => -(k : ℂ) + I) (by fun_prop)).continuousWithinAt
    refine h1.sub ?_
    rcases hdich w hw with rfl | hw'
    · refine (continuousOn_const (c := π)).congr fun k hk => ?_
      have hk : 0 < k := hk
      show arg (-(k : ℂ) - 0) = π
      rw [sub_zero, ← ofReal_neg]
      exact arg_ofReal_of_neg (by linarith)
    · intro k _
      have hsl : -(k : ℂ) - w ∈ slitPlane := by simp [mem_slitPlane_iff, hw'.ne']
      exact ((continuousAt_arg hsl).comp
        (f := fun k : ℝ => -(k : ℂ) - w) (by fun_prop)).continuousWithinAt
  -- Integer offsets are constant on `(0, ∞)`.
  have hpos_const : ∀ k : ℝ, 0 < k →
      Λ k - (π + θ k + Ep k) = Λ 1 - (π + θ 1 + Ep 1) := by
    intro k hk
    refine jsr_w_two_pi_valued_const (S := Ioi 0) isPreconnected_Ioi
      ((hΛc.continuousOn.sub ((continuousOn_const.add hθc).add hEpc))) ?_ hk (mem_Ioi.mpr one_pos)
    intro z hz
    have hz : 0 < z := hz
    have h := hangle z (hreal z hz)
    have h2 : (Λ z : Real.Angle) = ((π + θ z + Ep z : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_add, ← hargpos z hz, ← Real.Angle.coe_add,
        ← Real.Angle.coe_add]
      exact h
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h2
  have hneg_const : ∀ k : ℝ, 0 < k →
      Λ (-k) - (π - θ k + En k) = Λ (-1) - (π - θ 1 + En 1) := by
    intro k hk
    refine jsr_w_two_pi_valued_const (S := Ioi 0) (u := fun k => Λ (-k) - (π - θ k + En k))
      isPreconnected_Ioi
      (((hΛc.comp continuous_neg).continuousOn.sub
        ((continuousOn_const.sub hθc).add hEnc))) ?_ hk (mem_Ioi.mpr one_pos)
    intro z hz
    have hz : 0 < z := hz
    have h := hangle (-z) (by rw [ofReal_neg]; exact hFneg z hz)
    simp only [ofReal_neg] at h
    have h2 : (Λ (-z) : Real.Angle) = ((π - θ z + En z : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_sub, sub_eq_add_neg, ← hargneg z hz,
        ← Real.Angle.coe_add, ← Real.Angle.coe_add]
      exact h
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h2
  set Up := Λ 1 - (π + θ 1 + Ep 1) with hUp
  set Un := Λ (-1) - (π - θ 1 + En 1) with hUn
  choose! A B C hA hB hC hD hsum using fun w (hw : w ∈ s) => jsr_w_arg_pair_limits w (hdich w hw)
  have hEp0 : Tendsto Ep (𝓝[>] 0) (𝓝 (∑ w ∈ s, A w)) := tendsto_finsetSum _ hA
  have hEn0 : Tendsto En (𝓝[>] 0) (𝓝 (∑ w ∈ s, B w)) := tendsto_finsetSum _ hB
  have hEpinf : Tendsto Ep atTop (𝓝 0) := by
    have := (tendsto_finsetSum s hC : Tendsto Ep atTop (𝓝 (∑ w ∈ s, (0 : ℝ))))
    rwa [Finset.sum_const_zero] at this
  have hEninf : Tendsto En atTop (𝓝 (∑ w ∈ s, C w)) := tendsto_finsetSum _ hD
  have hΛ0 : Tendsto Λ (𝓝[>] 0) (𝓝 (Λ 0)) := (hΛc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hΛ0' : Tendsto (fun k => Λ (-k)) (𝓝[>] 0) (𝓝 (Λ 0)) := by
    have := ((hΛc.comp continuous_neg).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [Function.comp_def, neg_zero] at this
    exact this
  have hΛinf : Tendsto Λ atTop (𝓝 c.im) := (Complex.continuous_im.tendsto c).comp hLpos
  have hΛinf' : Tendsto (fun k => Λ (-k)) atTop (𝓝 c.im) := by
    refine ((Complex.continuous_im.tendsto c).comp hLneg).congr fun k => ?_
    simp [Λ]
  have hT1 : Tendsto θ (𝓝[>] 0) (𝓝 (Λ 0 - π - ∑ w ∈ s, A w - Up)) := by
    refine (((hΛ0.sub_const π).sub hEp0).sub_const Up).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have := hpos_const k hk
    linarith
  have hT2 : Tendsto θ (𝓝[>] 0) (𝓝 (-Λ 0 + π + ∑ w ∈ s, B w + Un)) := by
    refine (((hΛ0'.neg.add_const π).add hEn0).add_const Un).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have := hneg_const k hk
    linarith
  have hT3 : Tendsto θ atTop (𝓝 (c.im - π - 0 - Up)) := by
    refine (((hΛinf.sub_const π).sub hEpinf).sub_const Up).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have := hpos_const k hk
    linarith
  have hT4 : Tendsto θ atTop (𝓝 (-c.im + π + ∑ w ∈ s, C w + Un)) := by
    refine (((hΛinf'.neg.add_const π).add hEninf).add_const Un).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have := hneg_const k hk
    linarith
  have e1 := tendsto_nhds_unique hT1 hT2
  have e2 := tendsto_nhds_unique hT3 hT4
  have hs : ∑ w ∈ s, A w + ∑ w ∈ s, C w - ∑ w ∈ s, B w =
      ∑ w ∈ s, (if w = 0 then π else 2 * π) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hsum
  have hset : {k : ℂ | 0 < k.im ∧ F k = 0} = ↑(s.filter fun x => ¬x = 0) := by
    ext k
    simp only [Finset.coe_filter, mem_setOf_eq, hmem]
    constructor
    · rintro ⟨him, hFk⟩
      exact ⟨⟨him.le, hFk⟩, fun h => by rw [h] at him; simp at him⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩
      exact ⟨(hdich k ((hmem k).mpr ⟨h1, h2⟩)).resolve_left hne, h2⟩
  have hN : (s.filter fun x => ¬x = 0).card = Set.ncard {k : ℂ | 0 < k.im ∧ F k = 0} := by
    rw [hset, Set.ncard_coe_finset]
  have hcount : ∑ w ∈ s, (if w = 0 then π else 2 * π) =
      π * (2 * (Set.ncard {k : ℂ | 0 < k.im ∧ F k = 0} : ℝ) +
        2 * (if F 0 = 0 then 1 / 2 else 0)) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.filter_eq', hN]
    by_cases h0 : F 0 = 0
    · have h0s : (0 : ℂ) ∈ s := (hmem 0).mpr ⟨le_rfl, h0⟩
      rw [if_pos h0s, if_pos h0, Finset.card_singleton]
      push_cast
      ring
    · have h0s : (0 : ℂ) ∉ s := fun h => h0 ((hmem 0).mp h).2
      rw [if_neg h0s, if_neg h0, Finset.card_empty]
      push_cast
      ring
  refine ⟨_, _, hT1, hT3, ?_⟩
  linear_combination (1 / 2) * e2 - (1 / 2) * e1 + (1 / 2) * hs + (1 / 2) * hcount


/-! ### Levinson's theorem (non-exceptional case) -/

/-- A continuous argument of the Jost function on `(0, ∞)` exists (real potential with
`∫ r|V| < ∞`). -/
theorem jostFunctionInf_continuous_arg_exists_shortRange (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
      ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I) := by
  have hc : ContinuousOn (fun k : ℝ => jostFunctionInf V k) (Ioi 0) :=
    (jostFunctionInf_continuousOn_shortRange V hV hInt).1.comp continuous_ofReal.continuousOn
      (fun k _ => by show (0 : ℝ) ≤ ((k : ℂ)).im; simp)
  obtain ⟨L, hLc, hL⟩ := jsr_w_jlv_exists_continuous_log (convex_Ioi (0 : ℝ)) (x₀ := 1)
    (mem_Ioi.mpr one_pos) _ hc
    fun k hk => (jostFunctionInf_ne_zero_of_real_shortRange V hV hInt hReal k (ne_of_gt hk)).2
  refine ⟨fun k => (L k).im, Complex.continuous_im.comp_continuousOn hLc, fun k hk => ?_⟩
  rw [← hL k hk, Complex.norm_exp, ofReal_exp, ← exp_add, re_add_im]

/-- **Levinson's theorem for short-range potentials, non-exceptional case.** For a real potential
continuous on `[0, ∞)` with `∫₀^∞ r|V(r)| dr < ∞` (s-wave) and `F(0) ≠ 0`, any continuous
argument `θ` of the Jost function on `(0, ∞)` has limits at `0+` and `+∞`, and
`θ(∞) - θ(0+) = π N`, with `N` the number of zeros of `F` in the open upper half-plane (bound
states). With the phase shift `δ = -θ` this is `δ(0) - δ(∞) = π N`. -/
theorem jostFunctionInf_levinson_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (h0 : jostFunctionInf V 0 ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf V k = 0} : ℝ) := by
  obtain ⟨hc, hD, -⟩ := jostFunctionInf_continuousOn_shortRange V hV hInt
  have hU : IsOpen {k : ℂ | 0 < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsimple : ∀ k : ℂ, 0 ≤ k.im → jostFunctionInf V k = 0 →
      deriv (jostFunctionInf V) k ≠ 0 := by
    intro k hk hF
    rcases hk.lt_or_eq with h | h
    · obtain ⟨hre, -⟩ := jostFunctionInf_upper_zero_eq_shortRange V hV hInt hReal k h hF
      have hk' : k = I * (k.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
      rw [hk'] at hF ⊢
      exact jostFunctionInf_bound_state_simple_shortRange V hV hInt hReal k.im h hF
    · exfalso
      have hk' : k = (k.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      by_cases hre : k.re = 0
      · exact h0 (by rw [hk', hre] at hF; simpa using hF)
      · rw [hk'] at hF
        exact (jostFunctionInf_ne_zero_of_real_shortRange V hV hInt hReal k.re hre).2 hF
  obtain ⟨θ₀, θ₁, h1, h2, h3⟩ := jsr_w_winding_count (jostFunctionInf V)
    (fun k hk => hD.differentiableAt (hU.mem_nhds hk)) hc h0
    (fun k => by
      have h := jostFunctionInf_conj_shortRange V hV hInt hReal (k : ℂ) (by simp)
      simpa [Complex.conj_ofReal] using h)
    (jostFunctionInf_tendsto_neg_one_shortRange V hV hInt)
    (jostFunctionInf_zeros_finite_shortRange V hV hInt hReal h0) hsimple
    (fun k hk => (jostFunctionInf_ne_zero_of_real_shortRange V hV hInt hReal k hk.ne').2) θ hθc hθ
  refine ⟨θ₀, θ₁, h1, h2, ?_⟩
  rw [h3, if_neg h0, add_zero]

end Coelestis.AdvancedQuantum
