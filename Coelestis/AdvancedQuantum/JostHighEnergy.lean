import Coelestis.AdvancedQuantum.CompactSupportRegularSolution

/-!
# QA-07 · High-energy limit of the s-wave Jost function in the closed upper half-plane

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a potential
supported in `[0, R]`, let `F(k) = W(φ, e^{ikr})(R)` be the Jost function of QA-43. Then
`F(k) = -1 - ∫₀ᴿ e^{iks} V(s) φ(k, s) ds`, and `F(k) → -1` as `|k| → ∞` with `Im k ≥ 0`,
with the explicit rate `|F(k) + 1| ≤ 2BR/|k|` once `|k| ≥ 2BR`, where `B` bounds `|V|`.
In this convention the free Jost function is identically `-1`. This is the high-energy input
of Levinson's theorem: the argument of `F` returns to its free value at infinity.

**Setting and assumptions.** As in `CompactSupportRegularSolution`: `0 ≤ R`, `V : ℝ → ℂ`
continuous on `[0, R]` (complex values allowed). Values of `V` outside `[0, R]` are not used.

**Proof sketch.**
* `h(r) = e^{ikr}(ik φ(r) - φ'(r))` has `h' = -e^{ikr} V φ` and `h(0) = -1`, `h(R) = F(k)`.
* Variation of constants, from the derivative of `sin(k(r-s))/k · φ'(s) + cos(k(r-s)) φ(s)`:
  `φ(r) = sin(kr)/k + ∫₀ʳ sin(k(r-s))/k · V(s) φ(s) ds` for `k ≠ 0`.
* `|sin z| ≤ e^{|Im z|}`. With `y = Im k ≥ 0`, let `M` be the maximum of `e^{-yr}|φ(r)|` on
  `[0, R]`. The integral equation gives `M ≤ 1/|k| + RBM/|k|`, so `M ≤ 2/|k|` when
  `2BR ≤ |k|`. Then `|e^{iks} V φ| ≤ 2B/|k|` and `|F + 1| ≤ 2BR/|k|`.

**Results.**
* `jostFunction_eq_neg_one_sub_integral`: `F(k) = -1 - ∫₀ᴿ e^{iks} V φ`.
* `regularSolution_volterra`: the Volterra integral equation for `k ≠ 0`.
* `regularSolution_norm_le`: `|φ(k, r)| ≤ (2/|k|) e^{Im k · r}` for `Im k ≥ 0`, `|k| ≥ 2BR`.
* `jostFunction_add_one_norm_le`: `|F(k) + 1| ≤ 2BR/|k|` for `Im k ≥ 0`, `|k| ≥ 2BR`.
* `jostFunction_tendsto_neg_one`: `F → -1` along `|k| → ∞` within `Im k ≥ 0`.

**Not covered.** The phase shift and the argument-principle count; potentials without compact
support; higher partial waves.

Catalogue: partial QA-07, built on QA-43. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Interval

namespace Coelestis.AdvancedQuantum

/-! ### Helper lemmas -/

private lemma jhe_clamped_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : Continuous (clampedPotential R V) :=
  hV.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun s => clampedPotential_arg_mem hR s)

private lemma jhe_clamped_eq {R : ℝ} {V : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc 0 R) :
    clampedPotential R V s = V s := by
  simp only [clampedPotential, min_eq_right hs.2, max_eq_right hs.1]

private lemma jhe_phi_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) : Continuous (regularSolution R V k) :=
  continuous_iff_continuousAt.mpr fun r =>
    (regularSolution_hasDerivAt R V hR hV k r).1.continuousAt

private lemma jhe_norm_sin_le (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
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

/-! ### The Jost function as a perturbation of `-1` -/

/-- `F(k) = -1 - ∫₀ᴿ e^{iks} V(s) φ(k, s) ds`. -/
theorem jostFunction_eq_neg_one_sub_integral (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    jostFunction R V k =
      -1 - ∫ s in (0 : ℝ)..R, exp (I * k * s) * V s * regularSolution R V k s := by
  have hE : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (I * k * s)) (exp (I * k * s) * (I * k)) s := by
    intro s
    have h := ((hasDerivAt_id s).ofReal_comp.const_mul (I * k)).cexp
    simpa using h
  have hh : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => exp (I * k * s) *
        (I * k * regularSolution R V k s - regularSolutionDeriv R V k s))
      (-(exp (I * k * s) * clampedPotential R V s * regularSolution R V k s)) s := by
    intro s
    obtain ⟨h1, h2⟩ := regularSolution_hasDerivAt R V hR hV k s
    convert (hE s).mul ((h1.const_mul (I * k)).sub h2) using 1
    simp only [Pi.sub_apply]
    linear_combination (-(exp (I * k * s) * k ^ 2 * regularSolution R V k s)) * I_sq
  have hcont : Continuous fun s : ℝ =>
      -(exp (I * k * s) * clampedPotential R V s * regularSolution R V k s) := by
    have h1 := jhe_clamped_continuous hR hV
    have h2 := jhe_phi_continuous hR hV k
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun s _ => hh s) (hcont.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_neg] at hint
  have hcongr : (∫ s in (0 : ℝ)..R,
      exp (I * k * s) * clampedPotential R V s * regularSolution R V k s) =
      ∫ s in (0 : ℝ)..R, exp (I * k * s) * V s * regularSolution R V k s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hR] at hs
    simp only [jhe_clamped_eq hs]
  rw [hcongr] at hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, (regularSolution_zero R V k).1,
    (regularSolution_zero R V k).2, one_mul] at hint
  rw [jostFunction_eq_edge]
  linear_combination -hint

/-- Variation of constants: for `k ≠ 0` and `r ∈ [0, R]`,
`φ(k, r) = sin(kr)/k + ∫₀ʳ sin(k(r-s))/k · V(s) φ(k, s) ds`. -/
theorem regularSolution_volterra (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (hk : k ≠ 0) (r : ℝ) (hr : r ∈ Icc 0 R) :
    regularSolution R V k r = sin (k * r) / k +
      ∫ s in (0 : ℝ)..r, sin (k * ((r : ℂ) - (s : ℂ))) / k * V s * regularSolution R V k s := by
  have hS : ∀ s : ℝ, HasDerivAt (fun s : ℝ => k * ((r : ℂ) - (s : ℂ))) (-k) s := by
    intro s
    have h := ((hasDerivAt_id s).ofReal_comp.const_sub (r : ℂ)).const_mul k
    simpa using h
  have hg : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => sin (k * ((r : ℂ) - (s : ℂ))) / k * regularSolutionDeriv R V k s +
        cos (k * ((r : ℂ) - (s : ℂ))) * regularSolution R V k s)
      (sin (k * ((r : ℂ) - (s : ℂ))) / k * clampedPotential R V s *
        regularSolution R V k s) s := by
    intro s
    obtain ⟨h1, h2⟩ := regularSolution_hasDerivAt R V hR hV k s
    have hsin : HasDerivAt (fun s : ℝ => sin (k * ((r : ℂ) - (s : ℂ))))
        (cos (k * ((r : ℂ) - (s : ℂ))) * (-k)) s := (Complex.hasDerivAt_sin _).comp s (hS s)
    have hcos : HasDerivAt (fun s : ℝ => cos (k * ((r : ℂ) - (s : ℂ))))
        (-sin (k * ((r : ℂ) - (s : ℂ))) * (-k)) s := (Complex.hasDerivAt_cos _).comp s (hS s)
    convert ((hsin.div_const k).mul h2).add (hcos.mul h1) using 1
    field_simp
    ring
  have hcont : Continuous fun s : ℝ => sin (k * ((r : ℂ) - (s : ℂ))) / k *
      clampedPotential R V s * regularSolution R V k s := by
    have h1 := jhe_clamped_continuous hR hV
    have h2 := jhe_phi_continuous hR hV k
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
    (fun s _ => hg s) (hcont.intervalIntegrable 0 r)
  have hcongr : (∫ s in (0 : ℝ)..r, sin (k * ((r : ℂ) - (s : ℂ))) / k *
      clampedPotential R V s * regularSolution R V k s) =
      ∫ s in (0 : ℝ)..r, sin (k * ((r : ℂ) - (s : ℂ))) / k * V s *
        regularSolution R V k s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.1] at hs
    simp only [jhe_clamped_eq (⟨hs.1, hs.2.trans hr.2⟩ : s ∈ Icc 0 R)]
  rw [hcongr] at hint
  simp only [sub_self, mul_zero, Complex.sin_zero, zero_div, zero_mul, Complex.cos_zero,
    one_mul, zero_add, Complex.ofReal_zero, sub_zero, (regularSolution_zero R V k).1,
    (regularSolution_zero R V k).2, mul_one, add_zero] at hint
  linear_combination -hint

/-! ### High-energy bounds -/

/-- For `Im k ≥ 0` and `|k| ≥ 2BR`, `|φ(k, r)| ≤ (2/|k|) e^{Im k · r}` on `[0, R]`. -/
theorem regularSolution_norm_le (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hk : 0 ≤ k.im) (hk0 : k ≠ 0) (hkR : 2 * B * R ≤ ‖k‖) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤ 2 / ‖k‖ * Real.exp (k.im * r) := by
  have hK : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR⟩)
  set y := k.im with hy
  let ψ : ℝ → ℝ := fun r => ‖regularSolution R V k r‖ * Real.exp (-(y * r))
  have hψc : Continuous ψ := by
    have := jhe_phi_continuous hR hV k
    fun_prop
  obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hR⟩ hψc.continuousOn
  set M := ψ r0 with hM
  have hψM : ∀ s ∈ Icc 0 R, ψ s ≤ M := fun s hs => hmax hs
  have hM0 : 0 ≤ M := by positivity
  have hφs : ∀ s ∈ Icc 0 R, ‖regularSolution R V k s‖ ≤ M * Real.exp (y * s) := by
    intro s hs
    have h := hψM s hs
    have hpos := Real.exp_pos (y * s)
    have : ‖regularSolution R V k s‖ = ψ s * Real.exp (y * s) := by
      simp only [ψ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right h hpos.le
  -- The key estimate from the integral equation.
  have hkey : ∀ t ∈ Icc 0 R, ‖regularSolution R V k t‖ ≤
      Real.exp (y * t) / ‖k‖ + B * M * Real.exp (y * t) / ‖k‖ * R := by
    intro t ht
    rw [regularSolution_volterra R V hR hV k hk0 t ht]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div]
      refine div_le_div_of_nonneg_right ((jhe_norm_sin_le _).trans (le_of_eq ?_)) hK.le
      congr 1
      have : (k * (t : ℂ)).im = y * t := by simp [hy]
      rw [this, abs_of_nonneg (mul_nonneg hk ht.1)]
    · have hC : ∀ s ∈ Ι (0 : ℝ) t, ‖sin (k * ((t : ℂ) - (s : ℂ))) / k * V s *
          regularSolution R V k s‖ ≤ B * M * Real.exp (y * t) / ‖k‖ := by
        intro s hs
        rw [Set.uIoc_of_le ht.1] at hs
        have hsI : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hsin : ‖sin (k * ((t : ℂ) - (s : ℂ)))‖ ≤ Real.exp (y * (t - s)) := by
          refine (jhe_norm_sin_le _).trans (le_of_eq ?_)
          congr 1
          have : (k * ((t : ℂ) - (s : ℂ))).im = y * (t - s) := by simp [hy]
          rw [this, abs_of_nonneg (mul_nonneg hk (by linarith [hs.2]))]
        rw [norm_mul, norm_mul, norm_div]
        have hexp : Real.exp (y * (t - s)) * Real.exp (y * s) = Real.exp (y * t) := by
          rw [← Real.exp_add]; ring_nf
        calc ‖sin (k * ((t : ℂ) - (s : ℂ)))‖ / ‖k‖ * ‖V s‖ * ‖regularSolution R V k s‖
            ≤ Real.exp (y * (t - s)) / ‖k‖ * B * (M * Real.exp (y * s)) := by
              gcongr
              · exact hB s hsI
              · exact hφs s hsI
          _ = B * M * Real.exp (y * t) / ‖k‖ := by
              rw [← hexp]; ring
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hC).trans ?_
      rw [sub_zero, abs_of_nonneg ht.1]
      have : 0 ≤ B * M * Real.exp (y * t) / ‖k‖ := by positivity
      exact mul_le_mul_of_nonneg_left ht.2 this
  -- The maximum is at most `2/|k|`.
  have hMle : M ≤ 2 / ‖k‖ := by
    have h := hkey r0 hr0
    have hpos := Real.exp_pos (y * r0)
    have hψr0 : M * Real.exp (y * r0) = ‖regularSolution R V k r0‖ := by
      simp only [hM, ψ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [← hψr0] at h
    have h' : M * ‖k‖ ≤ 1 + B * M * R := by
      have h2 : M * Real.exp (y * r0) * ‖k‖ ≤ (1 + B * M * R) * Real.exp (y * r0) := by
        have := mul_le_mul_of_nonneg_right h hK.le
        calc M * Real.exp (y * r0) * ‖k‖
            ≤ (Real.exp (y * r0) / ‖k‖ + B * M * Real.exp (y * r0) / ‖k‖ * R) * ‖k‖ := this
          _ = (1 + B * M * R) * Real.exp (y * r0) := by field_simp
      nlinarith
    rw [le_div_iff₀ hK]
    nlinarith [mul_le_mul_of_nonneg_left hkR hM0]
  calc ‖regularSolution R V k r‖ ≤ M * Real.exp (y * r) := hφs r hr
    _ ≤ 2 / ‖k‖ * Real.exp (y * r) :=
        mul_le_mul_of_nonneg_right hMle (Real.exp_pos _).le

/-- For `Im k ≥ 0` and `|k| ≥ 2BR`, `|F(k) + 1| ≤ 2BR/|k|`. -/
theorem jostFunction_add_one_norm_le (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hk : 0 ≤ k.im) (hk0 : k ≠ 0) (hkR : 2 * B * R ≤ ‖k‖) :
    ‖jostFunction R V k + 1‖ ≤ 2 * B * R / ‖k‖ := by
  have hK : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR⟩)
  have hF : jostFunction R V k + 1 =
      -∫ s in (0 : ℝ)..R, exp (I * k * s) * V s * regularSolution R V k s := by
    rw [jostFunction_eq_neg_one_sub_integral R V hR hV k]; ring
  rw [hF, norm_neg]
  have hC : ∀ s ∈ Ι (0 : ℝ) R, ‖exp (I * k * s) * V s * regularSolution R V k s‖ ≤
      2 * B / ‖k‖ := by
    intro s hs
    rw [Set.uIoc_of_le hR] at hs
    have hsI : s ∈ Icc 0 R := ⟨hs.1.le, hs.2⟩
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (I * k * (s : ℂ)).re = -(k.im * s) := by simp
    rw [hre]
    have hφ := regularSolution_norm_le R V hR hV B hB k hk hk0 hkR s hsI
    calc Real.exp (-(k.im * s)) * ‖V s‖ * ‖regularSolution R V k s‖
        ≤ Real.exp (-(k.im * s)) * B * (2 / ‖k‖ * Real.exp (k.im * s)) := by
          gcongr
          exact hB s hsI
      _ = 2 * B / ‖k‖ := by
          rw [show Real.exp (-(k.im * s)) * B * (2 / ‖k‖ * Real.exp (k.im * s)) =
            2 * B / ‖k‖ * (Real.exp (-(k.im * s)) * Real.exp (k.im * s)) by ring,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hC).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_nonneg hR]
  ring

/-- `F(k) → -1` as `|k| → ∞` within the closed upper half-plane. -/
theorem jostFunction_tendsto_neg_one (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) :
    Tendsto (jostFunction R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : Tendsto (fun k : ℂ => ‖k‖) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hlim : Tendsto (fun k : ℂ => 2 * B * R / ‖k‖)
      (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 0) := by
    simpa [div_eq_mul_inv] using hnorm.inv_tendsto_atTop.const_mul (2 * B * R)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ k in Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im},
      max (2 * B * R) 1 ≤ ‖k‖ := hnorm.eventually (eventually_ge_atTop _)
  filter_upwards [hev, mem_inf_of_right (mem_principal_self _)]
    with k hkn hkim
  have hk0 : k ≠ 0 := by
    intro h; rw [h, norm_zero] at hkn; linarith [le_max_right (2 * B * R) 1]
  rw [sub_neg_eq_add]
  exact jostFunction_add_one_norm_le R V hR hV B hB k hkim hk0 ((le_max_left _ _).trans hkn)

end Coelestis.AdvancedQuantum
