import Coelestis.AdvancedQuantum.CompactSupportRegularSolution
import Coelestis.AdvancedQuantum.LevinsonThresholdOrder

/-!
# QA-07 · The `ℓ = 1` Jost function for a compactly supported potential

**Theory.** For the `p`-wave (`ℓ = 1`) radial Schrödinger equation
`-φ'' + (2/r² + V) φ = k² φ` with a potential supported in `[0, R]`, the regular solution
`φ₁ ~ r²`, the outgoing exterior solution `f₁ = e^{ikr}(k + i/r)` and the Jost function
`F₁(k) = W(φ₁, f₁)(R)/(3i)` (normalised to `-1` for `V = 0`) supply the analytic input of
Levinson's theorem for higher partial waves. This module constructs them and proves the hypotheses
of the counting step `levinson_count_even_threshold` (QA-07.7) that do not involve large `|k|` or
the upper-half-plane zeros.

**Setting and assumptions.** `0 < R` (or `0 ≤ R` where stated); `V : ℝ → ℂ` continuous on
`[0, R]` and, where stated, real there (`(V r).im = 0`). Values of `V` outside `[0, R]` are not
used (the construction uses `clampedPotential R V`).

**Construction.** Writing `φ₁ = r² w`, the singular equation becomes the bounded Volterra equation
`w(r) = 1 + r² ∫₀¹ (t - t⁴)/3 · (V(rt) - k²) w(rt) dt` on `[0, R]`, solved by a Picard series with
terms bounded by `((M + |k|²) r²)ⁿ / n!`. Each term is jointly continuous and holomorphic in
`E = k²`, so `w` is too. The substitution `s = rt` gives
`w = 1 + (1/3)∫₀ʳ s h - (1/(3r³))∫₀ʳ s⁴ h` with `h = (V - k²) w`, from which `w' = r⁻⁴∫₀ʳ s⁴ h`
and the `ℓ = 1` equation for `φ₁` follow on `(0, R]`.

**Results.** `regularSolution1_reduced_volterra` existence and `regularSolution1_reduced_unique` uniqueness for the Volterra equation; `regularSolution1_ode` the
radial equation; `regularSolution1_origin` `φ₁ ~ r²` at the origin; `regularSolution1_differentiable` analyticity in `k`; `exteriorSolution1_ode` the
exterior solution; `jostFunction1_differentiable` `F₁` entire; `jostFunction1_conj` reflection symmetry; `jostFunction1_threshold` threshold:
`F₁'(0) = 0`, `F₁(0) = 0` iff the zero-energy solution matches `c/r`, and then the zero at `k = 0`
has order exactly two; `jostFunction1_ne_zero_of_pos` no zeros on the positive real axis; `jostFunction1_levinson` the Levinson count
`θ(∞) - θ(0+) = π · #{Im k ≥ 0, F₁(k) = 0}` from QA-07.7, with the remaining hypotheses explicit.

**Proof of the exact threshold order.** With `a = φ₁(0, R)`, `F₁(0) = 0` means `φ₁'(0, R) = -a/R`.
The energy Wronskian `W(φ_{E₁}, φ_{E₂})(R) = (E₁ - E₂)∫₀ᴿ φ_{E₁}φ_{E₂}` (boundary term at `0`
vanishes because `φ ~ r²`) gives the exact decomposition
`F₁(k)/k² = J(k²)/(3Ra) + (a/3)e^{ikR} + O(k²)`, `J(E) = ∫₀ᴿ φ₀ φ_E`, hence
`G(0) = (∫₀ᴿ φ₀² + R a²)/(3Ra)`, a positive real over a nonzero real. `a ≠ 0` and the absence of
real zeros follow from the same Wronskian: `φ_E(R) = φ_E'(R) = 0` for real `E` would force
`∫₀ᴿ φ_E² = 0`, impossible because `φ_E/r² → 1`.

**Not covered.** The high-energy limit `F₁ → -1` in the closed upper half-plane; finiteness and
simplicity of the zeros in the open upper half-plane (and that they lie on the imaginary axis);
general `ℓ ≥ 2`; potentials without compact support. These remain explicit hypotheses of
`jostFunction1_levinson`.

Catalogue: partial QA-07 (unnumbered `jostFunction1_threshold`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum


/-- Kernel of the rescaled `ℓ = 1` Volterra equation, `(t - t⁴)/3`. -/
noncomputable def pw1Kernel (t : ℝ) : ℂ := (((t - t ^ 4) / 3 : ℝ) : ℂ)

/-- Picard terms of `w(r) = 1 + r² ∫₀¹ (t - t⁴)/3 · (W(rt) - E) w(rt) dt`. -/
noncomputable def pw1Term (W : ℝ → ℂ) : ℕ → ℂ → ℝ → ℂ
  | 0 => fun _ _ => 1
  | n + 1 => fun E r => (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (r * t) - E) * pw1Term W n E (r * t))

/-- The reduced regular solution `w = φ / r²` of the `ℓ = 1` equation. -/
noncomputable def pw1Reduced (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ :=
  ∑' n, pw1Term W n E r

/-- `∂ᵣ w(r) = r ∫₀¹ t⁴ (W(rt) - E) w(rt) dt`. -/
noncomputable def pw1ReducedDeriv (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) * ∫ t in (0 : ℝ)..1, ((t ^ 4 : ℝ) : ℂ) * ((W (r * t) - E) * pw1Reduced W E (r * t))

/-! ### Contract definitions for the regular, exterior and Jost functions -/

/-- The `ℓ = 1` regular solution `φ₁(k, r) = r² w(k², r)`. -/
noncomputable def regularSolution1 (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ 2 * pw1Reduced (clampedPotential R V) (k ^ 2) r

/-- Its radial derivative `∂ᵣ φ₁ = 2 r w + r² ∂ᵣ w`. -/
noncomputable def regularSolution1Deriv (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  2 * (r : ℂ) * pw1Reduced (clampedPotential R V) (k ^ 2) r +
    (r : ℂ) ^ 2 * pw1ReducedDeriv (clampedPotential R V) (k ^ 2) r

/-- The outgoing `ℓ = 1` exterior solution `e^{ikr} (k + i/r)`. -/
noncomputable def exteriorSolution1 (k : ℂ) (r : ℝ) : ℂ :=
  exp (I * k * r) * (k + I / r)

/-- Its radial derivative `e^{ikr} (i k² - k/r - i/r²)`. -/
noncomputable def exteriorSolution1Deriv (k : ℂ) (r : ℝ) : ℂ :=
  exp (I * k * r) * (I * k ^ 2 - k / r - I / r ^ 2)

/-- The `ℓ = 1` Jost function `F₁(k) = W(φ₁, f₁)(R) / (3i)`, normalised so that it is `-1` for
`V = 0`. -/
noncomputable def jostFunction1 (R : ℝ) (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  (regularSolution1 R V k R * exteriorSolution1Deriv k R -
    regularSolution1Deriv R V k R * exteriorSolution1 k R) / (3 * I)

/-! ### Generic estimates for the rescaled Volterra operator -/

private lemma pw1_op_continuous {κ : ℝ → ℂ} (hκ : Continuous κ) {W : ℝ → ℂ} (hW : Continuous W)
    {u : ℂ → ℝ → ℂ} (hu : Continuous fun p : ℂ × ℝ => u p.1 p.2) :
    Continuous fun p : ℂ × ℝ =>
      ∫ t in (0 : ℝ)..1, κ t * ((W (p.2 * t) - p.1) * u p.1 (p.2 * t)) := by
  have h1 : Continuous fun q : (ℂ × ℝ) × ℝ => q.1.2 * q.2 :=
    (continuous_snd.comp continuous_fst).mul continuous_snd
  have h2 : Continuous fun q : (ℂ × ℝ) × ℝ =>
      κ q.2 * ((W (q.1.2 * q.2) - q.1.1) * u q.1.1 (q.1.2 * q.2)) :=
    (hκ.comp continuous_snd).mul (((hW.comp h1).sub
      (continuous_fst.comp continuous_fst)).mul
      (hu.comp ((continuous_fst.comp continuous_fst).prodMk h1)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℂ × ℝ) (t : ℝ) => κ t * ((W (p.2 * t) - p.1) * u p.1 (p.2 * t))) h2 0 1

private lemma pw1_hasDerivAt_intervalIntegral {G G' : ℂ → ℝ → ℂ}
    (hG : Continuous fun p : ℂ × ℝ => G p.1 p.2) (hG' : Continuous fun p : ℂ × ℝ => G' p.1 p.2)
    (hD : ∀ E s, HasDerivAt (fun E => G E s) (G' E s) E) (a b : ℝ) (E₀ : ℂ) :
    HasDerivAt (fun E => ∫ s in a..b, G E s) (∫ s in a..b, G' E₀ s) E₀ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall E₀ 1 |>.prod (isCompact_uIcc (a := a) (b := b)))
    |>.exists_bound_of_continuousOn hG'.continuousOn
  have hGs : ∀ E, Continuous (G E) := fun E => hG.comp (continuous_const.prodMk continuous_id)
  have hG's : ∀ E, Continuous (G' E) := fun E => hG'.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (F' := G') (Metric.ball_mem_nhds E₀ one_pos)
    (Eventually.of_forall fun E => (hGs E).aestronglyMeasurable)
    ((hGs E₀).intervalIntegrable _ _) (hG's E₀).aestronglyMeasurable
    (Eventually.of_forall fun t ht E hE => hC (E, t)
      ⟨Metric.ball_subset_closedBall hE, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t _ E _ => hD E t)).2

private lemma pw1_op_hasDerivAt {κ : ℝ → ℂ} (hκ : Continuous κ) {W : ℝ → ℂ} (hW : Continuous W)
    {u D : ℂ → ℝ → ℂ} (hu : Continuous fun p : ℂ × ℝ => u p.1 p.2)
    (hDc : Continuous fun p : ℂ × ℝ => D p.1 p.2)
    (hD : ∀ E s, HasDerivAt (fun E => u E s) (D E s) E) (E : ℂ) (r : ℝ) :
    HasDerivAt (fun E => ∫ t in (0 : ℝ)..1, κ t * ((W (r * t) - E) * u E (r * t)))
      (∫ t in (0 : ℝ)..1, κ t * ((W (r * t) - E) * D E (r * t) - u E (r * t))) E := by
  have hrt : Continuous fun p : ℂ × ℝ => r * p.2 := continuous_const.mul continuous_snd
  refine pw1_hasDerivAt_intervalIntegral
    (G := fun E t => κ t * ((W (r * t) - E) * u E (r * t)))
    (G' := fun E t => κ t * ((W (r * t) - E) * D E (r * t) - u E (r * t))) ?_ ?_ ?_ 0 1 E
  · exact (hκ.comp continuous_snd).mul (((hW.comp hrt).sub continuous_fst).mul
      (hu.comp (continuous_fst.prodMk hrt)))
  · exact (hκ.comp continuous_snd).mul ((((hW.comp hrt).sub continuous_fst).mul
      (hDc.comp (continuous_fst.prodMk hrt))).sub (hu.comp (continuous_fst.prodMk hrt)))
  · intro E t
    have h1 := ((hasDerivAt_id E).const_sub (W (r * t))).mul (hD E (r * t))
    have h3 : HasDerivAt (fun E => κ t * ((W (r * t) - E) * u E (r * t)))
        (κ t * (-1 * u E (r * t) + (W (r * t) - id E) * D E (r * t))) E := h1.const_mul (κ t)
    convert h3 using 1
    simp only [id]
    ring

private lemma pw1_op_norm_le {κ : ℝ → ℂ} (hκ : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1) {W : ℝ → ℂ}
    {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (v : ℝ → ℂ) {c : ℝ} (n : ℕ) (r : ℝ)
    (hvb : ∀ t ∈ Icc (0 : ℝ) 1, ‖v (r * t)‖ ≤ c * ((r * t) ^ 2) ^ n) :
    ‖∫ t in (0 : ℝ)..1, κ t * ((W (r * t) - E) * v (r * t))‖ ≤
      (M + ‖E‖) * c * (r ^ 2) ^ n / (2 * n + 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  have hB : 0 ≤ M + ‖E‖ := by positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun t => (M + ‖E‖) * c * (r ^ 2) ^ n * t ^ (2 * n))
    (Eventually.of_forall fun t ht => by
      show ‖κ t * ((W (r * t) - E) * v (r * t))‖ ≤ (M + ‖E‖) * c * (r ^ 2) ^ n * t ^ (2 * n)
      have hk := hκ t (Ioc_subset_Icc_self ht)
      have hWE : ‖W (r * t) - E‖ ≤ M + ‖E‖ :=
        (norm_sub_le _ _).trans (by linarith [hWb (r * t)])
      rw [norm_mul, norm_mul]
      calc ‖κ t‖ * (‖W (r * t) - E‖ * ‖v (r * t)‖)
          ≤ 1 * ((M + ‖E‖) * (c * ((r * t) ^ 2) ^ n)) := by
            refine mul_le_mul hk (mul_le_mul hWE (hvb t (Ioc_subset_Icc_self ht))
              (norm_nonneg _) hB)
              (by positivity) zero_le_one
        _ = (M + ‖E‖) * c * (r ^ 2) ^ n * t ^ (2 * n) := by ring)
    ((continuous_const.mul (continuous_pow _)).intervalIntegrable (μ := volume) _ _)
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  simp
  ring

private lemma pw1Kernel_continuous : Continuous pw1Kernel := by
  unfold pw1Kernel
  fun_prop

private lemma pw1Kernel_norm_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖pw1Kernel t‖ ≤ 1 := by
  intro t ht
  rw [pw1Kernel, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h4 : t ^ 4 ≤ t := by
    calc t ^ 4 = t * t ^ 3 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1 ht.2) ht.1
      _ = t := mul_one t
  constructor <;> nlinarith [ht.1, ht.2, pow_nonneg ht.1 4]

private lemma pw1Pow4_continuous : Continuous fun t : ℝ => ((t ^ 4 : ℝ) : ℂ) := by fun_prop

private lemma pw1Pow4_norm_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖((t ^ 4 : ℝ) : ℂ)‖ ≤ 1 := by
  intro t ht
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 4)]
  exact pow_le_one₀ ht.1 ht.2

/-! ### The Picard terms -/

private lemma pw1Term_continuous {W : ℝ → ℂ} (hW : Continuous W) :
    ∀ n, Continuous fun p : ℂ × ℝ => pw1Term W n p.1 p.2
  | 0 => continuous_const
  | n + 1 => by
    have ih := pw1Term_continuous hW n
    change Continuous fun p : ℂ × ℝ => (p.2 : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (p.2 * t) - p.1) * pw1Term W n p.1 (p.2 * t))
    exact ((continuous_ofReal.comp continuous_snd).pow 2).mul
      (pw1_op_continuous pw1Kernel_continuous hW ih)

private lemma pw1Term_hasDerivAt {W : ℝ → ℂ} (hW : Continuous W) :
    ∀ n, ∃ D : ℂ → ℝ → ℂ, (Continuous fun p : ℂ × ℝ => D p.1 p.2) ∧
      ∀ E r, HasDerivAt (fun E => pw1Term W n E r) (D E r) E
  | 0 => ⟨fun _ _ => 0, continuous_const, fun _ _ => hasDerivAt_const _ _⟩
  | n + 1 => by
    obtain ⟨D, hDc, hD⟩ := pw1Term_hasDerivAt hW n
    have hZ := pw1Term_continuous hW n
    refine ⟨fun E r => (r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1,
      pw1Kernel t * ((W (r * t) - E) * D E (r * t) - pw1Term W n E (r * t)), ?_, fun E r => ?_⟩
    · have h1 : Continuous fun q : (ℂ × ℝ) × ℝ => q.1.2 * q.2 :=
        (continuous_snd.comp continuous_fst).mul continuous_snd
      have h2 : Continuous fun q : (ℂ × ℝ) × ℝ => pw1Kernel q.2 *
          ((W (q.1.2 * q.2) - q.1.1) * D q.1.1 (q.1.2 * q.2) - pw1Term W n q.1.1 (q.1.2 * q.2)) :=
        (pw1Kernel_continuous.comp continuous_snd).mul ((((hW.comp h1).sub
          (continuous_fst.comp continuous_fst)).mul
          (hDc.comp ((continuous_fst.comp continuous_fst).prodMk h1))).sub
          (hZ.comp ((continuous_fst.comp continuous_fst).prodMk h1)))
      exact ((continuous_ofReal.comp continuous_snd).pow 2).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℂ × ℝ) (t : ℝ) => pw1Kernel t *
            ((W (p.2 * t) - p.1) * D p.1 (p.2 * t) - pw1Term W n p.1 (p.2 * t))) h2 0 1)
    · exact (pw1_op_hasDerivAt pw1Kernel_continuous hW hZ hDc hD E r).const_mul _

private lemma pw1Term_norm_le {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) :
    ∀ n E r, ‖pw1Term W n E r‖ ≤ ((M + ‖E‖) * r ^ 2) ^ n / n.factorial
  | 0, E, r => by simp [pw1Term]
  | n + 1, E, r => by
    have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
    set B := M + ‖E‖ with hBdef
    have hB : 0 ≤ B := by positivity
    have h := pw1_op_norm_le pw1Kernel_norm_le hWb E (pw1Term W n E) n r (fun t _ => by
      have := pw1Term_norm_le hWb n E (r * t)
      rw [mul_pow] at this
      calc ‖pw1Term W n E (r * t)‖ ≤ B ^ n * ((r * t) ^ 2) ^ n / n.factorial := this
        _ = B ^ n / n.factorial * ((r * t) ^ 2) ^ n := by ring)
    change ‖(r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1,
      pw1Kernel t * ((W (r * t) - E) * pw1Term W n E (r * t))‖ ≤ _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    calc r ^ 2 * ‖∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (r * t) - E) * pw1Term W n E (r * t))‖
        ≤ r ^ 2 * (B * (B ^ n / n.factorial) * (r ^ 2) ^ n / (2 * n + 1)) :=
          mul_le_mul_of_nonneg_left h hr2
      _ = (B * r ^ 2) ^ (n + 1) / (n.factorial * (2 * n + 1)) := by
          field_simp
          ring
      _ ≤ (B * r ^ 2) ^ (n + 1) / (n + 1).factorial := by
          rw [Nat.factorial_succ]
          push_cast
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have : (0 : ℝ) ≤ n := n.cast_nonneg
          nlinarith [Nat.factorial_pos n, (Nat.cast_pos.mpr (Nat.factorial_pos n) : (0:ℝ) < n.factorial)]

private lemma pw1Term_norm_le_of_le {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) {K T : ℝ}
    (n : ℕ) {E : ℂ} {r : ℝ} (hE : ‖E‖ ≤ K) (hr : |r| ≤ T) :
    ‖pw1Term W n E r‖ ≤ ((M + K) * T ^ 2) ^ n / n.factorial := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  refine (pw1Term_norm_le hWb n E r).trans ?_
  have hr2 : r ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have h1 : 0 ≤ M + ‖E‖ := by positivity
  gcongr
  · linarith [norm_nonneg E]

private lemma pw1Term_summable {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) :
    Summable fun n => pw1Term W n E r :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial _)
    (fun n => pw1Term_norm_le hWb n E r)

/-! ### The reduced solution -/

private lemma pw1Reduced_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => pw1Reduced W p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  have hU : ContinuousOn (fun p : ℂ × ℝ => pw1Reduced W p.1 p.2)
      (Metric.ball 0 (‖p₀‖ + 1)) := by
    refine continuousOn_tsum (fun n => (pw1Term_continuous hW n).continuousOn)
      (Real.summable_pow_div_factorial ((M + (‖p₀‖ + 1)) * (‖p₀‖ + 1) ^ 2)) ?_
    intro n p hp
    have hp' : ‖p‖ ≤ ‖p₀‖ + 1 := (mem_ball_zero_iff.mp hp).le
    exact pw1Term_norm_le_of_le hWb n ((norm_fst_le p).trans hp')
      (by simpa [Real.norm_eq_abs] using (norm_snd_le p).trans hp')
  exact hU.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

private lemma pw1Reduced_differentiable {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (r : ℝ) : Differentiable ℂ fun E => pw1Reduced W E r := by
  intro E₀
  have hU : DifferentiableOn ℂ (fun E => pw1Reduced W E r) (Metric.ball 0 (‖E₀‖ + 1)) :=
    differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial _)
      (fun n => fun E _ => (by
        obtain ⟨D, -, hD⟩ := pw1Term_hasDerivAt hW n
        exact (hD E r).differentiableAt.differentiableWithinAt)) Metric.isOpen_ball
      (fun n E hE => pw1Term_norm_le_of_le hWb n
        (by simpa using (mem_ball_zero_iff.mp hE).le) le_rfl)
  exact hU.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- Interchange of the rescaled operator with a dominated series. -/
private lemma pw1_op_hasSum {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκb : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1) {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) (u : ℕ → ℝ → ℂ) (U : ℝ → ℂ)
    (hu : ∀ n, Continuous (u n)) (hU : ∀ s, HasSum (fun n => u n s) (U s))
    (b : ℕ → ℝ) (hb : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ‖u n (r * t)‖ ≤ b n) (hbs : Summable b) :
    HasSum (fun n => ∫ t in (0 : ℝ)..1, κ t * ((W (r * t) - E) * u n (r * t)))
      (∫ t in (0 : ℝ)..1, κ t * ((W (r * t) - E) * U (r * t))) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  have hB : 0 ≤ M + ‖E‖ := by positivity
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => (M + ‖E‖) * b n) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · exact (hκ.mul (((hW.comp (continuous_const.mul continuous_id)).sub continuous_const).mul
      ((hu n).comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
    rw [norm_mul, norm_mul]
    have hWE : ‖W (r * t) - E‖ ≤ M + ‖E‖ :=
      (norm_sub_le _ _).trans (by linarith [hWb (r * t)])
    calc ‖κ t‖ * (‖W (r * t) - E‖ * ‖u n (r * t)‖) ≤ 1 * ((M + ‖E‖) * b n) :=
          mul_le_mul (hκb t ht') (mul_le_mul hWE (hb n t ht') (norm_nonneg _) hB)
            (by positivity) zero_le_one
      _ = (M + ‖E‖) * b n := one_mul _
  · exact Eventually.of_forall fun t _ => hbs.mul_left _
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ => ?_
    exact ((hU (r * t)).mul_left (W (r * t) - E)).mul_left (κ t)

private lemma pw1Reduced_volterra {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) :
    pw1Reduced W E r = 1 + (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (r * t) - E) * pw1Reduced W E (r * t)) := by
  have hs := pw1_op_hasSum pw1Kernel_continuous pw1Kernel_norm_le hW hWb E r
    (fun n s => pw1Term W n E s) (fun s => pw1Reduced W E s)
    (fun n => (pw1Term_continuous hW n).comp (continuous_const.prodMk continuous_id))
    (fun s => (pw1Term_summable hWb E s).hasSum)
    (fun n => ((M + ‖E‖) * |r| ^ 2) ^ n / n.factorial)
    (fun n t ht => pw1Term_norm_le_of_le hWb (T := |r|) n le_rfl (by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg r) ht.2))
    (Real.summable_pow_div_factorial _)
  have hall := (hasSum_nat_add_iff (f := fun n => pw1Term W n E r) 1).mp
    (hs.mul_left ((r : ℂ) ^ 2))
  rw [pw1Reduced, hall.tsum_eq]
  simp [pw1Term, add_comm]

private lemma pw1Reduced_zero (W : ℝ → ℂ) (E : ℂ) : pw1Reduced W E 0 = 1 := by
  rw [pw1Reduced, tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pw1Term]

private lemma pw1Reduced_norm_le {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) :
    ‖pw1Reduced W E r‖ ≤ Real.exp ((M + ‖E‖) * r ^ 2) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tsum_of_norm_bounded (Real.summable_pow_div_factorial _).hasSum
    (fun n => pw1Term_norm_le hWb n E r)

/-! ### Reality, the derivative factor and uniqueness -/

private lemma pw1Term_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) :
    ∀ n E r, pw1Term W n (conj E) r = conj (pw1Term W n E r)
  | 0, E, r => by simp [pw1Term]
  | n + 1, E, r => by
    change (r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1,
        pw1Kernel t * ((W (r * t) - conj E) * pw1Term W n (conj E) (r * t)) =
      conj ((r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1,
        pw1Kernel t * ((W (r * t) - E) * pw1Term W n E (r * t)))
    rw [map_mul, ← intervalIntegral.intervalIntegral_conj]
    congr 1
    · simp
    · congr 1
      funext t
      simp only [pw1Term_conj hReal n E (r * t), map_mul, map_sub, hReal, pw1Kernel, conj_ofReal]

private lemma pw1Reduced_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) (E : ℂ) (r : ℝ) :
    pw1Reduced W (conj E) r = conj (pw1Reduced W E r) := by
  rw [pw1Reduced, pw1Reduced, Complex.conj_tsum]
  exact tsum_congr fun n => pw1Term_conj hReal n E r

private lemma pw1ReducedDeriv_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) (E : ℂ) (r : ℝ) :
    pw1ReducedDeriv W (conj E) r = conj (pw1ReducedDeriv W E r) := by
  unfold pw1ReducedDeriv
  rw [map_mul, conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  congr 1
  funext t
  simp [pw1Reduced_conj hReal E (r * t), hReal]

private lemma pw1ReducedDeriv_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => pw1ReducedDeriv W p.1 p.2 :=
  (continuous_ofReal.comp continuous_snd).mul
    (pw1_op_continuous pw1Pow4_continuous hW (pw1Reduced_continuous hW hWb))

private lemma pw1ReducedDeriv_differentiable {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (r : ℝ) : Differentiable ℂ fun E => pw1ReducedDeriv W E r := by
  intro E₀
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  set K := ‖E₀‖ + 1 with hK
  have hsum : ∀ E, HasSum (fun n => (r : ℂ) * ∫ t in (0 : ℝ)..1,
      ((t ^ 4 : ℝ) : ℂ) * ((W (r * t) - E) * pw1Term W n E (r * t))) (pw1ReducedDeriv W E r) := by
    intro E
    have hs := pw1_op_hasSum pw1Pow4_continuous pw1Pow4_norm_le hW hWb E r
      (fun n s => pw1Term W n E s) (fun s => pw1Reduced W E s)
      (fun n => (pw1Term_continuous hW n).comp (continuous_const.prodMk continuous_id))
      (fun s => (pw1Term_summable hWb E s).hasSum)
      (fun n => ((M + ‖E‖) * |r| ^ 2) ^ n / n.factorial)
      (fun n t ht => pw1Term_norm_le_of_le hWb (T := |r|) n le_rfl (by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_right (abs_nonneg r) ht.2))
      (Real.summable_pow_div_factorial _)
    exact hs.mul_left _
  have hU : DifferentiableOn ℂ (fun E => pw1ReducedDeriv W E r) (Metric.ball 0 K) := by
    have h := differentiableOn_tsum_of_summable_norm (U := Metric.ball (0 : ℂ) K)
      (F := fun n E => (r : ℂ) * ∫ t in (0 : ℝ)..1,
        ((t ^ 4 : ℝ) : ℂ) * ((W (r * t) - E) * pw1Term W n E (r * t)))
      (u := fun n => |r| * ((M + K) * (((M + K) * r ^ 2) ^ n / n.factorial)))
      (((Real.summable_pow_div_factorial _).mul_left _).mul_left _)
      (fun n E _ => by
        obtain ⟨D, hDc, hD⟩ := pw1Term_hasDerivAt hW n
        exact ((pw1_op_hasDerivAt pw1Pow4_continuous hW (pw1Term_continuous hW n) hDc hD E
          r).const_mul (r : ℂ)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun n E hE => by
        have hE' : ‖E‖ ≤ K := by simpa using (mem_ball_zero_iff.mp hE).le
        have hB : 0 ≤ M + ‖E‖ := by positivity
        have h := pw1_op_norm_le pw1Pow4_norm_le hWb E (pw1Term W n E)
          (c := (M + ‖E‖) ^ n / n.factorial) n r (fun t _ => by
            have := pw1Term_norm_le hWb n E (r * t)
            rw [mul_pow] at this
            exact this.trans (le_of_eq (by ring)))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg r)
        have h2n : (1 : ℝ) ≤ 2 * n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
        calc (M + ‖E‖) * ((M + ‖E‖) ^ n / n.factorial) * (r ^ 2) ^ n / (2 * n + 1)
            ≤ (M + ‖E‖) * ((M + ‖E‖) ^ n / n.factorial) * (r ^ 2) ^ n :=
              div_le_self (by positivity) h2n
          _ ≤ (M + K) * ((M + K) ^ n / n.factorial) * (r ^ 2) ^ n := by gcongr
          _ = (M + K) * (((M + K) * r ^ 2) ^ n / n.factorial) := by rw [mul_pow]; ring)
    exact h.congr fun E _ => (hsum E).tsum_eq.symm
  exact hU.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [hK]))

private lemma pw1_step_le {B c r2 : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hr2 : 0 ≤ r2) (n : ℕ) :
    r2 * (B * (c * B ^ n / n.factorial) * r2 ^ n / (2 * n + 1)) ≤
      c * (B * r2) ^ (n + 1) / (n + 1).factorial := by
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have e : r2 * (B * (c * B ^ n / n.factorial) * r2 ^ n / (2 * n + 1)) =
      c * (B * r2) ^ (n + 1) / (n.factorial * (2 * n + 1)) := by
    field_simp
    ring
  rw [e, Nat.factorial_succ]
  push_cast
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

private lemma pw1Reduced_unique {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) {R : ℝ} (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 R))
    (hvol : ∀ r ∈ Icc 0 R, u r = 1 + (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (r * t) - E) * u (r * t))) :
    ∀ r ∈ Icc 0 R, u r = pw1Reduced W E r := by
  intro r₀ hr₀
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  set B := M + ‖E‖ with hBdef
  have hB : 0 ≤ B := by positivity
  set d : ℝ → ℂ := fun r => u r - pw1Reduced W E r with hd
  have hwc : Continuous (pw1Reduced W E) :=
    (pw1Reduced_continuous hW hWb).comp (continuous_const.prodMk continuous_id)
  have hdc : ContinuousOn d (Icc 0 R) := hu.sub hwc.continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD r₀ hr₀)
  have hmem : ∀ r ∈ Icc 0 R, ∀ t ∈ Icc (0 : ℝ) 1, r * t ∈ Icc 0 R := fun r hr t ht =>
    ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_right hr.1 ht.2).trans hr.2⟩
  have hdvol : ∀ r ∈ Icc 0 R, d r = (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (r * t) - E) * d (r * t)) := by
    intro r hr
    have hrt : Continuous fun t : ℝ => r * t := continuous_const.mul continuous_id
    have hint1 : IntervalIntegrable
        (fun t => pw1Kernel t * ((W (r * t) - E) * u (r * t))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact pw1Kernel_continuous.continuousOn.mul
        (((hW.comp hrt).sub continuous_const).continuousOn.mul
          (hu.comp hrt.continuousOn (fun t ht => hmem r hr t ht)))
    have hint2 : IntervalIntegrable
        (fun t => pw1Kernel t * ((W (r * t) - E) * pw1Reduced W E (r * t))) volume 0 1 :=
      (pw1Kernel_continuous.mul (((hW.comp hrt).sub continuous_const).mul
        (hwc.comp hrt))).intervalIntegrable _ _
    have hsplit : (∫ t in (0 : ℝ)..1,
        pw1Kernel t * ((W (r * t) - E) * (u (r * t) - pw1Reduced W E (r * t)))) =
        (∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (r * t) - E) * u (r * t))) -
          ∫ t in (0 : ℝ)..1, pw1Kernel t * ((W (r * t) - E) * pw1Reduced W E (r * t)) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      congr 1
      funext t
      ring
    simp only [hd]
    rw [hsplit]
    conv_lhs => rw [hvol r hr, pw1Reduced_volterra hW hWb E r]
    ring
  have hbound : ∀ n : ℕ, ∀ r ∈ Icc 0 R, ‖d r‖ ≤ D * (B * r ^ 2) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro r hr; simpa using hD r hr
    | succ n ih =>
      intro r hr
      rw [hdvol r hr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h := pw1_op_norm_le pw1Kernel_norm_le hWb E d (c := D * B ^ n / n.factorial) n r
        (fun t ht => by
          have := ih (r * t) (hmem r hr t ht)
          rw [mul_pow] at this
          exact this.trans (le_of_eq (by ring)))
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans
        (pw1_step_le hB hD0 (sq_nonneg r) n)
  have hlim : Tendsto (fun n : ℕ => D * ((B * r₀ ^ 2) ^ n / n.factorial)) atTop (𝓝 (D * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (B * r₀ ^ 2)).const_mul D
  rw [mul_zero] at hlim
  have h0 : ‖d r₀‖ ≤ 0 := ge_of_tendsto' hlim fun n => by
    rw [← mul_div_assoc]; exact hbound n r₀ hr₀
  have : d r₀ = 0 := norm_le_zero_iff.mp h0
  simpa [hd, sub_eq_zero] using this

/-! ### The radial derivatives (away from `r = 0`) -/

private lemma pw1_int_pow (g : ℝ → ℂ) (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ∫ t in (0 : ℝ)..1, ((t ^ m : ℝ) : ℂ) * g (r * t) =
      (∫ s in (0 : ℝ)..r, ((s ^ m : ℝ) : ℂ) * g s) / (r : ℂ) ^ (m + 1) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have h1 := intervalIntegral.integral_comp_mul_left (fun s => ((s ^ m : ℝ) : ℂ) * g s) hr
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, Complex.real_smul, ofReal_inv] at h1
  have h2 : (∫ t in (0 : ℝ)..1, (((r * t) ^ m : ℝ) : ℂ) * g (r * t)) =
      (r : ℂ) ^ m * ∫ t in (0 : ℝ)..1, ((t ^ m : ℝ) : ℂ) * g (r * t) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    push_cast
    ring
  rw [eq_div_iff (pow_ne_zero _ hr')]
  calc (∫ t in (0 : ℝ)..1, ((t ^ m : ℝ) : ℂ) * g (r * t)) * (r : ℂ) ^ (m + 1)
      = (r : ℂ) * ((r : ℂ) ^ m * ∫ t in (0 : ℝ)..1, ((t ^ m : ℝ) : ℂ) * g (r * t)) := by ring
    _ = (r : ℂ) * ((r : ℂ)⁻¹ * ∫ s in (0 : ℝ)..r, ((s ^ m : ℝ) : ℂ) * g s) := by rw [← h2, h1]
    _ = ∫ s in (0 : ℝ)..r, ((s ^ m : ℝ) : ℂ) * g s := by field_simp

private lemma pw1Reduced_eq_of_ne {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) {r : ℝ} (hr : r ≠ 0) :
    pw1Reduced W E r = 1 +
        (∫ s in (0 : ℝ)..r, ((s ^ 1 : ℝ) : ℂ) * ((W s - E) * pw1Reduced W E s)) / 3 -
        (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * ((W s - E) * pw1Reduced W E s)) /
          (3 * (r : ℂ) ^ 3) ∧
      pw1ReducedDeriv W E r =
        (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * ((W s - E) * pw1Reduced W E s)) / (r : ℂ) ^ 4 := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  set g : ℝ → ℂ := fun s => (W s - E) * pw1Reduced W E s with hg
  have hwc : Continuous (pw1Reduced W E) :=
    (pw1Reduced_continuous hW hWb).comp (continuous_const.prodMk continuous_id)
  have hgc : Continuous g := (hW.sub continuous_const).mul hwc
  have hrt : Continuous fun t : ℝ => r * t := continuous_const.mul continuous_id
  have h1 := pw1_int_pow g 1 hr
  have h4 := pw1_int_pow g 4 hr
  have hint : ∀ m : ℕ, IntervalIntegrable (fun t : ℝ => ((t ^ m : ℝ) : ℂ) * g (r * t)) volume 0 1 :=
    fun m => ((continuous_ofReal.comp (continuous_pow m)).mul (hgc.comp hrt)).intervalIntegrable _ _
  show pw1Reduced W E r = 1 + (∫ s in (0 : ℝ)..r, ((s ^ 1 : ℝ) : ℂ) * g s) / 3 -
      (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * g s) / (3 * (r : ℂ) ^ 3) ∧
    pw1ReducedDeriv W E r = (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * g s) / (r : ℂ) ^ 4
  have hk : (∫ t in (0 : ℝ)..1, pw1Kernel t * g (r * t)) = (1 / 3 : ℂ) *
      ((∫ t in (0 : ℝ)..1, ((t ^ 1 : ℝ) : ℂ) * g (r * t)) -
        ∫ t in (0 : ℝ)..1, ((t ^ 4 : ℝ) : ℂ) * g (r * t)) := by
    rw [← intervalIntegral.integral_sub (hint 1) (hint 4), ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    simp only [pw1Kernel]
    push_cast
    ring
  constructor
  · conv_lhs => rw [pw1Reduced_volterra hW hWb E r]
    change 1 + (r : ℂ) ^ 2 * (∫ t in (0 : ℝ)..1, pw1Kernel t * g (r * t)) = _
    rw [hk, h1, h4]
    generalize (∫ s in (0 : ℝ)..r, ((s ^ 1 : ℝ) : ℂ) * g s) = A
    generalize (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * g s) = B
    field_simp
    ring
  · change (r : ℂ) * (∫ t in (0 : ℝ)..1, ((t ^ 4 : ℝ) : ℂ) * g (r * t)) = _
    rw [h4]
    generalize (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * g s) = B
    field_simp
    ring

private lemma pw1Reduced_hasDerivAt {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (pw1Reduced W E) (pw1ReducedDeriv W E r) r ∧
      HasDerivAt (pw1ReducedDeriv W E)
        ((W r - E) * pw1Reduced W E r - 4 * pw1ReducedDeriv W E r / r) r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  set g : ℝ → ℂ := fun s => (W s - E) * pw1Reduced W E s with hg
  have hwc : Continuous (pw1Reduced W E) :=
    (pw1Reduced_continuous hW hWb).comp (continuous_const.prodMk continuous_id)
  have hgc : Continuous g := (hW.sub continuous_const).mul hwc
  have hA : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, ((s ^ 1 : ℝ) : ℂ) * g s)
      (((r ^ 1 : ℝ) : ℂ) * g r) r :=
    ((((continuous_ofReal.comp (continuous_pow 1)).mul hgc)).integral_hasStrictDerivAt
      0 r).hasDerivAt
  have hB : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, ((s ^ 4 : ℝ) : ℂ) * g s)
      (((r ^ 4 : ℝ) : ℂ) * g r) r :=
    ((((continuous_ofReal.comp (continuous_pow 4)).mul hgc)).integral_hasStrictDerivAt
      0 r).hasDerivAt
  have hX3 : HasDerivAt (fun x : ℝ => 3 * (x : ℂ) ^ 3) (3 * (3 * (r : ℂ) ^ 2)) r := by
    have := ((hasDerivAt_pow 3 r).ofReal_comp).const_mul (3 : ℂ)
    simpa using this
  have hX4 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 4) (4 * (r : ℂ) ^ 3) r := by
    have := (hasDerivAt_pow 4 r).ofReal_comp
    simpa using this
  have hev : ∀ᶠ x in 𝓝 r, x ≠ 0 := isOpen_ne.mem_nhds hr
  have hp : pw1ReducedDeriv W E r = (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * g s) / (r : ℂ) ^ 4 :=
    (pw1Reduced_eq_of_ne hW hWb E hr).2
  constructor
  · have hF := ((hA.div_const 3).const_add 1).sub (hB.fun_div hX3 (by simp [hr']))
    refine (hF.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with x hx using (pw1Reduced_eq_of_ne hW hWb E hx).1
    · rw [hp]
      generalize (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * g s) = B
      push_cast
      field_simp
      ring
  · have hF := hB.fun_div hX4 (by simp [hr'])
    refine (hF.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with x hx using (pw1Reduced_eq_of_ne hW hWb E hx).2
    · rw [hp]
      generalize (∫ s in (0 : ℝ)..r, ((s ^ 4 : ℝ) : ℂ) * g s) = B
      push_cast
      field_simp
      ring

/-- The `ℓ = 1` radial equation for `φ = r² w` away from the origin. -/
private lemma pw1_phi_hasDerivAt {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 * pw1Reduced W E x)
        (2 * (r : ℂ) * pw1Reduced W E r + (r : ℂ) ^ 2 * pw1ReducedDeriv W E r) r ∧
      HasDerivAt (fun x : ℝ => 2 * (x : ℂ) * pw1Reduced W E x + (x : ℂ) ^ 2 * pw1ReducedDeriv W E x)
        ((2 / (r : ℂ) ^ 2 + W r - E) * ((r : ℂ) ^ 2 * pw1Reduced W E r)) r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  obtain ⟨hw, hp⟩ := pw1Reduced_hasDerivAt hW hWb E hr
  have hX : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have hX2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (r : ℂ)) r := by
    simpa using (hasDerivAt_pow 2 r).ofReal_comp
  constructor
  · exact (hX2.mul hw).congr_deriv (by ring)
  · refine (((hX.const_mul 2).mul hw).add (hX2.mul hp)).congr_deriv ?_
    field_simp
    ring

/-! ### Proof-only abbreviations and the energy Wronskian -/

private noncomputable def pw1Phi (W : ℝ → ℂ) (E : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ 2 * pw1Reduced W E x

private noncomputable def pw1PhiD (W : ℝ → ℂ) (E : ℂ) (x : ℝ) : ℂ :=
  2 * (x : ℂ) * pw1Reduced W E x + (x : ℂ) ^ 2 * pw1ReducedDeriv W E x

private lemma pw1Phi_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => pw1Phi W p.1 p.2 :=
  ((continuous_ofReal.comp continuous_snd).pow 2).mul (pw1Reduced_continuous hW hWb)

private lemma pw1PhiD_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => pw1PhiD W p.1 p.2 :=
  ((continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul
    (pw1Reduced_continuous hW hWb)).add
    (((continuous_ofReal.comp continuous_snd).pow 2).mul (pw1ReducedDeriv_continuous hW hWb))

private lemma pw1_wronskian {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E₁ E₂ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    pw1Phi W E₁ R * pw1PhiD W E₂ R - pw1PhiD W E₁ R * pw1Phi W E₂ R =
      (E₁ - E₂) * ∫ x in (0 : ℝ)..R, pw1Phi W E₁ x * pw1Phi W E₂ x := by
  have hφc : ∀ E, Continuous (pw1Phi W E) := fun E => by
    have := (pw1Phi_continuous hW hWb).comp₂ (continuous_const (y := E)) continuous_id
    simpa using this
  have hφDc : ∀ E, Continuous (pw1PhiD W E) := fun E => by
    have := (pw1PhiD_continuous hW hWb).comp₂ (continuous_const (y := E)) continuous_id
    simpa using this
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (f := fun x => pw1Phi W E₁ x * pw1PhiD W E₂ x - pw1PhiD W E₁ x * pw1Phi W E₂ x)
    (f' := fun x => (E₁ - E₂) * (pw1Phi W E₁ x * pw1Phi W E₂ x))
    (((hφc E₁).mul (hφDc E₂)).sub ((hφDc E₁).mul (hφc E₂))).continuousOn
    (fun x hx => by
      have hx0 : x ≠ 0 := hx.1.ne'
      obtain ⟨h1, h1'⟩ := pw1_phi_hasDerivAt hW hWb E₁ hx0
      obtain ⟨h2, h2'⟩ := pw1_phi_hasDerivAt hW hWb E₂ hx0
      have g1 : HasDerivAt (pw1Phi W E₁) (pw1PhiD W E₁ x) x := h1
      have g1' : HasDerivAt (pw1PhiD W E₁)
          ((2 / (x : ℂ) ^ 2 + W x - E₁) * pw1Phi W E₁ x) x := h1'
      have g2 : HasDerivAt (pw1Phi W E₂) (pw1PhiD W E₂ x) x := h2
      have g2' : HasDerivAt (pw1PhiD W E₂)
          ((2 / (x : ℂ) ^ 2 + W x - E₂) * pw1Phi W E₂ x) x := h2'
      refine ((g1.mul g2').sub (g1'.mul g2)).congr_deriv ?_
      ring)
    ((continuous_const.mul ((hφc E₁).mul (hφc E₂))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at key
  have h0 : pw1Phi W E₁ 0 * pw1PhiD W E₂ 0 - pw1PhiD W E₁ 0 * pw1Phi W E₂ 0 = 0 := by
    simp [pw1Phi, pw1PhiD]
  rw [h0, sub_zero] at key
  exact key.symm

private lemma pw1_phi_sq_pos {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (hReal : ∀ s, conj (W s) = W s) {E : ℂ} (hE : conj E = E)
    {R : ℝ} (hR : 0 < R) :
    ∃ j : ℝ, 0 < j ∧ ∫ x in (0 : ℝ)..R, pw1Phi W E x * pw1Phi W E x = (j : ℂ) := by
  set ρ : ℝ → ℝ := fun x => (pw1Reduced W E x).re with hρ
  have hwc : Continuous (pw1Reduced W E) :=
    (pw1Reduced_continuous hW hWb).comp (continuous_const.prodMk continuous_id)
  have hρc : Continuous ρ := continuous_re.comp hwc
  have hwr : ∀ x, pw1Reduced W E x = (ρ x : ℂ) := fun x => by
    have h := pw1Reduced_conj hReal E x
    rw [hE] at h
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  set g : ℝ → ℝ := fun x => (x ^ 2 * ρ x) ^ 2 with hg
  have hgc : Continuous g := ((continuous_pow 2).mul hρc).pow 2
  have hint : (∫ x in (0 : ℝ)..R, pw1Phi W E x * pw1Phi W E x) = ((∫ x in (0 : ℝ)..R, g x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    funext x
    simp only [pw1Phi, hwr, hg]
    push_cast
    ring
  refine ⟨∫ x in (0 : ℝ)..R, g x, ?_, hint⟩
  have hρ0 : ρ 0 = 1 := by simp [hρ, pw1Reduced_zero]
  obtain ⟨ε, hε, hερ⟩ := Metric.eventually_nhds_iff.mp
    ((hρc.continuousAt (x := 0)).eventually (lt_mem_nhds (show (0 : ℝ) < ρ 0 by rw [hρ0]; norm_num)))
  set δ := min ε R with hδ
  have hδ0 : 0 < δ := lt_min hε hR
  have hδR : δ ≤ R := min_le_right _ _
  have hpos : 0 < ∫ x in (0 : ℝ)..δ, g x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hgc.intervalIntegrable _ _)
      (fun x hx => ?_) hδ0
    have hxε : dist x 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_left _ _)
    have h1 := hερ hxε
    have h2 : 0 < x ^ 2 * ρ x := mul_pos (pow_pos hx.1 2) h1
    exact pow_pos h2 2
  have hnn : 0 ≤ ∫ x in δ..R, g x :=
    intervalIntegral.integral_nonneg hδR fun x _ => sq_nonneg _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 δ)
    (hgc.intervalIntegrable δ R)]
  linarith

private lemma pw1_edge_ne_zero {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (hReal : ∀ s, conj (W s) = W s) {E : ℂ} (hE : conj E = E)
    {R : ℝ} (hR : 0 < R) : ¬ (pw1Phi W E R = 0 ∧ pw1PhiD W E R = 0) := by
  rintro ⟨h0, h1⟩
  obtain ⟨j, hj, hJ⟩ := pw1_phi_sq_pos hW hWb hReal hE hR
  set J : ℂ → ℂ := fun E' => ∫ x in (0 : ℝ)..R, pw1Phi W E x * pw1Phi W E' x with hJdef
  have hφ := pw1Phi_continuous hW hWb
  have hJc : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (E' : ℂ) (x : ℝ) => pw1Phi W E x * pw1Phi W E' x)
      ((hφ.comp (continuous_const.prodMk continuous_snd)).mul hφ) 0 R
  have hJ0 : ∀ E', E' ≠ E → J E' = 0 := by
    intro E' hE'
    have hw := pw1_wronskian hW hWb E E' hR.le
    have hw' : (E - E') * J E' = 0 := by rw [hJdef]; rw [← hw, h0, h1]; ring
    rcases mul_eq_zero.mp hw' with h | h
    · exact absurd (sub_eq_zero.mp h).symm hE'
    · exact h
  have hlim : J E = 0 := tendsto_nhds_unique
    (hJc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := {E}ᶜ) fun E' hE' => (hJ0 E' hE').symm))
  have : (j : ℂ) = 0 := by rw [← hJ]; exact hlim
  exact hj.ne' (by exact_mod_cast this)

/-! ### The clamped potential -/

private lemma pw1_clamped_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : Continuous (clampedPotential R V) :=
  hV.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (clampedPotential_arg_mem hR)

private lemma pw1_clamped_bounded {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : ∃ M, ∀ s, ‖clampedPotential R V s‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  exact ⟨M, fun s => hM _ (clampedPotential_arg_mem hR s)⟩

private lemma pw1_clamped_eq {R : ℝ} {V : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc 0 R) :
    clampedPotential R V s = V s := by
  rw [clampedPotential, min_eq_right hs.2, max_eq_right hs.1]

private lemma pw1_clamped_conj {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (s : ℝ) :
    conj (clampedPotential R V s) = clampedPotential R V s :=
  Complex.conj_eq_iff_im.mpr (hReal _ (clampedPotential_arg_mem hR s))

private lemma pw1_mem {R r t : ℝ} (hr : r ∈ Icc 0 R) (ht : t ∈ uIcc (0 : ℝ) 1) :
    r * t ∈ Icc 0 R := by
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_right hr.1 ht.2).trans hr.2⟩

/-! ### The regular solution -/

/-- **Existence for the `ℓ = 1` Volterra equation.** For a potential continuous on
`[0, R]`, the reduced regular solution `w = φ₁ / r²` satisfies `w(0) = 1` and, on `[0, R]`,
`w(r) = 1 + r² ∫₀¹ (t - t⁴)/3 · (V(rt) - k²) w(rt) dt`. -/
theorem regularSolution1_reduced_volterra (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    pw1Reduced (clampedPotential R V) (k ^ 2) 0 = 1 ∧
      ∀ r ∈ Icc 0 R, pw1Reduced (clampedPotential R V) (k ^ 2) r = 1 + (r : ℂ) ^ 2 *
        ∫ t in (0 : ℝ)..1, pw1Kernel t * ((V (r * t) - k ^ 2) *
          pw1Reduced (clampedPotential R V) (k ^ 2) (r * t)) := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR hV
  have hW := pw1_clamped_continuous hR hV
  refine ⟨pw1Reduced_zero _ _, fun r hr => ?_⟩
  conv_lhs => rw [pw1Reduced_volterra hW hM (k ^ 2) r]
  congr 2
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [pw1_clamped_eq (pw1_mem hr ht)]

/-- **Uniqueness for the `ℓ = 1` Volterra equation.** Any function continuous on
`[0, R]` that satisfies the Volterra equation of `regularSolution1_reduced_volterra` there is the reduced regular solution. -/
theorem regularSolution1_reduced_unique (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 R))
    (hvol : ∀ r ∈ Icc 0 R, u r = 1 + (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pw1Kernel t * ((V (r * t) - k ^ 2) * u (r * t))) :
    ∀ r ∈ Icc 0 R, u r = pw1Reduced (clampedPotential R V) (k ^ 2) r := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR hV
  have hW := pw1_clamped_continuous hR hV
  refine pw1Reduced_unique hW hM (k ^ 2) u hu fun r hr => ?_
  rw [hvol r hr]
  congr 2
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [pw1_clamped_eq (pw1_mem hr ht)]

/-- **The `ℓ = 1` radial equation.** On `(0, R]` the regular solution solves
`φ₁'' = (2/r² + V - k²) φ₁`, with `regularSolution1Deriv` its derivative. -/
theorem regularSolution1_ode (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivAt (regularSolution1 R V k) (regularSolution1Deriv R V k r) r ∧
      HasDerivAt (regularSolution1Deriv R V k)
        ((2 / (r : ℂ) ^ 2 + V r - k ^ 2) * regularSolution1 R V k r) r := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR hV
  have hW := pw1_clamped_continuous hR hV
  obtain ⟨h1, h2⟩ := pw1_phi_hasDerivAt hW hM (k ^ 2) hr.1.ne'
  rw [pw1_clamped_eq ⟨hr.1.le, hr.2⟩] at h2
  exact ⟨h1, h2⟩

/-- **Behaviour at the origin.** `φ₁(0) = φ₁'(0) = 0`, `φ₁(r)/r² → 1` and
`φ₁'(r)/r → 2` as `r → 0`: the regular solution behaves like `r²`. -/
theorem regularSolution1_origin (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    regularSolution1 R V k 0 = 0 ∧ regularSolution1Deriv R V k 0 = 0 ∧
      Tendsto (fun r : ℝ => regularSolution1 R V k r / (r : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun r : ℝ => regularSolution1Deriv R V k r / (r : ℂ)) (𝓝[≠] 0) (𝓝 2) := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR hV
  have hW := pw1_clamped_continuous hR hV
  set W := clampedPotential R V with hWdef
  have hwc : Continuous (pw1Reduced W (k ^ 2)) := by
    have := (pw1Reduced_continuous hW hM).comp₂ (continuous_const (y := k ^ 2)) continuous_id
    simpa using this
  have hpc : Continuous (pw1ReducedDeriv W (k ^ 2)) := by
    have := (pw1ReducedDeriv_continuous hW hM).comp₂ (continuous_const (y := k ^ 2))
      continuous_id
    simpa using this
  refine ⟨by simp [regularSolution1], by simp [regularSolution1Deriv], ?_, ?_⟩
  · have h := (hwc.tendsto' 0 1 (pw1Reduced_zero W _)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h.congr' (eventually_nhdsWithin_of_forall (s := {0}ᶜ) fun r hr => ?_)
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    simp only [regularSolution1]
    field_simp
    try rfl
  · have hc : Continuous fun r : ℝ => 2 * pw1Reduced W (k ^ 2) r + (r : ℂ) * pw1ReducedDeriv W (k ^ 2) r :=
      (continuous_const.mul hwc).add (continuous_ofReal.mul hpc)
    have h := (hc.tendsto' 0 2 (by simp [pw1Reduced_zero])).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h.congr' (eventually_nhdsWithin_of_forall (s := {0}ᶜ) fun r hr => ?_)
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    simp only [regularSolution1Deriv]
    field_simp
    ring

/-- **Analyticity in `k`.** For each `r`, `φ₁(k, r)` and `∂ᵣ φ₁(k, r)` are entire in
`k`, and both are jointly continuous in `(k, r)`. -/
theorem regularSolution1_differentiable (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (r : ℝ) :
    Differentiable ℂ (fun k => regularSolution1 R V k r) ∧
      Differentiable ℂ (fun k => regularSolution1Deriv R V k r) ∧
      Continuous (fun p : ℂ × ℝ => regularSolution1 R V p.1 p.2) ∧
      Continuous (fun p : ℂ × ℝ => regularSolution1Deriv R V p.1 p.2) := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR hV
  have hW := pw1_clamped_continuous hR hV
  set W := clampedPotential R V with hWdef
  have hw : Differentiable ℂ fun k : ℂ => pw1Reduced W (k ^ 2) r :=
    (pw1Reduced_differentiable hW hM r).fun_comp (differentiable_pow 2)
  have hp : Differentiable ℂ fun k : ℂ => pw1ReducedDeriv W (k ^ 2) r :=
    (pw1ReducedDeriv_differentiable hW hM r).fun_comp (differentiable_pow 2)
  have hsq : Continuous fun p : ℂ × ℝ => (p.1 ^ 2, p.2) :=
    (continuous_fst.pow 2).prodMk continuous_snd
  have hwc : Continuous fun p : ℂ × ℝ => pw1Reduced W (p.1 ^ 2) p.2 :=
    (pw1Reduced_continuous hW hM).comp₂ (continuous_fst.pow 2) continuous_snd
  have hpc : Continuous fun p : ℂ × ℝ => pw1ReducedDeriv W (p.1 ^ 2) p.2 :=
    (pw1ReducedDeriv_continuous hW hM).comp₂ (continuous_fst.pow 2) continuous_snd
  refine ⟨(differentiable_const _).mul hw, ((differentiable_const _).mul hw).add
    ((differentiable_const _).mul hp), ((continuous_ofReal.comp continuous_snd).pow 2).mul hwc,
    ((continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul hwc).add
      (((continuous_ofReal.comp continuous_snd).pow 2).mul hpc)⟩

/-! ### The exterior solution and the Jost function -/

/-- **The `ℓ = 1` exterior solution.** For `r ≠ 0`, `f₁(k, r) = e^{ikr}(k + i/r)`
solves the free `ℓ = 1` equation `f₁'' = (2/r² - k²) f₁`. -/
theorem exteriorSolution1_ode (k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (exteriorSolution1 k) (exteriorSolution1Deriv k r) r ∧
      HasDerivAt (exteriorSolution1Deriv k) ((2 / (r : ℂ) ^ 2 - k ^ 2) * exteriorSolution1 k r) r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hX : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have hX2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (r : ℂ)) r := by
    simpa using (hasDerivAt_pow 2 r).ofReal_comp
  have hE : HasDerivAt (fun x : ℝ => exp (I * k * x)) (exp (I * k * r) * (I * k * 1)) r :=
    (hX.const_mul (I * k)).cexp
  have hc := ((hasDerivAt_const r I).fun_div hX hr').const_add k
  have hg := ((hasDerivAt_const r (I * k ^ 2)).sub ((hasDerivAt_const r k).fun_div hX hr')).sub
    ((hasDerivAt_const r I).fun_div hX2 (pow_ne_zero 2 hr'))
  constructor
  · refine (hE.mul hc).congr_deriv ?_
    simp only [exteriorSolution1Deriv]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  · refine (hE.mul hg).congr_deriv ?_
    simp only [exteriorSolution1, Pi.sub_apply]
    field_simp
    ring_nf
    simp only [I_sq]
    ring

private lemma exteriorSolution1_differentiable (R : ℝ) :
    Differentiable ℂ (fun k => exteriorSolution1 k R) ∧
      Differentiable ℂ (fun k => exteriorSolution1Deriv k R) := by
  unfold exteriorSolution1 exteriorSolution1Deriv
  constructor <;> fun_prop

/-- **The `ℓ = 1` Jost function is entire.** For `R > 0` and `V` continuous on
`[0, R]`, `F₁` is entire. -/
theorem jostFunction1_differentiable (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) : Differentiable ℂ (jostFunction1 R V) := by
  obtain ⟨hφ, hφ', -, -⟩ := regularSolution1_differentiable R V hR.le hV R
  obtain ⟨hf, hf'⟩ := exteriorSolution1_differentiable R
  unfold jostFunction1
  exact ((hφ.mul hf').sub (hφ'.mul hf)).div_const _

/-- **Reflection symmetry.** For `R > 0` and a real potential continuous on `[0, R]`,
`F₁(-k̄) = conj F₁(k)`; on the real axis `F₁(-k) = conj F₁(k)`. -/
theorem jostFunction1_conj (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ) :
    jostFunction1 R V (-conj k) = conj (jostFunction1 R V k) := by
  have hRW := pw1_clamped_conj hR.le hReal
  have hk2 : (-(conj k)) ^ 2 = conj (k ^ 2) := by rw [neg_sq, map_pow]
  have hφ : regularSolution1 R V (-conj k) R = conj (regularSolution1 R V k R) := by
    unfold regularSolution1
    rw [hk2, pw1Reduced_conj hRW]
    simp
  have hφ' : regularSolution1Deriv R V (-conj k) R = conj (regularSolution1Deriv R V k R) := by
    unfold regularSolution1Deriv
    rw [hk2, pw1Reduced_conj hRW, pw1ReducedDeriv_conj hRW]
    simp only [map_add, map_mul, map_ofNat, map_pow, conj_ofReal]
  have he : exp (I * -(conj k) * R) = conj (exp (I * k * R)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, conj_I, conj_ofReal]
    ring
  have hf : exteriorSolution1 (-conj k) R = -conj (exteriorSolution1 k R) := by
    simp only [exteriorSolution1, he, map_mul, map_add, map_div₀, conj_I, conj_ofReal]
    ring
  have hf' : exteriorSolution1Deriv (-conj k) R = -conj (exteriorSolution1Deriv k R) := by
    simp only [exteriorSolution1Deriv, he, map_mul, map_sub, map_div₀, map_pow, conj_I,
      conj_ofReal]
    ring
  unfold jostFunction1
  rw [hφ, hφ', hf, hf']
  simp only [map_div₀, map_sub, map_mul, conj_I, map_ofNat]
  field_simp
  ring

/-! ### Threshold behaviour, real zeros -/

private lemma pw1_threshold_algebra (a P P' J u k R : ℂ) (hk : k ≠ 0) (hR : R ≠ 0)
    (ha : a ≠ 0) (hWr : a * P' - (-a / R) * P = (0 - k ^ 2) * J) :
    (P * (u * (I * k ^ 2 - k / R - I / R ^ 2)) - P' * (u * (k + I / R))) / (3 * I) / k ^ 2 =
      J / (3 * R * a) + a / 3 * u +
        ((P - a) / k ^ 2 * (u * (I * k ^ 2 - k / R - I / R ^ 2) - -(I / R ^ 2)) -
          (P' - -a / R) / k ^ 2 * (u * (k + I / R) - I / R)) / (3 * I) := by
  have hI : I ≠ 0 := I_ne_zero
  have hJ : J = -(a * (P + R * P')) / (R * k ^ 2) := by
    field_simp
    field_simp at hWr
    linear_combination hWr
  subst hJ
  field_simp
  ring

private lemma pw1_jost_deriv_zero (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) : HasDerivAt (jostFunction1 R V) 0 0 := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR.le hV
  have hW := pw1_clamped_continuous hR.le hV
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hwd := pw1Reduced_differentiable hW hM R
  have hpd := pw1ReducedDeriv_differentiable hW hM R
  have hw0 : HasDerivAt (fun k : ℂ => pw1Reduced (clampedPotential R V) (k ^ 2) R) 0 0 := by
    have h := HasDerivAt.comp_of_eq (0 : ℂ) (hwd 0).hasDerivAt (hasDerivAt_pow 2 (0 : ℂ))
      (by simp)
    have h' : HasDerivAt (fun k : ℂ => pw1Reduced (clampedPotential R V) (k ^ 2) R)
        (deriv (fun E => pw1Reduced (clampedPotential R V) E R) 0 *
          (((2 : ℕ) : ℂ) * (0 : ℂ) ^ (2 - 1))) 0 := h
    exact h'.congr_deriv (by simp)
  have hp0 : HasDerivAt (fun k : ℂ => pw1ReducedDeriv (clampedPotential R V) (k ^ 2) R) 0 0 := by
    have h := HasDerivAt.comp_of_eq (0 : ℂ) (hpd 0).hasDerivAt (hasDerivAt_pow 2 (0 : ℂ))
      (by simp)
    have h' : HasDerivAt (fun k : ℂ => pw1ReducedDeriv (clampedPotential R V) (k ^ 2) R)
        (deriv (fun E => pw1ReducedDeriv (clampedPotential R V) E R) 0 *
          (((2 : ℕ) : ℂ) * (0 : ℂ) ^ (2 - 1))) 0 := h
    exact h'.congr_deriv (by simp)
  have hRR : (R : ℂ) / R = 1 := div_self hR'
  have hE : HasDerivAt (fun k : ℂ => exp (I * k * R)) (exp (I * 0 * R) * (I * 1 * R)) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).const_mul I).mul_const (R : ℂ)).cexp
  have hf0 : HasDerivAt (fun k : ℂ => exteriorSolution1 k R) 0 0 := by
    refine (hE.mul ((hasDerivAt_id' (0 : ℂ)).add_const (I / R))).congr_deriv ?_
    rw [show I * (0 : ℂ) * R = 0 by ring, Complex.exp_zero]
    linear_combination (I * I) * hRR + I_mul_I
  have hf'0 : HasDerivAt (fun k : ℂ => exteriorSolution1Deriv k R) 0 0 := by
    have hg := (((hasDerivAt_pow 2 (0 : ℂ)).const_mul I).sub
      ((hasDerivAt_id' (0 : ℂ)).div_const (R : ℂ))).sub_const (I / (R : ℂ) ^ 2)
    refine (hE.mul hg).congr_deriv ?_
    rw [show I * (0 : ℂ) * R = 0 by ring, Complex.exp_zero]
    norm_num
    linear_combination (-(I * I) / R) * hRR + (-1 / R) * I_mul_I
  have hP : HasDerivAt (fun k : ℂ => regularSolution1 R V k R) 0 0 :=
    (hw0.const_mul ((R : ℂ) ^ 2)).congr_deriv (by ring)
  have hP' : HasDerivAt (fun k : ℂ => regularSolution1Deriv R V k R) 0 0 :=
    ((hw0.const_mul (2 * (R : ℂ))).add (hp0.const_mul ((R : ℂ) ^ 2))).congr_deriv (by ring)
  exact (((hP.mul hf'0).sub (hP'.mul hf0)).div_const (3 * I)).congr_deriv (by ring)

private lemma pw1_jost_at_zero (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R) :
    jostFunction1 R V 0 =
      -(regularSolution1 R V 0 R + R * regularSolution1Deriv R V 0 R) / (3 * (R : ℂ) ^ 2) := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hI : I ≠ 0 := I_ne_zero
  simp only [jostFunction1, exteriorSolution1, exteriorSolution1Deriv]
  rw [show I * (0 : ℂ) * R = 0 by ring, Complex.exp_zero]
  field_simp
  ring

/-- For `k ≠ 0`, the exact decomposition of `F₁(k)/k²` used at threshold. -/
private lemma pw1_jost_quotient_eq (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R))
    (hrel : regularSolution1 R V 0 R + R * regularSolution1Deriv R V 0 R = 0)
    (ha : regularSolution1 R V 0 R ≠ 0) {k : ℂ} (hk : k ≠ 0) :
    jostFunction1 R V k / k ^ 2 =
      (∫ x in (0 : ℝ)..R, pw1Phi (clampedPotential R V) ((0 : ℂ) ^ 2) x *
          pw1Phi (clampedPotential R V) (k ^ 2) x) / (3 * R * regularSolution1 R V 0 R) +
        regularSolution1 R V 0 R / 3 * exp (I * k * R) +
      ((regularSolution1 R V k R - regularSolution1 R V 0 R) / k ^ 2 *
          (exp (I * k * R) * (I * k ^ 2 - k / R - I / R ^ 2) - -(I / R ^ 2)) -
        (regularSolution1Deriv R V k R - regularSolution1Deriv R V 0 R) / k ^ 2 *
          (exp (I * k * R) * (k + I / R) - I / R)) / (3 * I) := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR.le hV
  have hW := pw1_clamped_continuous hR.le hV
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have ha' : regularSolution1Deriv R V 0 R = -regularSolution1 R V 0 R / R := by
    field_simp
    linear_combination hrel
  have hw : regularSolution1 R V 0 R * regularSolution1Deriv R V k R -
      regularSolution1Deriv R V 0 R * regularSolution1 R V k R =
      ((0 : ℂ) ^ 2 - k ^ 2) * ∫ x in (0 : ℝ)..R, pw1Phi (clampedPotential R V) ((0 : ℂ) ^ 2) x *
          pw1Phi (clampedPotential R V) (k ^ 2) x :=
    pw1_wronskian hW hM ((0 : ℂ) ^ 2) (k ^ 2) hR.le
  rw [ha', show (0 : ℂ) ^ 2 - k ^ 2 = 0 - k ^ 2 by ring] at hw
  rw [ha']
  exact pw1_threshold_algebra _ _ _ _ _ k R hk hR' ha hw

private lemma pw1_J_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E₀ : ℂ) (R : ℝ) :
    Continuous fun E : ℂ => ∫ x in (0 : ℝ)..R, pw1Phi W E₀ x * pw1Phi W E x := by
  have hφ := pw1Phi_continuous hW hWb
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (E : ℂ) (x : ℝ) => pw1Phi W E₀ x * pw1Phi W E x)
    ((hφ.comp (continuous_const.prodMk continuous_snd)).mul hφ) 0 R

private lemma pw1_sq_tendsto :
    Tendsto (fun k : ℂ => k ^ 2) (𝓝[≠] 0) (𝓝[≠] ((0 : ℂ) ^ 2)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun k hk => ?_⟩
  · exact ((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds
  · have hk' : k ≠ 0 := hk
    show k ^ 2 ≠ (0 : ℂ) ^ 2
    rw [zero_pow two_ne_zero]
    exact pow_ne_zero 2 hk'

private lemma pw1_exp_tendsto (R : ℝ) :
    Tendsto (fun k : ℂ => exp (I * k * R)) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous fun k : ℂ => exp (I * k * R) := by fun_prop
  have h := hc.tendsto 0
  rw [show I * (0 : ℂ) * R = 0 by ring, Complex.exp_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma pw1_ext_tendsto (R : ℝ) :
    Tendsto (fun k : ℂ => exp (I * k * R) * (I * k ^ 2 - k / R - I / R ^ 2) - -(I / R ^ 2))
        (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun k : ℂ => exp (I * k * R) * (k + I / R) - I / R) (𝓝[≠] 0) (𝓝 0) := by
  have hc1 : Continuous fun k : ℂ =>
      exp (I * k * R) * (I * k ^ 2 - k / R - I / R ^ 2) - -(I / R ^ 2) := by fun_prop
  have hc2 : Continuous fun k : ℂ => exp (I * k * R) * (k + I / R) - I / R := by fun_prop
  have h1 := hc1.tendsto 0
  have h2 := hc2.tendsto 0
  have e1 : exp (I * 0 * R) * (I * 0 ^ 2 - 0 / R - I / R ^ 2) - -(I / (R : ℂ) ^ 2) = 0 := by
    rw [show I * (0 : ℂ) * R = 0 by ring, Complex.exp_zero]
    ring
  have e2 : exp (I * 0 * R) * (0 + I / R) - I / (R : ℂ) = 0 := by
    rw [show I * (0 : ℂ) * R = 0 by ring, Complex.exp_zero]
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1.mono_left nhdsWithin_le_nhds, h2.mono_left nhdsWithin_le_nhds⟩

private lemma pw1_jost_quotient_tendsto (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R))
    (hrel : regularSolution1 R V 0 R + R * regularSolution1Deriv R V 0 R = 0)
    (ha : regularSolution1 R V 0 R ≠ 0) :
    Tendsto (fun k => jostFunction1 R V k / k ^ 2) (𝓝[≠] 0)
      (𝓝 ((∫ x in (0 : ℝ)..R, pw1Phi (clampedPotential R V) ((0 : ℂ) ^ 2) x *
          pw1Phi (clampedPotential R V) ((0 : ℂ) ^ 2) x) / (3 * R * regularSolution1 R V 0 R) +
        regularSolution1 R V 0 R / 3 * 1 +
        (deriv (fun E : ℂ => (R : ℂ) ^ 2 * pw1Reduced (clampedPotential R V) E R) ((0 : ℂ) ^ 2) *
            0 -
          deriv (fun E : ℂ => 2 * (R : ℂ) * pw1Reduced (clampedPotential R V) E R +
            (R : ℂ) ^ 2 * pw1ReducedDeriv (clampedPotential R V) E R) ((0 : ℂ) ^ 2) * 0) /
          (3 * I))) := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR.le hV
  have hW := pw1_clamped_continuous hR.le hV
  have hJc := pw1_J_continuous hW hM ((0 : ℂ) ^ 2) R
  have t1 : Tendsto (fun k : ℂ => ∫ x in (0 : ℝ)..R,
      pw1Phi (clampedPotential R V) ((0 : ℂ) ^ 2) x * pw1Phi (clampedPotential R V) (k ^ 2) x)
      (𝓝[≠] 0) (𝓝 (∫ x in (0 : ℝ)..R,
      pw1Phi (clampedPotential R V) ((0 : ℂ) ^ 2) x * pw1Phi (clampedPotential R V) ((0 : ℂ) ^ 2) x)) :=
    ((hJc.comp (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 := pw1_exp_tendsto R
  have hwd := pw1Reduced_differentiable hW hM R
  have hpd := pw1ReducedDeriv_differentiable hW hM R
  have hPd : Differentiable ℂ fun E : ℂ => (R : ℂ) ^ 2 * pw1Reduced (clampedPotential R V) E R :=
    (differentiable_const _).mul hwd
  have hP'd : Differentiable ℂ fun E : ℂ => 2 * (R : ℂ) * pw1Reduced (clampedPotential R V) E R +
      (R : ℂ) ^ 2 * pw1ReducedDeriv (clampedPotential R V) E R :=
    ((differentiable_const _).mul hwd).add ((differentiable_const _).mul hpd)
  have t3 := (hPd ((0 : ℂ) ^ 2)).hasDerivAt.tendsto_slope.comp pw1_sq_tendsto
  have t4 := (hP'd ((0 : ℂ) ^ 2)).hasDerivAt.tendsto_slope.comp pw1_sq_tendsto
  obtain ⟨t5, t6⟩ := pw1_ext_tendsto R
  have htot := ((t1.div_const (3 * R * regularSolution1 R V 0 R)).add
    (t2.const_mul (regularSolution1 R V 0 R / 3))).add
    (((t3.mul t5).sub (t4.mul t6)).div_const (3 * I))
  refine htot.congr' (eventually_nhdsWithin_of_forall fun k hk => ?_)
  have hk' : k ≠ 0 := hk
  show _ = jostFunction1 R V k / k ^ 2
  rw [pw1_jost_quotient_eq R V hR hV hrel ha hk']
  simp only [Function.comp_apply, slope_def_field, show k ^ 2 - (0 : ℂ) ^ 2 = k ^ 2 by ring,
    regularSolution1, regularSolution1Deriv, smul_eq_mul]

private lemma pw1_jost_quotient_limit (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hrel : regularSolution1 R V 0 R + R * regularSolution1Deriv R V 0 R = 0) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun k => jostFunction1 R V k / k ^ 2) (𝓝[≠] 0) (𝓝 L) := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR.le hV
  have hW := pw1_clamped_continuous hR.le hV
  have hRW := pw1_clamped_conj hR.le hReal
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hE0 : conj ((0 : ℂ) ^ 2) = (0 : ℂ) ^ 2 := by simp
  have ha : regularSolution1 R V 0 R ≠ 0 := by
    intro ha0
    have ha'0 : regularSolution1Deriv R V 0 R = 0 := by
      rw [ha0, zero_add] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left hR'
    exact pw1_edge_ne_zero hW hM hRW hE0 hR ⟨ha0, ha'0⟩
  refine ⟨_, ?_, pw1_jost_quotient_tendsto R V hR hV hrel ha⟩
  obtain ⟨j, hj, hJ0⟩ := pw1_phi_sq_pos hW hM hRW hE0 hR
  have hac : conj (regularSolution1 R V 0 R) = regularSolution1 R V 0 R := by
    show conj ((R : ℂ) ^ 2 * pw1Reduced (clampedPotential R V) ((0 : ℂ) ^ 2) R) =
      (R : ℂ) ^ 2 * pw1Reduced (clampedPotential R V) ((0 : ℂ) ^ 2) R
    rw [map_mul, ← pw1Reduced_conj hRW, hE0]
    simp
  have ha_re := (Complex.conj_eq_iff_re.mp hac).symm
  rw [hJ0, mul_zero, mul_zero, sub_zero, zero_div, add_zero, mul_one]
  intro hL
  have hkey : (j : ℂ) + R * regularSolution1 R V 0 R ^ 2 = 0 := by
    have h3 : (3 * (R : ℂ) * regularSolution1 R V 0 R) ≠ 0 :=
      mul_ne_zero (mul_ne_zero three_ne_zero hR') ha
    have := congrArg (fun z => z * (3 * (R : ℂ) * regularSolution1 R V 0 R)) hL
    simp only [zero_mul, add_mul, div_mul_cancel₀ _ h3] at this
    linear_combination this
  rw [ha_re] at hkey
  have hpos : (0 : ℝ) < j + R * (regularSolution1 R V 0 R).re ^ 2 := by positivity
  have h0 : ((j + R * (regularSolution1 R V 0 R).re ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast; exact hkey
  exact hpos.ne' (by exact_mod_cast h0)

/-- **Threshold behaviour of the `ℓ = 1` Jost function.** For `R > 0` and a real
potential continuous on `[0, R]`: `F₁'(0) = 0`; `F₁(0) = 0` exactly when the zero-energy regular
solution matches the decaying exterior solution `c/r` at `R`; and then `F₁` has a zero of order
exactly two at `k = 0`: `F₁ = k² G` with `G` entire and `G(0) ≠ 0`. -/
theorem jostFunction1_threshold (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    HasDerivAt (jostFunction1 R V) 0 0 ∧
      (jostFunction1 R V 0 = 0 ↔
        regularSolution1 R V 0 R + R * regularSolution1Deriv R V 0 R = 0) ∧
      (jostFunction1 R V 0 = 0 → ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        (∀ k, jostFunction1 R V k = k ^ 2 * G k) ∧ G 0 ≠ 0) := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hF' := pw1_jost_deriv_zero R V hR hV
  have hden : (3 * (R : ℂ) ^ 2) ≠ 0 := mul_ne_zero three_ne_zero (pow_ne_zero 2 hR')
  have hiff : jostFunction1 R V 0 = 0 ↔
      regularSolution1 R V 0 R + R * regularSolution1Deriv R V 0 R = 0 := by
    rw [pw1_jost_at_zero R V hR, div_eq_zero_iff, neg_eq_zero, or_iff_left hden]
  refine ⟨hF', hiff, fun hF0 => ?_⟩
  have hrel := hiff.mp hF0
  obtain ⟨G, hG, hGk, hFG⟩ : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ k, k ≠ 0 → G k = jostFunction1 R V k / k ^ 2) ∧ ∀ k, jostFunction1 R V k = k ^ 2 * G k := by
    have hFd : Differentiable ℂ (jostFunction1 R V) := jostFunction1_differentiable R V hR hV
    have hd1 : Differentiable ℂ (dslope (jostFunction1 R V) 0) :=
      differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hFd.differentiableOn)
    have hds0 : dslope (jostFunction1 R V) 0 0 = 0 := by rw [dslope_same, hF'.deriv]
    have hGk : ∀ k, k ≠ 0 →
        dslope (dslope (jostFunction1 R V) 0) 0 k = jostFunction1 R V k / k ^ 2 := by
      intro k hk
      rw [dslope_of_ne _ hk, slope_def_field, hds0, dslope_of_ne _ hk, slope_def_field, hF0]
      field_simp
      ring
    refine ⟨dslope (dslope (jostFunction1 R V) 0) 0,
      differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hd1.differentiableOn),
      hGk, fun k => ?_⟩
    by_cases hk : k = 0
    · subst hk; simp [hF0]
    · rw [hGk k hk]; field_simp
  refine ⟨G, hG, hFG, ?_⟩
  obtain ⟨L, hL, hlim⟩ := pw1_jost_quotient_limit R V hR hV hReal hrel
  have hGt : Tendsto (fun k => jostFunction1 R V k / k ^ 2) (𝓝[≠] 0) (𝓝 (G 0)) :=
    (hG.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun k hk => hGk k hk)
  rw [tendsto_nhds_unique hGt hlim]
  exact hL

/-- **No zeros on the positive real axis.** For `R > 0`, a real potential continuous
on `[0, R]` and real `k > 0`, `F₁(k) ≠ 0`. -/
theorem jostFunction1_ne_zero_of_pos (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) {k : ℝ}
    (hk : 0 < k) : jostFunction1 R V k ≠ 0 := by
  obtain ⟨M, hM⟩ := pw1_clamped_bounded hR.le hV
  have hW := pw1_clamped_continuous hR.le hV
  have hRW := pw1_clamped_conj hR.le hReal
  set W := clampedPotential R V with hWdef
  have hI : I ≠ 0 := I_ne_zero
  have hE : conj ((k : ℂ) ^ 2) = (k : ℂ) ^ 2 := by simp
  have hφr : conj (regularSolution1 R V k R) = regularSolution1 R V k R := by
    show conj ((R : ℂ) ^ 2 * pw1Reduced W ((k : ℂ) ^ 2) R) = (R : ℂ) ^ 2 * pw1Reduced W ((k : ℂ) ^ 2) R
    rw [map_mul, ← pw1Reduced_conj hRW, hE]
    simp
  have hφ'r : conj (regularSolution1Deriv R V k R) = regularSolution1Deriv R V k R := by
    show conj (2 * (R : ℂ) * pw1Reduced W ((k : ℂ) ^ 2) R +
        (R : ℂ) ^ 2 * pw1ReducedDeriv W ((k : ℂ) ^ 2) R) =
      2 * (R : ℂ) * pw1Reduced W ((k : ℂ) ^ 2) R + (R : ℂ) ^ 2 * pw1ReducedDeriv W ((k : ℂ) ^ 2) R
    simp only [map_add, map_mul]
    rw [← pw1Reduced_conj hRW, ← pw1ReducedDeriv_conj hRW, hE]
    simp only [map_ofNat, conj_ofReal, map_pow]
  intro hF
  have hu : exp (I * k * R) * conj (exp (I * k * R)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, conj_I, conj_ofReal]
    rw [show I * (k : ℂ) * R + -I * k * R = 0 by ring, Complex.exp_zero]
  have hW0 : regularSolution1 R V k R * exteriorSolution1Deriv k R -
      regularSolution1Deriv R V k R * exteriorSolution1 k R = 0 := by
    unfold jostFunction1 at hF
    rcases div_eq_zero_iff.mp hF with h | h
    · exact h
    · exact absurd h (mul_ne_zero three_ne_zero hI)
  have hW1 : regularSolution1 R V k R * conj (exteriorSolution1Deriv k R) -
      regularSolution1Deriv R V k R * conj (exteriorSolution1 k R) = 0 := by
    have h := congrArg conj hW0
    rw [map_sub, map_mul, map_mul, hφr, hφ'r, map_zero] at h
    exact h
  have hwr : exteriorSolution1 k R * conj (exteriorSolution1Deriv k R) -
      exteriorSolution1Deriv k R * conj (exteriorSolution1 k R) = -2 * I * (k : ℂ) ^ 3 := by
    simp only [exteriorSolution1, exteriorSolution1Deriv, map_mul, map_add, map_sub, map_div₀,
      map_pow, conj_I, conj_ofReal]
    linear_combination (-2 * I * (k : ℂ) ^ 3) * hu
  have hne : (-2 * I * (k : ℂ) ^ 3) ≠ 0 := by
    have : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hI) (pow_ne_zero 3 this)
  have h1 : regularSolution1 R V k R * (-2 * I * (k : ℂ) ^ 3) = 0 := by
    rw [← hwr]
    linear_combination exteriorSolution1 k R * hW1 - conj (exteriorSolution1 k R) * hW0
  have h2 : regularSolution1Deriv R V k R * (-2 * I * (k : ℂ) ^ 3) = 0 := by
    rw [← hwr]
    linear_combination exteriorSolution1Deriv k R * hW1 -
      conj (exteriorSolution1Deriv k R) * hW0
  exact pw1_edge_ne_zero hW hM hRW hE hR
    ⟨(mul_eq_zero.mp h1).resolve_right hne, (mul_eq_zero.mp h2).resolve_right hne⟩


/-- **Levinson's theorem for `ℓ = 1`, compact support, conditional form.** For
`R > 0` and a real potential continuous on `[0, R]`, assume the remaining Jost-function
properties: `F₁ → -1` at infinity in the closed upper half-plane, finitely many zeros in the open
upper half-plane, all simple. Then any continuous argument `θ` of `F₁` on `(0, ∞)` satisfies
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F₁(k) = 0}`; a zero-energy state counts as a bound state.
Entireness, reflection symmetry, absence of positive real zeros and the threshold order (0 or 2)
are proved here (`jostFunction1_threshold`) and are not hypotheses. -/
theorem jostFunction1_levinson (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hlim : Tendsto (jostFunction1 R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 < k.im ∧ jostFunction1 R V k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → jostFunction1 R V k = 0 → deriv (jostFunction1 R V) k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunction1 R V k = ‖jostFunction1 R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunction1 R V k = 0} : ℝ) := by
  have hsym : ∀ k : ℝ, jostFunction1 R V (-(k : ℂ)) = conj (jostFunction1 R V k) := fun k => by
    have h := jostFunction1_conj R V hR hReal k
    rwa [conj_ofReal] at h
  have hreal : ∀ k : ℝ, 0 < k → jostFunction1 R V k ≠ 0 := fun k hk =>
    jostFunction1_ne_zero_of_pos R V hR hV hReal hk
  have hFd := jostFunction1_differentiable R V hR hV
  by_cases h0 : jostFunction1 R V 0 = 0
  · obtain ⟨G, hG, hFG, hG0⟩ := (jostFunction1_threshold R V hR hV hReal).2.2 h0
    exact levinson_count_even_threshold _ G 2 (Or.inr rfl) hG hFG hG0 hsym hlim hfin hsimple
      hreal θ hθc hθ
  · exact levinson_count_even_threshold _ (jostFunction1 R V) 0 (Or.inl rfl) hFd
      (fun k => by simp) h0 hsym hlim hfin hsimple hreal θ hθc hθ

end Coelestis.AdvancedQuantum
