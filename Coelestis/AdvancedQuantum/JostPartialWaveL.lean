import Coelestis.AdvancedQuantum.CompactSupportRegularSolution
import Coelestis.AdvancedQuantum.LevinsonThresholdOrder

/-!
# QA-07 · Levinson's theorem for every partial wave `ℓ ≥ 1` (compactly supported potential)

**Theory.** For the `ℓ`-th partial wave of the radial Schrödinger equation
`-φ'' + (ℓ(ℓ+1)/r² + V) φ = k² φ` with a real potential supported in `[0, R]`, the regular
solution `φ_ℓ ~ r^{ℓ+1}`, the outgoing Riccati–Hankel solution `f_ℓ` and the Jost function
`F_ℓ(k) = W(φ_ℓ, f_ℓ)(R) / ((2ℓ+1) a_ℓ i^ℓ)` (normalised to `-1` for `V = 0`) satisfy every
hypothesis of the counting step `levinson_count_even_threshold` (QA-07.7). Hence, for `ℓ ≥ 1`,
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F_ℓ(k) = 0}` for every continuous argument `θ` of `F_ℓ` on
`(0, ∞)`: the number of bound states, a zero-energy state counting as one (QA-07.20). This extends
the `ℓ = 1` chain `jostFunction1_threshold`, `jostFunction1_levinson_unconditional` to every `ℓ ≥ 1`; it does not depend on those modules.

**Exterior solution.** `f_ℓ(k, r) = e^{ikr} ∑_{j=0}^{ℓ} i^j a_j(ℓ+½) k^{ℓ-j} r^{-j}` with
`a_j(ℓ+½) = (ℓ+j)!/(2^j j! (ℓ-j)!)`. By DLMF 10.49.1 and 10.49.6,
`h_ℓ^{(1)}(z) = e^{iz} ∑_{j=0}^{ℓ} i^{j-ℓ-1} a_j(ℓ+½) z^{-j-1}`, so
`f_ℓ(k, r) = i^{ℓ+1} k^ℓ · (kr) h_ℓ^{(1)}(kr)`; the factor `k^ℓ` makes `f_ℓ` entire in `k`.
For `ℓ = 1` it is the round-5 exterior solution `e^{ikr}(k + i/r)` (checked in the test file).

**Setting and assumptions.** `ℓ : ℕ`; `R > 0`; `V : ℝ → ℂ` continuous on `[0, R]`, and real
there where stated. Values of `V` outside `[0, R]` are not used (`clampedPotential R V`).
`ℓ ≥ 1` is assumed from the threshold analysis on (`jostFunctionL_threshold` onwards, except QA-07.12 and
QA-07.16–QA-07.17, which hold for all `ℓ`).

**Proof sketch.**
* *Regular solution.* `φ_ℓ = r^{ℓ+1} w` turns the singular equation into the bounded Volterra
  equation `w(r) = 1 + r² ∫₀¹ t(1 - t^{2ℓ+1})/(2ℓ+1) · (V(rt) - k²) w(rt) dt`, solved by a Picard
  series with terms bounded by `((M + |k|²) r²)ⁿ/n!` (QA-07.8).
* *Exterior solution.* The recursion `2j a_j = (ℓ-j+1)(ℓ+j) a_{j-1}` of DLMF 10.49.1 gives the
  free `ℓ`-wave equation (QA-07.9); the Wronskian `W(f_ℓ(-k), f_ℓ(k)) = 2i(-1)^ℓ k^{2ℓ+1}`
  follows from constancy and the limit `r → ∞`.
* *Threshold.* `F_ℓ(0) = -r^{-ℓ-1}(ℓ φ(R) + R φ'(R))/(2ℓ+1)`. If it vanishes, the energy
  Wronskian and the expansion `(R f_ℓ' + ℓ f_ℓ)/k² → R² f_ℓ(0, R)/(2ℓ - 1)` give
  `F_ℓ(k)/k² → (f_ℓ(0,R)/(N φ₀(R))) (∫₀ᴿ φ₀² + R φ₀(R)²/(2ℓ - 1)) ≠ 0`, a zero of order exactly two
  (`jostFunctionL_threshold`). The second term is `∫_R^∞ (φ₀(R)(R/r)^ℓ)² dr`, the exterior norm of the
  zero-energy state.
* *Upper half-plane.* With `W(f(k₁), f(k₂))(R) = W(…)(x) - (k₁² - k₂²) ∫_R^x f(k₁) f(k₂)` and
  the exponential decay of `f_ℓ`, `f_ℓ'` and (by Cauchy estimates) their `k`-derivatives as
  `x → ∞`: zeros satisfy `Re k = 0` (QA-07.13), are simple (QA-07.14), have `κ² < max|V|`
  (monotonicity of `Re(φ̄ φ')`, `f_ℓ(iκ) = i^ℓ e^{-κr} p`, `f_ℓ'(iκ) = i^ℓ e^{-κr} q` with
  `p > 0 ≥ q`), and are finitely many (QA-07.15).
* *High energy.* `W(φ_ℓ, f_ℓ)(0⁺) = -(2ℓ+1) a_ℓ i^ℓ` gives
  `F_ℓ = -1 - (1/N) ∫₀ᴿ V φ_ℓ f_ℓ` (QA-07.16) and the Green-function Volterra equation (QA-07.17);
  `‖f_ℓ(±k, s)‖ ≤ A e^{∓Im k·s}(‖k‖ + 1/s)^ℓ`, the rescaled bound `‖φ_ℓ‖ ≤ 3s^{ℓ+1}` for `s‖k‖ ≤ 1`
  and a maximum argument on `[1/‖k‖, R]` give `‖φ_ℓ(s)‖(‖k‖+1/s)^ℓ ≤ (C/‖k‖) e^{Im k·s}`
  (`regularSolutionL_norm_le`), hence `‖F_ℓ + 1‖ ≤ C'/‖k‖` (QA-07.18) and `F_ℓ → -1` (QA-07.19).

**Not covered.** `ℓ = 0` (the s-wave chain is QA-07.1–QA-07.5); potentials without compact
support. The constants in QA-07.18 are existential (they depend on `ℓ`, `R`, `max|V|`).

Catalogue: partial QA-07 (proposed QA-07.8–QA-07.20). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- Kernel of the rescaled `ℓ`-wave Volterra equation, `t (1 - t^{2ℓ+1}) / (2ℓ + 1)`. -/
noncomputable def pwlKernel (ℓ : ℕ) (t : ℝ) : ℂ :=
  (((t - t ^ (2 * ℓ + 2)) / (2 * ℓ + 1) : ℝ) : ℂ)

/-- Picard terms of `w(r) = 1 + r² ∫₀¹ t (1 - t^{2ℓ+1})/(2ℓ+1) · (W(rt) - E) w(rt) dt`. -/
noncomputable def pwlTerm (ℓ : ℕ) (W : ℝ → ℂ) : ℕ → ℂ → ℝ → ℂ
  | 0 => fun _ _ => 1
  | n + 1 => fun E r => (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (r * t) - E) * pwlTerm ℓ W n E (r * t))

/-- The reduced regular solution `w = φ / r^{ℓ+1}` of the `ℓ`-wave equation. -/
noncomputable def pwlReduced (ℓ : ℕ) (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ :=
  ∑' n, pwlTerm ℓ W n E r

/-- `∂ᵣ w(r) = r ∫₀¹ t^{2ℓ+2} (W(rt) - E) w(rt) dt`. -/
noncomputable def pwlReducedDeriv (ℓ : ℕ) (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) * ∫ t in (0 : ℝ)..1,
    ((t ^ (2 * ℓ + 2) : ℝ) : ℂ) * ((W (r * t) - E) * pwlReduced ℓ W E (r * t))

/-- The `ℓ`-wave regular solution `φ_ℓ(k, r) = r^{ℓ+1} w(k², r)`. -/
noncomputable def regularSolutionL (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ (ℓ + 1) * pwlReduced ℓ (clampedPotential R V) (k ^ 2) r

/-- Its radial derivative `∂ᵣ φ_ℓ = (ℓ + 1) r^ℓ w + r^{ℓ+1} ∂ᵣ w`. -/
noncomputable def regularSolutionLDeriv (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (ℓ + 1) * (r : ℂ) ^ ℓ * pwlReduced ℓ (clampedPotential R V) (k ^ 2) r +
    (r : ℂ) ^ (ℓ + 1) * pwlReducedDeriv ℓ (clampedPotential R V) (k ^ 2) r

/-- The coefficients `a_j(ℓ + ½) = (ℓ + j)! / (2^j j! (ℓ - j)!)` of DLMF 10.49.1. -/
noncomputable def rhCoeff (ℓ j : ℕ) : ℂ :=
  ((ℓ + j).factorial : ℂ) / (2 ^ j * j.factorial * (ℓ - j).factorial)

/-- The outgoing `ℓ`-wave exterior solution (a Riccati–Hankel function),
`f_ℓ(k, r) = e^{ikr} ∑_{j=0}^{ℓ} i^j a_j(ℓ + ½) k^{ℓ-j} r^{-j}`. By DLMF 10.49.6,
`f_ℓ(k, r) = i^{ℓ+1} k^ℓ · (kr) h_ℓ^{(1)}(kr)`; the factor `k^ℓ` makes it entire in `k`. -/
noncomputable def riccatiHankel (ℓ : ℕ) (k : ℂ) (r : ℝ) : ℂ :=
  exp (I * k * r) * ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) * ((r : ℂ)⁻¹) ^ j

/-- Its radial derivative. -/
noncomputable def riccatiHankelDeriv (ℓ : ℕ) (k : ℂ) (r : ℝ) : ℂ :=
  exp (I * k * r) * ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
    (I * k * ((r : ℂ)⁻¹) ^ j - j * ((r : ℂ)⁻¹) ^ (j + 1))

/-- The `ℓ`-wave Jost function `F_ℓ(k) = W(φ_ℓ, f_ℓ)(R) / ((2ℓ + 1) a_ℓ(ℓ + ½) i^ℓ)`,
normalised so that it is `-1` for `V = 0`. -/
noncomputable def jostFunctionL (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  (regularSolutionL ℓ R V k R * riccatiHankelDeriv ℓ k R -
    regularSolutionLDeriv ℓ R V k R * riccatiHankel ℓ k R) / ((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ)

/-- The free `ℓ`-wave regular solution
`φ_ℓ⁰(k, r) = N (f_ℓ(k, r) - f_ℓ(-k, r)) / W(f_ℓ(-k), f_ℓ(k))`, with
`N = (2ℓ + 1) a_ℓ(ℓ + ½) i^ℓ` and the constant Wronskian `W(f_ℓ(-k), f_ℓ(k)) = 2i(-1)^ℓ k^{2ℓ+1}`. -/
noncomputable def freeRegularSolutionL (ℓ : ℕ) (k : ℂ) (r : ℝ) : ℂ :=
  (2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ * (riccatiHankel ℓ k r - riccatiHankel ℓ (-k) r) /
    (2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1))

/-- The free `ℓ`-wave Green function
`G(r, s) = (f_ℓ(-k, s) f_ℓ(k, r) - f_ℓ(k, s) f_ℓ(-k, r)) / W(f_ℓ(-k), f_ℓ(k))`. -/
noncomputable def freeGreenL (ℓ : ℕ) (k : ℂ) (r s : ℝ) : ℂ :=
  (riccatiHankel ℓ (-k) s * riccatiHankel ℓ k r - riccatiHankel ℓ k s * riccatiHankel ℓ (-k) r) /
    (2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1))

variable {ℓ : ℕ}

/-! ### Generic estimates for the rescaled Volterra operator -/

private lemma pwl_op_continuous {κ : ℝ → ℂ} (hκ : Continuous κ) {W : ℝ → ℂ} (hW : Continuous W)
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

private lemma pwl_hasDerivAt_intervalIntegral {G G' : ℂ → ℝ → ℂ}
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

private lemma pwl_op_hasDerivAt {κ : ℝ → ℂ} (hκ : Continuous κ) {W : ℝ → ℂ} (hW : Continuous W)
    {u D : ℂ → ℝ → ℂ} (hu : Continuous fun p : ℂ × ℝ => u p.1 p.2)
    (hDc : Continuous fun p : ℂ × ℝ => D p.1 p.2)
    (hD : ∀ E s, HasDerivAt (fun E => u E s) (D E s) E) (E : ℂ) (r : ℝ) :
    HasDerivAt (fun E => ∫ t in (0 : ℝ)..1, κ t * ((W (r * t) - E) * u E (r * t)))
      (∫ t in (0 : ℝ)..1, κ t * ((W (r * t) - E) * D E (r * t) - u E (r * t))) E := by
  have hrt : Continuous fun p : ℂ × ℝ => r * p.2 := continuous_const.mul continuous_snd
  refine pwl_hasDerivAt_intervalIntegral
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

private lemma pwl_op_norm_le {κ : ℝ → ℂ} (hκ : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1) {W : ℝ → ℂ}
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

private lemma pwlKernel_continuous : Continuous (pwlKernel ℓ) := by
  unfold pwlKernel
  fun_prop

private lemma pwlKernel_norm_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖pwlKernel ℓ t‖ ≤ 1 := by
  intro t ht
  rw [pwlKernel, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h4 : t ^ (2 * ℓ + 2) ≤ t := pow_le_of_le_one ht.1 ht.2 (by omega)
  have h5 : 0 ≤ t ^ (2 * ℓ + 2) := pow_nonneg ht.1 _
  have hl : (1 : ℝ) ≤ 2 * ℓ + 1 := by have := ℓ.cast_nonneg (α := ℝ); linarith
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith [ht.1, ht.2]
  · rw [div_le_iff₀ (by linarith)]; nlinarith [ht.1, ht.2]

private lemma pwlPowD_continuous : Continuous fun t : ℝ => ((t ^ (2 * ℓ + 2) : ℝ) : ℂ) := by
  fun_prop

private lemma pwlPowD_norm_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖((t ^ (2 * ℓ + 2) : ℝ) : ℂ)‖ ≤ 1 := by
  intro t ht
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 _)]
  exact pow_le_one₀ ht.1 ht.2

/-! ### The Picard terms -/

private lemma pwlTerm_continuous {W : ℝ → ℂ} (hW : Continuous W) :
    ∀ n, Continuous fun p : ℂ × ℝ => pwlTerm ℓ W n p.1 p.2
  | 0 => continuous_const
  | n + 1 => by
    have ih := pwlTerm_continuous hW n
    change Continuous fun p : ℂ × ℝ => (p.2 : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (p.2 * t) - p.1) * pwlTerm ℓ W n p.1 (p.2 * t))
    exact ((continuous_ofReal.comp continuous_snd).pow 2).mul
      (pwl_op_continuous (pwlKernel_continuous (ℓ := ℓ)) hW ih)

private lemma pwlTerm_hasDerivAt {W : ℝ → ℂ} (hW : Continuous W) :
    ∀ n, ∃ D : ℂ → ℝ → ℂ, (Continuous fun p : ℂ × ℝ => D p.1 p.2) ∧
      ∀ E r, HasDerivAt (fun E => pwlTerm ℓ W n E r) (D E r) E
  | 0 => ⟨fun _ _ => 0, continuous_const, fun _ _ => hasDerivAt_const _ _⟩
  | n + 1 => by
    obtain ⟨D, hDc, hD⟩ := pwlTerm_hasDerivAt hW n
    have hZ := (pwlTerm_continuous (ℓ := ℓ)) hW n
    refine ⟨fun E r => (r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1,
      pwlKernel ℓ t * ((W (r * t) - E) * D E (r * t) - pwlTerm ℓ W n E (r * t)), ?_, fun E r => ?_⟩
    · have h1 : Continuous fun q : (ℂ × ℝ) × ℝ => q.1.2 * q.2 :=
        (continuous_snd.comp continuous_fst).mul continuous_snd
      have h2 : Continuous fun q : (ℂ × ℝ) × ℝ => pwlKernel ℓ q.2 *
          ((W (q.1.2 * q.2) - q.1.1) * D q.1.1 (q.1.2 * q.2) - pwlTerm ℓ W n q.1.1 (q.1.2 * q.2)) :=
        ((pwlKernel_continuous (ℓ := ℓ)).comp continuous_snd).mul ((((hW.comp h1).sub
          (continuous_fst.comp continuous_fst)).mul
          (hDc.comp ((continuous_fst.comp continuous_fst).prodMk h1))).sub
          (hZ.comp ((continuous_fst.comp continuous_fst).prodMk h1)))
      exact ((continuous_ofReal.comp continuous_snd).pow 2).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℂ × ℝ) (t : ℝ) => pwlKernel ℓ t *
            ((W (p.2 * t) - p.1) * D p.1 (p.2 * t) - pwlTerm ℓ W n p.1 (p.2 * t))) h2 0 1)
    · exact (pwl_op_hasDerivAt (pwlKernel_continuous (ℓ := ℓ)) hW hZ hDc hD E r).const_mul _

private lemma pwlTerm_norm_le {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) :
    ∀ n E r, ‖pwlTerm ℓ W n E r‖ ≤ ((M + ‖E‖) * r ^ 2) ^ n / n.factorial
  | 0, E, r => by simp [pwlTerm]
  | n + 1, E, r => by
    have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
    set B := M + ‖E‖ with hBdef
    have hB : 0 ≤ B := by positivity
    have h := pwl_op_norm_le (pwlKernel_norm_le (ℓ := ℓ)) hWb E (pwlTerm ℓ W n E) n r (fun t _ => by
      have := pwlTerm_norm_le hWb n E (r * t)
      rw [mul_pow] at this
      calc ‖pwlTerm ℓ W n E (r * t)‖ ≤ B ^ n * ((r * t) ^ 2) ^ n / n.factorial := this
        _ = B ^ n / n.factorial * ((r * t) ^ 2) ^ n := by ring)
    change ‖(r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1,
      pwlKernel ℓ t * ((W (r * t) - E) * pwlTerm ℓ W n E (r * t))‖ ≤ _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    calc r ^ 2 * ‖∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (r * t) - E) * pwlTerm ℓ W n E (r * t))‖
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

private lemma pwlTerm_norm_le_of_le {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) {K T : ℝ}
    (n : ℕ) {E : ℂ} {r : ℝ} (hE : ‖E‖ ≤ K) (hr : |r| ≤ T) :
    ‖pwlTerm ℓ W n E r‖ ≤ ((M + K) * T ^ 2) ^ n / n.factorial := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  refine ((pwlTerm_norm_le (ℓ := ℓ)) hWb n E r).trans ?_
  have hr2 : r ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have h1 : 0 ≤ M + ‖E‖ := by positivity
  gcongr
  · linarith [norm_nonneg E]

private lemma pwlTerm_summable {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) :
    Summable fun n => pwlTerm ℓ W n E r :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial _)
    (fun n => (pwlTerm_norm_le (ℓ := ℓ)) hWb n E r)

/-! ### The reduced solution -/

private lemma pwlReduced_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => pwlReduced ℓ W p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  have hU : ContinuousOn (fun p : ℂ × ℝ => pwlReduced ℓ W p.1 p.2)
      (Metric.ball 0 (‖p₀‖ + 1)) := by
    refine continuousOn_tsum (fun n => ((pwlTerm_continuous (ℓ := ℓ)) hW n).continuousOn)
      (Real.summable_pow_div_factorial ((M + (‖p₀‖ + 1)) * (‖p₀‖ + 1) ^ 2)) ?_
    intro n p hp
    have hp' : ‖p‖ ≤ ‖p₀‖ + 1 := (mem_ball_zero_iff.mp hp).le
    exact (pwlTerm_norm_le_of_le (ℓ := ℓ)) hWb n ((norm_fst_le p).trans hp')
      (by simpa [Real.norm_eq_abs] using (norm_snd_le p).trans hp')
  exact hU.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

private lemma pwlReduced_differentiable {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (r : ℝ) : Differentiable ℂ fun E => pwlReduced ℓ W E r := by
  intro E₀
  have hU : DifferentiableOn ℂ (fun E => pwlReduced ℓ W E r) (Metric.ball 0 (‖E₀‖ + 1)) :=
    differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial _)
      (fun n => fun E _ => (by
        obtain ⟨D, -, hD⟩ := (pwlTerm_hasDerivAt (ℓ := ℓ)) hW n
        exact (hD E r).differentiableAt.differentiableWithinAt)) Metric.isOpen_ball
      (fun n E hE => (pwlTerm_norm_le_of_le (ℓ := ℓ)) hWb n
        (by simpa using (mem_ball_zero_iff.mp hE).le) le_rfl)
  exact hU.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- Interchange of the rescaled operator with a dominated series. -/
private lemma pwl_op_hasSum {κ : ℝ → ℂ} (hκ : Continuous κ)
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

private lemma pwlReduced_volterra {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) :
    pwlReduced ℓ W E r = 1 + (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (r * t) - E) * pwlReduced ℓ W E (r * t)) := by
  have hs := pwl_op_hasSum (pwlKernel_continuous (ℓ := ℓ)) (pwlKernel_norm_le (ℓ := ℓ)) hW hWb E r
    (fun n s => pwlTerm ℓ W n E s) (fun s => pwlReduced ℓ W E s)
    (fun n => ((pwlTerm_continuous (ℓ := ℓ)) hW n).comp (continuous_const.prodMk continuous_id))
    (fun s => ((pwlTerm_summable (ℓ := ℓ)) hWb E s).hasSum)
    (fun n => ((M + ‖E‖) * |r| ^ 2) ^ n / n.factorial)
    (fun n t ht => (pwlTerm_norm_le_of_le (ℓ := ℓ)) hWb (T := |r|) n le_rfl (by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg r) ht.2))
    (Real.summable_pow_div_factorial _)
  have hall := (hasSum_nat_add_iff (f := fun n => pwlTerm ℓ W n E r) 1).mp
    (hs.mul_left ((r : ℂ) ^ 2))
  rw [pwlReduced, hall.tsum_eq]
  simp [pwlTerm, add_comm]

private lemma pwlReduced_zero (W : ℝ → ℂ) (E : ℂ) : pwlReduced ℓ W E 0 = 1 := by
  rw [pwlReduced, tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pwlTerm]

private lemma pwlReduced_norm_le {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) :
    ‖pwlReduced ℓ W E r‖ ≤ Real.exp ((M + ‖E‖) * r ^ 2) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tsum_of_norm_bounded (Real.summable_pow_div_factorial _).hasSum
    (fun n => (pwlTerm_norm_le (ℓ := ℓ)) hWb n E r)

/-! ### Reality, the derivative factor and uniqueness -/

private lemma pwlTerm_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) :
    ∀ n E r, pwlTerm ℓ W n (conj E) r = conj (pwlTerm ℓ W n E r)
  | 0, E, r => by simp [pwlTerm]
  | n + 1, E, r => by
    change (r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1,
        pwlKernel ℓ t * ((W (r * t) - conj E) * pwlTerm ℓ W n (conj E) (r * t)) =
      conj ((r : ℂ) ^ 2 * ∫ t in (0 : ℝ)..1,
        pwlKernel ℓ t * ((W (r * t) - E) * pwlTerm ℓ W n E (r * t)))
    rw [map_mul, ← intervalIntegral.intervalIntegral_conj]
    congr 1
    · simp
    · congr 1
      funext t
      simp only [pwlTerm_conj hReal n E (r * t), map_mul, map_sub, hReal, pwlKernel, conj_ofReal]

private lemma pwlReduced_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) (E : ℂ) (r : ℝ) :
    pwlReduced ℓ W (conj E) r = conj (pwlReduced ℓ W E r) := by
  rw [pwlReduced, pwlReduced, Complex.conj_tsum]
  exact tsum_congr fun n => (pwlTerm_conj (ℓ := ℓ)) hReal n E r

private lemma pwlReducedDeriv_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) (E : ℂ) (r : ℝ) :
    pwlReducedDeriv ℓ W (conj E) r = conj (pwlReducedDeriv ℓ W E r) := by
  unfold pwlReducedDeriv
  rw [map_mul, conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  congr 1
  funext t
  simp [(pwlReduced_conj (ℓ := ℓ)) hReal E (r * t), hReal]

private lemma pwlReducedDeriv_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => pwlReducedDeriv ℓ W p.1 p.2 :=
  (continuous_ofReal.comp continuous_snd).mul
    (pwl_op_continuous (pwlPowD_continuous (ℓ := ℓ)) hW ((pwlReduced_continuous (ℓ := ℓ)) hW hWb))

private lemma pwlReducedDeriv_differentiable {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (r : ℝ) : Differentiable ℂ fun E => pwlReducedDeriv ℓ W E r := by
  intro E₀
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  set K := ‖E₀‖ + 1 with hK
  have hsum : ∀ E, HasSum (fun n => (r : ℂ) * ∫ t in (0 : ℝ)..1,
      ((t ^ (2 * ℓ + 2) : ℝ) : ℂ) * ((W (r * t) - E) * pwlTerm ℓ W n E (r * t))) (pwlReducedDeriv ℓ W E r) := by
    intro E
    have hs := pwl_op_hasSum (pwlPowD_continuous (ℓ := ℓ)) (pwlPowD_norm_le (ℓ := ℓ)) hW hWb E r
      (fun n s => pwlTerm ℓ W n E s) (fun s => pwlReduced ℓ W E s)
      (fun n => ((pwlTerm_continuous (ℓ := ℓ)) hW n).comp (continuous_const.prodMk continuous_id))
      (fun s => ((pwlTerm_summable (ℓ := ℓ)) hWb E s).hasSum)
      (fun n => ((M + ‖E‖) * |r| ^ 2) ^ n / n.factorial)
      (fun n t ht => (pwlTerm_norm_le_of_le (ℓ := ℓ)) hWb (T := |r|) n le_rfl (by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_right (abs_nonneg r) ht.2))
      (Real.summable_pow_div_factorial _)
    exact hs.mul_left _
  have hU : DifferentiableOn ℂ (fun E => pwlReducedDeriv ℓ W E r) (Metric.ball 0 K) := by
    have h := differentiableOn_tsum_of_summable_norm (U := Metric.ball (0 : ℂ) K)
      (F := fun n E => (r : ℂ) * ∫ t in (0 : ℝ)..1,
        ((t ^ (2 * ℓ + 2) : ℝ) : ℂ) * ((W (r * t) - E) * pwlTerm ℓ W n E (r * t)))
      (u := fun n => |r| * ((M + K) * (((M + K) * r ^ 2) ^ n / n.factorial)))
      (((Real.summable_pow_div_factorial _).mul_left _).mul_left _)
      (fun n E _ => by
        obtain ⟨D, hDc, hD⟩ := (pwlTerm_hasDerivAt (ℓ := ℓ)) hW n
        exact ((pwl_op_hasDerivAt (pwlPowD_continuous (ℓ := ℓ)) hW ((pwlTerm_continuous (ℓ := ℓ)) hW n) hDc hD E
          r).const_mul (r : ℂ)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
      (fun n E hE => by
        have hE' : ‖E‖ ≤ K := by simpa using (mem_ball_zero_iff.mp hE).le
        have hB : 0 ≤ M + ‖E‖ := by positivity
        have h := pwl_op_norm_le (pwlPowD_norm_le (ℓ := ℓ)) hWb E (pwlTerm ℓ W n E)
          (c := (M + ‖E‖) ^ n / n.factorial) n r (fun t _ => by
            have := (pwlTerm_norm_le (ℓ := ℓ)) hWb n E (r * t)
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

private lemma pwl_step_le {B c r2 : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hr2 : 0 ≤ r2) (n : ℕ) :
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

private lemma pwlReduced_unique {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) {R : ℝ} (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 R))
    (hvol : ∀ r ∈ Icc 0 R, u r = 1 + (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (r * t) - E) * u (r * t))) :
    ∀ r ∈ Icc 0 R, u r = pwlReduced ℓ W E r := by
  intro r₀ hr₀
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  set B := M + ‖E‖ with hBdef
  have hB : 0 ≤ B := by positivity
  set d : ℝ → ℂ := fun r => u r - pwlReduced ℓ W E r with hd
  have hwc : Continuous (pwlReduced ℓ W E) :=
    ((pwlReduced_continuous (ℓ := ℓ)) hW hWb).comp (continuous_const.prodMk continuous_id)
  have hdc : ContinuousOn d (Icc 0 R) := hu.sub hwc.continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD r₀ hr₀)
  have hmem : ∀ r ∈ Icc 0 R, ∀ t ∈ Icc (0 : ℝ) 1, r * t ∈ Icc 0 R := fun r hr t ht =>
    ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_right hr.1 ht.2).trans hr.2⟩
  have hdvol : ∀ r ∈ Icc 0 R, d r = (r : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (r * t) - E) * d (r * t)) := by
    intro r hr
    have hrt : Continuous fun t : ℝ => r * t := continuous_const.mul continuous_id
    have hint1 : IntervalIntegrable
        (fun t => pwlKernel ℓ t * ((W (r * t) - E) * u (r * t))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact (pwlKernel_continuous (ℓ := ℓ)).continuousOn.mul
        (((hW.comp hrt).sub continuous_const).continuousOn.mul
          (hu.comp hrt.continuousOn (fun t ht => hmem r hr t ht)))
    have hint2 : IntervalIntegrable
        (fun t => pwlKernel ℓ t * ((W (r * t) - E) * pwlReduced ℓ W E (r * t))) volume 0 1 :=
      ((pwlKernel_continuous (ℓ := ℓ)).mul (((hW.comp hrt).sub continuous_const).mul
        (hwc.comp hrt))).intervalIntegrable _ _
    have hsplit : (∫ t in (0 : ℝ)..1,
        pwlKernel ℓ t * ((W (r * t) - E) * (u (r * t) - pwlReduced ℓ W E (r * t)))) =
        (∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (r * t) - E) * u (r * t))) -
          ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((W (r * t) - E) * pwlReduced ℓ W E (r * t)) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      congr 1
      funext t
      ring
    simp only [hd]
    rw [hsplit]
    conv_lhs => rw [hvol r hr, (pwlReduced_volterra (ℓ := ℓ)) hW hWb E r]
    ring
  have hbound : ∀ n : ℕ, ∀ r ∈ Icc 0 R, ‖d r‖ ≤ D * (B * r ^ 2) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro r hr; simpa using hD r hr
    | succ n ih =>
      intro r hr
      rw [hdvol r hr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h := pwl_op_norm_le (pwlKernel_norm_le (ℓ := ℓ)) hWb E d (c := D * B ^ n / n.factorial) n r
        (fun t ht => by
          have := ih (r * t) (hmem r hr t ht)
          rw [mul_pow] at this
          exact this.trans (le_of_eq (by ring)))
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans
        (pwl_step_le hB hD0 (sq_nonneg r) n)
  have hlim : Tendsto (fun n : ℕ => D * ((B * r₀ ^ 2) ^ n / n.factorial)) atTop (𝓝 (D * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (B * r₀ ^ 2)).const_mul D
  rw [mul_zero] at hlim
  have h0 : ‖d r₀‖ ≤ 0 := ge_of_tendsto' hlim fun n => by
    rw [← mul_div_assoc]; exact hbound n r₀ hr₀
  have : d r₀ = 0 := norm_le_zero_iff.mp h0
  simpa [hd, sub_eq_zero] using this

/-! ### The radial derivatives (away from `r = 0`) -/

private lemma pwl_int_pow (g : ℝ → ℂ) (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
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

private lemma pwl_two_l_ne : (2 * (ℓ : ℂ) + 1) ≠ 0 := by
  have : (2 * (ℓ : ℂ) + 1) = ((2 * ℓ + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

private lemma pwl_hasDerivAt_pow_div (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ n) (n * (r : ℂ) ^ n / r) r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have h := (hasDerivAt_pow n (r : ℂ)).comp_ofReal
  refine h.congr_deriv ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    ring

private lemma pwlReduced_eq_of_ne {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) {r : ℝ} (hr : r ≠ 0) :
    pwlReduced ℓ W E r = 1 +
        (∫ s in (0 : ℝ)..r, ((s ^ 1 : ℝ) : ℂ) * ((W s - E) * pwlReduced ℓ W E s)) / (2 * ℓ + 1) -
        (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * ((W s - E) * pwlReduced ℓ W E s)) /
          ((2 * ℓ + 1) * (r : ℂ) ^ (2 * ℓ + 1)) ∧
      pwlReducedDeriv ℓ W E r =
        (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * ((W s - E) * pwlReduced ℓ W E s)) /
          (r : ℂ) ^ (2 * ℓ + 2) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hl := pwl_two_l_ne (ℓ := ℓ)
  set g : ℝ → ℂ := fun s => (W s - E) * pwlReduced ℓ W E s with hg
  have hwc : Continuous (pwlReduced ℓ W E) :=
    ((pwlReduced_continuous (ℓ := ℓ)) hW hWb).comp (continuous_const.prodMk continuous_id)
  have hgc : Continuous g := (hW.sub continuous_const).mul hwc
  have hrt : Continuous fun t : ℝ => r * t := continuous_const.mul continuous_id
  have h1 := pwl_int_pow g 1 hr
  have h4 := pwl_int_pow g (2 * ℓ + 2) hr
  have hint : ∀ m : ℕ, IntervalIntegrable (fun t : ℝ => ((t ^ m : ℝ) : ℂ) * g (r * t)) volume 0 1 :=
    fun m => ((continuous_ofReal.comp (continuous_pow m)).mul (hgc.comp hrt)).intervalIntegrable _ _
  show pwlReduced ℓ W E r = 1 + (∫ s in (0 : ℝ)..r, ((s ^ 1 : ℝ) : ℂ) * g s) / (2 * ℓ + 1) -
      (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * g s) / ((2 * ℓ + 1) * (r : ℂ) ^ (2 * ℓ + 1)) ∧
    pwlReducedDeriv ℓ W E r = (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * g s) /
      (r : ℂ) ^ (2 * ℓ + 2)
  have hk : (∫ t in (0 : ℝ)..1, pwlKernel ℓ t * g (r * t)) = (1 / (2 * ℓ + 1) : ℂ) *
      ((∫ t in (0 : ℝ)..1, ((t ^ 1 : ℝ) : ℂ) * g (r * t)) -
        ∫ t in (0 : ℝ)..1, ((t ^ (2 * ℓ + 2) : ℝ) : ℂ) * g (r * t)) := by
    rw [← intervalIntegral.integral_sub (hint 1) (hint _), ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    simp only [pwlKernel]
    push_cast
    field_simp
  constructor
  · conv_lhs => rw [(pwlReduced_volterra (ℓ := ℓ)) hW hWb E r]
    change 1 + (r : ℂ) ^ 2 * (∫ t in (0 : ℝ)..1, pwlKernel ℓ t * g (r * t)) = _
    rw [hk, h1, h4]
    generalize (∫ s in (0 : ℝ)..r, ((s ^ 1 : ℝ) : ℂ) * g s) = A
    generalize (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * g s) = B
    field_simp
    ring
  · change (r : ℂ) * (∫ t in (0 : ℝ)..1, ((t ^ (2 * ℓ + 2) : ℝ) : ℂ) * g (r * t)) = _
    rw [h4]
    generalize (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * g s) = B
    field_simp
    ring

private lemma pwlReduced_hasDerivAt {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (pwlReduced ℓ W E) (pwlReducedDeriv ℓ W E r) r ∧
      HasDerivAt (pwlReducedDeriv ℓ W E)
        ((W r - E) * pwlReduced ℓ W E r - (2 * ℓ + 2) * pwlReducedDeriv ℓ W E r / r) r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hl := pwl_two_l_ne (ℓ := ℓ)
  set g : ℝ → ℂ := fun s => (W s - E) * pwlReduced ℓ W E s with hg
  have hwc : Continuous (pwlReduced ℓ W E) :=
    ((pwlReduced_continuous (ℓ := ℓ)) hW hWb).comp (continuous_const.prodMk continuous_id)
  have hgc : Continuous g := (hW.sub continuous_const).mul hwc
  have hA : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, ((s ^ 1 : ℝ) : ℂ) * g s)
      (((r ^ 1 : ℝ) : ℂ) * g r) r :=
    ((((continuous_ofReal.comp (continuous_pow 1)).mul hgc)).integral_hasStrictDerivAt
      0 r).hasDerivAt
  have hB : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * g s)
      (((r ^ (2 * ℓ + 2) : ℝ) : ℂ) * g r) r :=
    ((((continuous_ofReal.comp (continuous_pow _)).mul hgc)).integral_hasStrictDerivAt
      0 r).hasDerivAt
  have hX3 : HasDerivAt (fun x : ℝ => (2 * ℓ + 1 : ℂ) * (x : ℂ) ^ (2 * ℓ + 1))
      ((2 * ℓ + 1 : ℂ) * (((2 * ℓ + 1 : ℕ) : ℂ) * (r : ℂ) ^ (2 * ℓ + 1) / r)) r :=
    (pwl_hasDerivAt_pow_div (2 * ℓ + 1) hr).const_mul _
  have hX4 := pwl_hasDerivAt_pow_div (2 * ℓ + 2) hr
  have hev : ∀ᶠ x in 𝓝 r, x ≠ 0 := isOpen_ne.mem_nhds hr
  have hp : pwlReducedDeriv ℓ W E r = (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * g s) /
      (r : ℂ) ^ (2 * ℓ + 2) :=
    ((pwlReduced_eq_of_ne (ℓ := ℓ)) hW hWb E hr).2
  constructor
  · have hF := ((hA.div_const (2 * ℓ + 1)).const_add 1).sub
      (hB.fun_div hX3 (by simp [hr', hl]))
    refine (hF.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with x hx using ((pwlReduced_eq_of_ne (ℓ := ℓ)) hW hWb E hx).1
    · rw [hp]
      generalize (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * g s) = B
      push_cast
      field_simp
      ring
  · have hF := hB.fun_div hX4 (by simp [hr'])
    refine (hF.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with x hx using ((pwlReduced_eq_of_ne (ℓ := ℓ)) hW hWb E hx).2
    · rw [hp]
      generalize (∫ s in (0 : ℝ)..r, ((s ^ (2 * ℓ + 2) : ℝ) : ℂ) * g s) = B
      push_cast
      field_simp
      ring

/-- The radial equation for `φ = r^{ℓ+1} w` away from the origin. -/
private lemma pwl_phi_hasDerivAt {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (ℓ + 1) * pwlReduced ℓ W E x)
        ((ℓ + 1) * (r : ℂ) ^ ℓ * pwlReduced ℓ W E r +
          (r : ℂ) ^ (ℓ + 1) * pwlReducedDeriv ℓ W E r) r ∧
      HasDerivAt (fun x : ℝ => (ℓ + 1) * (x : ℂ) ^ ℓ * pwlReduced ℓ W E x +
          (x : ℂ) ^ (ℓ + 1) * pwlReducedDeriv ℓ W E x)
        (((ℓ * (ℓ + 1) : ℂ) / (r : ℂ) ^ 2 + W r - E) *
          ((r : ℂ) ^ (ℓ + 1) * pwlReduced ℓ W E r)) r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  obtain ⟨hw, hp⟩ := (pwlReduced_hasDerivAt (ℓ := ℓ)) hW hWb E hr
  have hXl := pwl_hasDerivAt_pow_div ℓ hr
  have hXl1 := pwl_hasDerivAt_pow_div (ℓ + 1) hr
  constructor
  · refine (hXl1.mul hw).congr_deriv ?_
    push_cast
    field_simp
    ring
  · refine (((hXl.const_mul ((ℓ : ℂ) + 1)).mul hw).add (hXl1.mul hp)).congr_deriv ?_
    push_cast
    field_simp
    ring

/-! ### Proof-only abbreviations and the energy Wronskian -/

private noncomputable def pwlPhi (ℓ : ℕ) (W : ℝ → ℂ) (E : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (ℓ + 1) * pwlReduced ℓ W E x

private noncomputable def pwlPhiD (ℓ : ℕ) (W : ℝ → ℂ) (E : ℂ) (x : ℝ) : ℂ :=
  (ℓ + 1) * (x : ℂ) ^ ℓ * pwlReduced ℓ W E x + (x : ℂ) ^ (ℓ + 1) * pwlReducedDeriv ℓ W E x

private lemma pwlPhi_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => pwlPhi ℓ W p.1 p.2 :=
  ((continuous_ofReal.comp continuous_snd).pow (ℓ + 1)).mul ((pwlReduced_continuous (ℓ := ℓ)) hW hWb)

private lemma pwlPhiD_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => pwlPhiD ℓ W p.1 p.2 :=
  ((continuous_const.mul ((continuous_ofReal.comp continuous_snd).pow ℓ)).mul
    ((pwlReduced_continuous (ℓ := ℓ)) hW hWb)).add
    (((continuous_ofReal.comp continuous_snd).pow (ℓ + 1)).mul ((pwlReducedDeriv_continuous (ℓ := ℓ)) hW hWb))

private lemma pwl_wronskian {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E₁ E₂ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    pwlPhi ℓ W E₁ R * pwlPhiD ℓ W E₂ R - pwlPhiD ℓ W E₁ R * pwlPhi ℓ W E₂ R =
      (E₁ - E₂) * ∫ x in (0 : ℝ)..R, pwlPhi ℓ W E₁ x * pwlPhi ℓ W E₂ x := by
  have hφc : ∀ E, Continuous (pwlPhi ℓ W E) := fun E => by
    have := ((pwlPhi_continuous (ℓ := ℓ)) hW hWb).comp₂ (continuous_const (y := E)) continuous_id
    simpa using this
  have hφDc : ∀ E, Continuous (pwlPhiD ℓ W E) := fun E => by
    have := ((pwlPhiD_continuous (ℓ := ℓ)) hW hWb).comp₂ (continuous_const (y := E)) continuous_id
    simpa using this
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (f := fun x => pwlPhi ℓ W E₁ x * pwlPhiD ℓ W E₂ x - pwlPhiD ℓ W E₁ x * pwlPhi ℓ W E₂ x)
    (f' := fun x => (E₁ - E₂) * (pwlPhi ℓ W E₁ x * pwlPhi ℓ W E₂ x))
    (((hφc E₁).mul (hφDc E₂)).sub ((hφDc E₁).mul (hφc E₂))).continuousOn
    (fun x hx => by
      have hx0 : x ≠ 0 := hx.1.ne'
      obtain ⟨h1, h1'⟩ := (pwl_phi_hasDerivAt (ℓ := ℓ)) hW hWb E₁ hx0
      obtain ⟨h2, h2'⟩ := (pwl_phi_hasDerivAt (ℓ := ℓ)) hW hWb E₂ hx0
      have g1 : HasDerivAt (pwlPhi ℓ W E₁) (pwlPhiD ℓ W E₁ x) x := h1
      have g1' : HasDerivAt (pwlPhiD ℓ W E₁)
          (((ℓ * (ℓ + 1) : ℂ) / (x : ℂ) ^ 2 + W x - E₁) * pwlPhi ℓ W E₁ x) x := h1'
      have g2 : HasDerivAt (pwlPhi ℓ W E₂) (pwlPhiD ℓ W E₂ x) x := h2
      have g2' : HasDerivAt (pwlPhiD ℓ W E₂)
          (((ℓ * (ℓ + 1) : ℂ) / (x : ℂ) ^ 2 + W x - E₂) * pwlPhi ℓ W E₂ x) x := h2'
      refine ((g1.mul g2').sub (g1'.mul g2)).congr_deriv ?_
      ring)
    ((continuous_const.mul ((hφc E₁).mul (hφc E₂))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at key
  have h0 : pwlPhi ℓ W E₁ 0 * pwlPhiD ℓ W E₂ 0 - pwlPhiD ℓ W E₁ 0 * pwlPhi ℓ W E₂ 0 = 0 := by
    simp [pwlPhi, pwlPhiD]
  rw [h0, sub_zero] at key
  exact key.symm

private lemma pwl_phi_sq_pos {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (hReal : ∀ s, conj (W s) = W s) {E : ℂ} (hE : conj E = E)
    {R : ℝ} (hR : 0 < R) :
    ∃ j : ℝ, 0 < j ∧ ∫ x in (0 : ℝ)..R, pwlPhi ℓ W E x * pwlPhi ℓ W E x = (j : ℂ) := by
  set ρ : ℝ → ℝ := fun x => (pwlReduced ℓ W E x).re with hρ
  have hwc : Continuous (pwlReduced ℓ W E) :=
    ((pwlReduced_continuous (ℓ := ℓ)) hW hWb).comp (continuous_const.prodMk continuous_id)
  have hρc : Continuous ρ := continuous_re.comp hwc
  have hwr : ∀ x, pwlReduced ℓ W E x = (ρ x : ℂ) := fun x => by
    have h := (pwlReduced_conj (ℓ := ℓ)) hReal E x
    rw [hE] at h
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  set g : ℝ → ℝ := fun x => (x ^ (ℓ + 1) * ρ x) ^ 2 with hg
  have hgc : Continuous g := ((continuous_pow _).mul hρc).pow 2
  have hint : (∫ x in (0 : ℝ)..R, pwlPhi ℓ W E x * pwlPhi ℓ W E x) = ((∫ x in (0 : ℝ)..R, g x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    funext x
    simp only [pwlPhi, hwr, hg]
    push_cast
    ring
  refine ⟨∫ x in (0 : ℝ)..R, g x, ?_, hint⟩
  have hρ0 : ρ 0 = 1 := by simp [hρ, (pwlReduced_zero (ℓ := ℓ))]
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
    have h2 : 0 < x ^ (ℓ + 1) * ρ x := mul_pos (pow_pos hx.1 _) h1
    exact pow_pos h2 2
  have hnn : 0 ≤ ∫ x in δ..R, g x :=
    intervalIntegral.integral_nonneg hδR fun x _ => sq_nonneg _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 δ)
    (hgc.intervalIntegrable δ R)]
  linarith

private lemma pwl_edge_ne_zero {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (hReal : ∀ s, conj (W s) = W s) {E : ℂ} (hE : conj E = E)
    {R : ℝ} (hR : 0 < R) : ¬ (pwlPhi ℓ W E R = 0 ∧ pwlPhiD ℓ W E R = 0) := by
  rintro ⟨h0, h1⟩
  obtain ⟨j, hj, hJ⟩ := (pwl_phi_sq_pos (ℓ := ℓ)) hW hWb hReal hE hR
  set J : ℂ → ℂ := fun E' => ∫ x in (0 : ℝ)..R, pwlPhi ℓ W E x * pwlPhi ℓ W E' x with hJdef
  have hφ := (pwlPhi_continuous (ℓ := ℓ)) hW hWb
  have hJc : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (E' : ℂ) (x : ℝ) => pwlPhi ℓ W E x * pwlPhi ℓ W E' x)
      ((hφ.comp (continuous_const.prodMk continuous_snd)).mul hφ) 0 R
  have hJ0 : ∀ E', E' ≠ E → J E' = 0 := by
    intro E' hE'
    have hw := (pwl_wronskian (ℓ := ℓ)) hW hWb E E' hR.le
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

private lemma pwl_clamped_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : Continuous (clampedPotential R V) :=
  hV.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (clampedPotential_arg_mem hR)

private lemma pwl_clamped_bounded {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : ∃ M, ∀ s, ‖clampedPotential R V s‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  exact ⟨M, fun s => hM _ (clampedPotential_arg_mem hR s)⟩

private lemma pwl_clamped_eq {R : ℝ} {V : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc 0 R) :
    clampedPotential R V s = V s := by
  rw [clampedPotential, min_eq_right hs.2, max_eq_right hs.1]

private lemma pwl_clamped_conj {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (s : ℝ) :
    conj (clampedPotential R V s) = clampedPotential R V s :=
  Complex.conj_eq_iff_im.mpr (hReal _ (clampedPotential_arg_mem hR s))

private lemma pwl_mem {R r t : ℝ} (hr : r ∈ Icc 0 R) (ht : t ∈ uIcc (0 : ℝ) 1) :
    r * t ∈ Icc 0 R := by
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_right hr.1 ht.2).trans hr.2⟩

/-! ### The regular solution -/

/-- **The `ℓ`-wave regular solution: Volterra equation, existence and uniqueness.**
For `ℓ : ℕ`, `R ≥ 0` and a potential continuous on `[0, R]`, the reduced regular solution
`w = φ_ℓ / r^{ℓ+1}` satisfies `w(0) = 1` and, on `[0, R]`,
`w(r) = 1 + r² ∫₀¹ t (1 - t^{2ℓ+1})/(2ℓ+1) · (V(rt) - k²) w(rt) dt`; any function continuous on
`[0, R]` satisfying this equation there coincides with `w`. -/
theorem regularSolutionL_reduced_volterra (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    pwlReduced ℓ (clampedPotential R V) (k ^ 2) 0 = 1 ∧
      (∀ r ∈ Icc 0 R, pwlReduced ℓ (clampedPotential R V) (k ^ 2) r = 1 + (r : ℂ) ^ 2 *
        ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((V (r * t) - k ^ 2) *
          pwlReduced ℓ (clampedPotential R V) (k ^ 2) (r * t))) ∧
      ∀ u : ℝ → ℂ, ContinuousOn u (Icc 0 R) →
        (∀ r ∈ Icc 0 R, u r = 1 + (r : ℂ) ^ 2 *
          ∫ t in (0 : ℝ)..1, pwlKernel ℓ t * ((V (r * t) - k ^ 2) * u (r * t))) →
        ∀ r ∈ Icc 0 R, u r = pwlReduced ℓ (clampedPotential R V) (k ^ 2) r := by
  obtain ⟨M, hM⟩ := pwl_clamped_bounded hR hV
  have hW := pwl_clamped_continuous hR hV
  refine ⟨pwlReduced_zero (ℓ := ℓ) _ _, fun r hr => ?_, fun u hu hvol => ?_⟩
  · conv_lhs => rw [pwlReduced_volterra (ℓ := ℓ) hW hM (k ^ 2) r]
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [pwl_clamped_eq (pwl_mem hr ht)]
  · refine pwlReduced_unique (ℓ := ℓ) hW hM (k ^ 2) u hu fun r hr => ?_
    rw [hvol r hr]
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [pwl_clamped_eq (pwl_mem hr ht)]

/-- **The `ℓ`-wave radial equation.** On `(0, R]` the regular solution solves
`φ_ℓ'' = (ℓ(ℓ+1)/r² + V - k²) φ_ℓ`, with `regularSolutionLDeriv` its derivative. -/
theorem regularSolutionL_ode (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivAt (regularSolutionL ℓ R V k) (regularSolutionLDeriv ℓ R V k r) r ∧
      HasDerivAt (regularSolutionLDeriv ℓ R V k)
        (((ℓ * (ℓ + 1) : ℂ) / (r : ℂ) ^ 2 + V r - k ^ 2) * regularSolutionL ℓ R V k r) r := by
  obtain ⟨M, hM⟩ := pwl_clamped_bounded hR hV
  have hW := pwl_clamped_continuous hR hV
  obtain ⟨h1, h2⟩ := pwl_phi_hasDerivAt (ℓ := ℓ) hW hM (k ^ 2) hr.1.ne'
  rw [pwl_clamped_eq ⟨hr.1.le, hr.2⟩] at h2
  exact ⟨h1, h2⟩

/-- **Behaviour at the origin.** `φ_ℓ(0) = 0`, `φ_ℓ(r)/r^{ℓ+1} → 1` and
`φ_ℓ'(r)/r^ℓ → ℓ + 1` as `r → 0`: the regular solution behaves like `r^{ℓ+1}`. -/
theorem regularSolutionL_origin (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    regularSolutionL ℓ R V k 0 = 0 ∧
      Tendsto (fun r : ℝ => regularSolutionL ℓ R V k r / (r : ℂ) ^ (ℓ + 1)) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun r : ℝ => regularSolutionLDeriv ℓ R V k r / (r : ℂ) ^ ℓ) (𝓝[≠] 0)
        (𝓝 (ℓ + 1)) := by
  obtain ⟨M, hM⟩ := pwl_clamped_bounded hR hV
  have hW := pwl_clamped_continuous hR hV
  set W := clampedPotential R V with hWdef
  have hwc : Continuous (pwlReduced ℓ W (k ^ 2)) := by
    have := (pwlReduced_continuous (ℓ := ℓ) hW hM).comp₂ (continuous_const (y := k ^ 2))
      continuous_id
    simpa using this
  have hpc : Continuous (pwlReducedDeriv ℓ W (k ^ 2)) := by
    have := (pwlReducedDeriv_continuous (ℓ := ℓ) hW hM).comp₂ (continuous_const (y := k ^ 2))
      continuous_id
    simpa using this
  refine ⟨by simp [regularSolutionL], ?_, ?_⟩
  · have h := (hwc.tendsto' 0 1 (pwlReduced_zero (ℓ := ℓ) W _)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h.congr' (eventually_nhdsWithin_of_forall (s := {0}ᶜ) fun r hr => ?_)
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    show _ = (r : ℂ) ^ (ℓ + 1) * pwlReduced ℓ W (k ^ 2) r / (r : ℂ) ^ (ℓ + 1)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hr')]
  · have hc : Continuous fun r : ℝ => (ℓ + 1) * pwlReduced ℓ W (k ^ 2) r +
        (r : ℂ) * pwlReducedDeriv ℓ W (k ^ 2) r :=
      (continuous_const.mul hwc).add (continuous_ofReal.mul hpc)
    have h := (hc.tendsto' 0 (ℓ + 1) (by simp [pwlReduced_zero])).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h.congr' (eventually_nhdsWithin_of_forall (s := {0}ᶜ) fun r hr => ?_)
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    simp only [regularSolutionLDeriv]
    field_simp
    ring

/-- **QA-07.8 · Analyticity in `k`.** For each `r`, `φ_ℓ(k, r)` and `∂ᵣ φ_ℓ(k, r)` are entire
in `k`, and both are jointly continuous in `(k, r)`. -/
theorem regularSolutionL_differentiable (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (r : ℝ) :
    Differentiable ℂ (fun k => regularSolutionL ℓ R V k r) ∧
      Differentiable ℂ (fun k => regularSolutionLDeriv ℓ R V k r) ∧
      Continuous (fun p : ℂ × ℝ => regularSolutionL ℓ R V p.1 p.2) ∧
      Continuous (fun p : ℂ × ℝ => regularSolutionLDeriv ℓ R V p.1 p.2) := by
  obtain ⟨M, hM⟩ := pwl_clamped_bounded hR hV
  have hW := pwl_clamped_continuous hR hV
  set W := clampedPotential R V with hWdef
  have hw : Differentiable ℂ fun k : ℂ => pwlReduced ℓ W (k ^ 2) r :=
    (pwlReduced_differentiable (ℓ := ℓ) hW hM r).fun_comp (differentiable_pow 2)
  have hp : Differentiable ℂ fun k : ℂ => pwlReducedDeriv ℓ W (k ^ 2) r :=
    (pwlReducedDeriv_differentiable (ℓ := ℓ) hW hM r).fun_comp (differentiable_pow 2)
  have hwc : Continuous fun p : ℂ × ℝ => pwlReduced ℓ W (p.1 ^ 2) p.2 :=
    (pwlReduced_continuous (ℓ := ℓ) hW hM).comp₂ (continuous_fst.pow 2) continuous_snd
  have hpc : Continuous fun p : ℂ × ℝ => pwlReducedDeriv ℓ W (p.1 ^ 2) p.2 :=
    (pwlReducedDeriv_continuous (ℓ := ℓ) hW hM).comp₂ (continuous_fst.pow 2) continuous_snd
  refine ⟨(differentiable_const _).mul hw, ((differentiable_const _).mul hw).add
    ((differentiable_const _).mul hp), ((continuous_ofReal.comp continuous_snd).pow _).mul hwc,
    ((continuous_const.mul ((continuous_ofReal.comp continuous_snd).pow _)).mul hwc).add
      (((continuous_ofReal.comp continuous_snd).pow _).mul hpc)⟩

/-! ### The Riccati–Hankel coefficients -/

/-- `a_j(ℓ + ½)` is a positive real number. -/
private lemma rhCoeff_eq_real (ℓ j : ℕ) :
    rhCoeff ℓ j = (((ℓ + j).factorial / (2 ^ j * j.factorial * (ℓ - j).factorial) : ℝ) : ℂ) := by
  unfold rhCoeff; push_cast; rfl

private lemma rhCoeff_real_pos (ℓ j : ℕ) :
    0 < ((ℓ + j).factorial / (2 ^ j * j.factorial * (ℓ - j).factorial) : ℝ) := by
  have := Nat.factorial_pos (ℓ + j)
  have := Nat.factorial_pos j
  have := Nat.factorial_pos (ℓ - j)
  positivity

private lemma rhCoeff_conj (ℓ j : ℕ) : conj (rhCoeff ℓ j) = rhCoeff ℓ j := by
  rw [rhCoeff_eq_real, conj_ofReal]

private lemma rhCoeff_ne_zero (ℓ j : ℕ) : rhCoeff ℓ j ≠ 0 := by
  rw [rhCoeff_eq_real]; exact ofReal_ne_zero.mpr (rhCoeff_real_pos ℓ j).ne'

private lemma rhCoeff_zero (ℓ : ℕ) : rhCoeff ℓ 0 = 1 := by
  unfold rhCoeff
  have : (ℓ.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ℓ
  simp [this]

/-- The recursion `2(i+1) a_{i+1} = (ℓ - i)(ℓ + i + 1) a_i` (DLMF 10.49.1). -/
private lemma rhCoeff_succ {ℓ i : ℕ} (hi : i + 1 ≤ ℓ) :
    2 * ((i : ℂ) + 1) * rhCoeff ℓ (i + 1) =
      ((ℓ : ℂ) - i) * ((ℓ : ℂ) + i + 1) * rhCoeff ℓ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have e1 : i + 1 + d - (i + 1) = d := by omega
  have e2 : i + 1 + d - i = d + 1 := by omega
  unfold rhCoeff
  rw [e1, e2, show i + 1 + d + (i + 1) = (i + 1 + d + i) + 1 by omega,
    Nat.factorial_succ (i + 1 + d + i), Nat.factorial_succ i, Nat.factorial_succ d]
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  push_cast
  field_simp
  ring

private lemma rhCoeff_last (n : ℕ) : rhCoeff (n + 1) n = rhCoeff (n + 1) (n + 1) := by
  have h := rhCoeff_succ (ℓ := n + 1) (i := n) le_rfl
  have hn : (2 * ((n : ℂ) + 1)) ≠ 0 := by
    have : (2 * ((n : ℂ) + 1)) = ((2 * (n + 1) : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  push_cast at h
  apply mul_left_cancel₀ hn
  linear_combination -h

private lemma rhCoeff_last_two (n : ℕ) :
    (2 * (n : ℂ) + 3) * rhCoeff (n + 2) n = ((n : ℂ) + 1) * rhCoeff (n + 2) (n + 2) := by
  have h := rhCoeff_succ (ℓ := n + 2) (i := n) (by omega)
  have h' : rhCoeff (n + 2) (n + 1) = rhCoeff (n + 2) (n + 2) := rhCoeff_last (n + 1)
  rw [h'] at h
  push_cast at h
  linear_combination (-1 / 2 : ℂ) * h

/-! ### The exterior solution -/

private lemma pwl_hasDerivAt_inv_pow (j : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => ((x : ℂ)⁻¹) ^ j) (-(j : ℂ) * ((r : ℂ)⁻¹) ^ (j + 1)) r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have h := ((hasDerivAt_inv hr').pow j).comp_ofReal
  refine h.congr_deriv ?_
  rcases j with _ | j
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    rw [show ((r : ℂ) ^ 2)⁻¹ = ((r : ℂ)⁻¹) ^ 2 by rw [inv_pow]]
    ring

/-- The polynomial identity behind the Riccati–Hankel equation. -/
private lemma rh_sum_identity (ℓ : ℕ) (k x : ℂ) :
    ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
        ((((j : ℂ) * (j + 1)) - ℓ * (ℓ + 1)) * x ^ (j + 2)) =
      ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
        (2 * I * k * j * x ^ (j + 1)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_self]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j + 1 ≤ ℓ := Finset.mem_range.mp hj
  have hrec := rhCoeff_succ hjl
  have hk : k ^ (ℓ - j) = k * k ^ (ℓ - (j + 1)) := by
    rw [← pow_succ']; congr 1; omega
  rw [hk]
  push_cast
  rw [pow_succ I j]
  linear_combination (I ^ j * k * k ^ (ℓ - (j + 1)) * x ^ (j + 2)) * hrec +
    (-(2 * I ^ j * k * k ^ (ℓ - (j + 1)) * x ^ (j + 2) * rhCoeff ℓ (j + 1) * ((j : ℂ) + 1))) * I_sq

/-- **QA-07.9 · The Riccati–Hankel exterior solution.** For `r ≠ 0`,
`f_ℓ(k, r) = e^{ikr} ∑_{j=0}^{ℓ} i^j a_j(ℓ + ½) k^{ℓ-j} r^{-j}` solves the free `ℓ`-wave equation
`f_ℓ'' = (ℓ(ℓ+1)/r² - k²) f_ℓ`, with `riccatiHankelDeriv` its derivative. -/
theorem riccatiHankel_ode (ℓ : ℕ) (k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (riccatiHankel ℓ k) (riccatiHankelDeriv ℓ k r) r ∧
      HasDerivAt (riccatiHankelDeriv ℓ k)
        (((ℓ * (ℓ + 1) : ℂ) / (r : ℂ) ^ 2 - k ^ 2) * riccatiHankel ℓ k r) r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hX : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have hE : HasDerivAt (fun x : ℝ => exp (I * k * x)) (exp (I * k * r) * (I * k * 1)) r :=
    (hX.const_mul (I * k)).cexp
  set c : ℕ → ℂ := fun j => I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) with hc
  have hq : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (ℓ + 1), c j * ((x : ℂ)⁻¹) ^ j)
      (∑ j ∈ Finset.range (ℓ + 1), c j * (-(j : ℂ) * ((r : ℂ)⁻¹) ^ (j + 1))) r :=
    HasDerivAt.fun_sum fun j _ => (pwl_hasDerivAt_inv_pow j hr).const_mul (c j)
  have hq' : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (ℓ + 1),
        c j * (I * k * ((x : ℂ)⁻¹) ^ j - j * ((x : ℂ)⁻¹) ^ (j + 1)))
      (∑ j ∈ Finset.range (ℓ + 1), c j * (I * k * (-(j : ℂ) * ((r : ℂ)⁻¹) ^ (j + 1)) -
        j * (-((j + 1 : ℕ) : ℂ) * ((r : ℂ)⁻¹) ^ (j + 1 + 1)))) r :=
    HasDerivAt.fun_sum fun j _ => (((pwl_hasDerivAt_inv_pow j hr).const_mul (I * k)).sub
      ((pwl_hasDerivAt_inv_pow (j + 1) hr).const_mul (j : ℂ))).const_mul (c j)
  have hid := rh_sum_identity ℓ k ((r : ℂ)⁻¹)
  constructor
  · refine (hE.mul hq).congr_deriv ?_
    simp only [riccatiHankelDeriv, hc, mul_one]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine (hE.mul hq').congr_deriv ?_
    simp only [riccatiHankel, hc, mul_one]
    have hx2 : ((ℓ * (ℓ + 1) : ℂ) / (r : ℂ) ^ 2) = (ℓ * (ℓ + 1) : ℂ) * ((r : ℂ)⁻¹) ^ 2 := by
      field_simp
    rw [hx2, ← sub_eq_zero]
    calc _ = exp (I * k * r) * ((∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
            ((((j : ℂ) * (j + 1)) - ℓ * (ℓ + 1)) * ((r : ℂ)⁻¹) ^ (j + 2))) -
          ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
            (2 * I * k * j * ((r : ℂ)⁻¹) ^ (j + 1))) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          generalize I ^ j = Ij
          ring_nf
          simp only [I_sq]
          ring
      _ = 0 := by rw [hid, sub_self, mul_zero]

private lemma riccatiHankel_differentiable (ℓ : ℕ) (R : ℝ) :
    Differentiable ℂ (fun k => riccatiHankel ℓ k R) ∧
      Differentiable ℂ (fun k => riccatiHankelDeriv ℓ k R) := by
  unfold riccatiHankel riccatiHankelDeriv
  constructor
  · exact (by fun_prop : Differentiable ℂ fun k : ℂ => exp (I * k * R)).mul
      (Differentiable.fun_sum fun j _ => by fun_prop)
  · exact (by fun_prop : Differentiable ℂ fun k : ℂ => exp (I * k * R)).mul
      (Differentiable.fun_sum fun j _ => by fun_prop)

/-- Reflection of the exterior solution: `f_ℓ(-k̄, r) = (-1)^ℓ conj f_ℓ(k, r)`. -/
private lemma riccatiHankel_conj (ℓ : ℕ) (k : ℂ) (r : ℝ) :
    riccatiHankel ℓ (-conj k) r = (-1) ^ ℓ * conj (riccatiHankel ℓ k r) ∧
      riccatiHankelDeriv ℓ (-conj k) r = (-1) ^ ℓ * conj (riccatiHankelDeriv ℓ k r) := by
  have he : exp (I * -(conj k) * r) = conj (exp (I * k * r)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, conj_I, conj_ofReal]
    ring
  have hsg : ∀ j ∈ Finset.range (ℓ + 1), (-1 : ℂ) ^ (ℓ - j) = (-1) ^ ℓ * (-1) ^ j := by
    intro j hj
    have hjl : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjl
    rw [show j + d - j = d by omega, pow_add]
    have : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (-(-1 : ℂ) ^ d) * this
  unfold riccatiHankel riccatiHankelDeriv
  simp only [map_mul, map_sum, map_pow, map_sub, map_natCast, conj_I, conj_ofReal, map_inv₀,
    rhCoeff_conj, he]
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [neg_pow (conj k), neg_pow I, hsg j hj]
    ring
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [neg_pow (conj k), neg_pow I, hsg j hj]
    ring

/-- Values at threshold: `f_ℓ(0, r) = i^ℓ a_ℓ r^{-ℓ}`, `f_ℓ'(0, r) = -ℓ i^ℓ a_ℓ r^{-ℓ-1}`. -/
private lemma riccatiHankel_at_zero (ℓ : ℕ) (r : ℝ) :
    riccatiHankel ℓ 0 r = I ^ ℓ * rhCoeff ℓ ℓ * ((r : ℂ)⁻¹) ^ ℓ ∧
      riccatiHankelDeriv ℓ 0 r = -(ℓ : ℂ) * (I ^ ℓ * rhCoeff ℓ ℓ * ((r : ℂ)⁻¹) ^ (ℓ + 1)) := by
  unfold riccatiHankel riccatiHankelDeriv
  simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul]
  constructor
  · rw [Finset.sum_eq_single ℓ]
    · simp
    · intro j hj hjl
      have : ℓ - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow this]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) h
  · rw [Finset.sum_eq_single ℓ]
    · simp; ring
    · intro j hj hjl
      have : ℓ - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow this]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) h

/-- The Wronskian of the two exterior solutions, as an exact polynomial in `x = 1/r`. -/
private noncomputable def rhWPoly (ℓ : ℕ) (k x : ℂ) : ℂ :=
  (∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * (-k) ^ (ℓ - j) * x ^ j) *
      (∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
        (I * k * x ^ j - j * x ^ (j + 1))) -
    (∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * (-k) ^ (ℓ - j) *
        (I * (-k) * x ^ j - j * x ^ (j + 1))) *
      (∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) * x ^ j)

private lemma rh_wronskian_eq_poly (ℓ : ℕ) (k : ℂ) (r : ℝ) :
    riccatiHankel ℓ (-k) r * riccatiHankelDeriv ℓ k r -
        riccatiHankelDeriv ℓ (-k) r * riccatiHankel ℓ k r = rhWPoly ℓ k ((r : ℂ)⁻¹) := by
  have he : exp (I * (-k) * r) * exp (I * k * r) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h2 : riccatiHankel ℓ (-k) r * riccatiHankelDeriv ℓ k r -
      riccatiHankelDeriv ℓ (-k) r * riccatiHankel ℓ k r =
      (exp (I * (-k) * r) * exp (I * k * r)) * rhWPoly ℓ k ((r : ℂ)⁻¹) := by
    unfold riccatiHankel riccatiHankelDeriv rhWPoly; ring
  rw [h2, he, one_mul]

/-- **The exterior Wronskian.** `W(f_ℓ(-k), f_ℓ(k)) = 2i(-1)^ℓ k^{2ℓ+1}` for `r > 0`. -/
private lemma riccatiHankel_wronskian (ℓ : ℕ) (k : ℂ) {r : ℝ} (hr : 0 < r) :
    riccatiHankel ℓ (-k) r * riccatiHankelDeriv ℓ k r -
        riccatiHankelDeriv ℓ (-k) r * riccatiHankel ℓ k r = 2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1) := by
  set Wf : ℝ → ℂ := fun s => riccatiHankel ℓ (-k) s * riccatiHankelDeriv ℓ k s -
    riccatiHankelDeriv ℓ (-k) s * riccatiHankel ℓ k s with hWf
  -- `Wf` is constant on `(0, ∞)`
  have hconst : ∀ s, r ≤ s → Wf s = Wf r := by
    intro s hs
    have hd : ∀ x ∈ uIcc r s, HasDerivAt Wf 0 x := by
      intro x hx
      rw [uIcc_of_le hs] at hx
      have hx0 : x ≠ 0 := (hr.trans_le hx.1).ne'
      obtain ⟨a1, a2⟩ := riccatiHankel_ode ℓ (-k) hx0
      obtain ⟨b1, b2⟩ := riccatiHankel_ode ℓ k hx0
      refine ((a1.mul b2).sub (a2.mul b1)).congr_deriv ?_
      ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hpoly : Continuous (rhWPoly ℓ k) := by unfold rhWPoly; fun_prop
  have hlim : Tendsto Wf atTop (𝓝 (rhWPoly ℓ k 0)) := by
    have h1 : Tendsto (fun s : ℝ => ((s : ℂ)⁻¹)) atTop (𝓝 0) := by
      have := (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      rw [ofReal_zero] at this
      exact this.congr fun s => by simp
    refine ((hpoly.tendsto 0).comp h1).congr fun s => ?_
    simp only [Function.comp_apply, hWf]
    exact (rh_wronskian_eq_poly ℓ k s).symm
  have hlim2 : Tendsto Wf atTop (𝓝 (Wf r)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨r, fun s hs => (hconst s hs).symm⟩)
  have := tendsto_nhds_unique hlim2 hlim
  simp only [hWf] at this
  rw [this]
  unfold rhWPoly
  simp only [Finset.sum_range_succ', pow_zero, zero_pow (Nat.succ_ne_zero _), mul_zero,
    Finset.sum_const_zero, zero_add, rhCoeff_zero, Nat.sub_zero, sub_zero,
    mul_one, one_mul]
  rw [neg_pow, show 2 * ℓ + 1 = ℓ + ℓ + 1 by ring, pow_succ, pow_add]
  ring

/-! ### Threshold expansion of the exterior solution -/

/-- Coefficient of `k^m` in `e^{-ikR} f_ℓ(k, R)`, up to the factor `k^m`. -/
private noncomputable def rhAlpha (ℓ : ℕ) (R : ℝ) (m : ℕ) : ℂ :=
  I ^ (ℓ - m) * rhCoeff ℓ (ℓ - m) * ((R : ℂ)⁻¹) ^ (ℓ - m)

/-- `R f_ℓ'(k, R) + ℓ f_ℓ(k, R)`, reindexed by the power of `k`. -/
private lemma rh_edge_combination (ℓ : ℕ) {R : ℝ} (hR : 0 < R) (k : ℂ) :
    (R : ℂ) * riccatiHankelDeriv ℓ k R + ℓ * riccatiHankel ℓ k R =
      exp (I * k * R) * ∑ m ∈ Finset.range (ℓ + 1), rhAlpha ℓ R m * k ^ m * (I * k * R + m) := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hRx : (R : ℂ) * (R : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hR'
  have h1 : (R : ℂ) * riccatiHankelDeriv ℓ k R + ℓ * riccatiHankel ℓ k R =
      exp (I * k * R) * ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
        ((R : ℂ)⁻¹) ^ j * (I * k * R + ℓ - j) := by
    unfold riccatiHankel riccatiHankelDeriv
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]
    linear_combination (-(exp (I * k * R)) * I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) * j *
      ((R : ℂ)⁻¹) ^ j) * hRx
  have h2 : ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
        ((R : ℂ)⁻¹) ^ j * (I * k * R + ℓ - j) =
      ∑ m ∈ Finset.range (ℓ + 1), rhAlpha ℓ R m * k ^ m * (I * k * R + m) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hml : m ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have e1 : ℓ + 1 - 1 - m = ℓ - m := by omega
    have e2 : ℓ - (ℓ - m) = m := by omega
    have e3 : ((ℓ - m : ℕ) : ℂ) = (ℓ : ℂ) - m := Nat.cast_sub hml
    rw [e1, e2, e3, rhAlpha]
    ring
  rw [h1, h2]

private lemma rhAlpha_zero (n : ℕ) (R : ℝ) :
    rhAlpha (n + 1) R 0 = I ^ (n + 1) * rhCoeff (n + 1) (n + 1) * ((R : ℂ)⁻¹) ^ (n + 1) := by
  simp [rhAlpha]

private lemma rhAlpha_one (n : ℕ) (R : ℝ) :
    rhAlpha (n + 1) R 1 = I ^ n * rhCoeff (n + 1) (n + 1) * ((R : ℂ)⁻¹) ^ n := by
  rw [rhAlpha, show n + 1 - 1 = n by omega, rhCoeff_last]

private lemma rhAlpha_two (n : ℕ) (R : ℝ) :
    rhAlpha (n + 2) R 2 = I ^ n * rhCoeff (n + 2) n * ((R : ℂ)⁻¹) ^ n := by
  rw [rhAlpha, show n + 2 - 2 = n by omega]

/-- Threshold expansion: `(R f_ℓ'(k, R) + ℓ f_ℓ(k, R)) / k² → R² f_ℓ(0, R) / (2ℓ - 1)` for
`ℓ = n + 1 ≥ 1`. -/
private lemma rh_threshold_tendsto (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k : ℂ => ((R : ℂ) * riccatiHankelDeriv (n + 1) k R +
        ((n + 1 : ℕ) : ℂ) * riccatiHankel (n + 1) k R) / k ^ 2) (𝓝[≠] 0)
      (𝓝 ((R : ℂ) ^ 2 * (I ^ (n + 1) * rhCoeff (n + 1) (n + 1) * ((R : ℂ)⁻¹) ^ (n + 1)) /
        (2 * (n : ℂ) + 1))) := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hRx : (R : ℂ) * (R : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hR'
  have hα10 : rhAlpha (n + 1) R 1 + I * R * rhAlpha (n + 1) R 0 = 0 := by
    rw [rhAlpha_zero, rhAlpha_one, pow_succ, pow_succ]
    linear_combination (I ^ n * rhCoeff (n + 1) (n + 1) * ((R : ℂ)⁻¹) ^ n * I ^ 2) * hRx +
      (I ^ n * rhCoeff (n + 1) (n + 1) * ((R : ℂ)⁻¹) ^ n) * I_sq
  set T : ℂ → ℂ := fun k => (∑ m ∈ Finset.range n,
    rhAlpha (n + 1) R (m + 1 + 1) * k ^ m * (I * k * R + ((m + 1 + 1 : ℕ) : ℂ))) +
      I * R * rhAlpha (n + 1) R 1 with hT
  have hTc : Continuous T := by
    simp only [hT]
    fun_prop
  have hEq : ∀ k : ℂ, k ≠ 0 → ((R : ℂ) * riccatiHankelDeriv (n + 1) k R +
      ((n + 1 : ℕ) : ℂ) * riccatiHankel (n + 1) k R) / k ^ 2 = exp (I * k * R) * T k := by
    intro k hk
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
    rw [div_eq_iff hk2, rh_edge_combination (n + 1) hR k, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [hT, zero_add, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, add_zero, mul_one]
    have hsum : ∑ i ∈ Finset.range n, rhAlpha (n + 1) R (i + 1 + 1) * k ^ (i + 1 + 1) *
        (I * k * R + ((i + 1 + 1 : ℕ) : ℂ)) =
        (∑ i ∈ Finset.range n, rhAlpha (n + 1) R (i + 1 + 1) * k ^ i *
          (I * k * R + ((i + 1 + 1 : ℕ) : ℂ))) * k ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    linear_combination (exp (I * k * R) * k) * hα10
  have hlim : Tendsto (fun k : ℂ => exp (I * k * R) * T k) (𝓝[≠] 0) (𝓝 (1 * T 0)) := by
    have hc : Continuous fun k : ℂ => exp (I * k * R) * T k := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, Complex.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine (hlim.congr' (eventually_nhdsWithin_of_forall fun k hk => (hEq k hk).symm)).trans_eq ?_
  have hn : (2 * (n : ℂ) + 1) ≠ 0 := by
    have : (2 * (n : ℂ) + 1) = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  congr 1
  rw [one_mul, ← rhAlpha_zero, eq_div_iff hn]
  rcases n with _ | n
  · simp only [hT, Finset.range_zero, Finset.sum_empty, zero_add]
    have : rhAlpha (0 + 1) R 1 = -(I * R * rhAlpha (0 + 1) R 0) := by linear_combination hα10
    rw [this]
    push_cast
    linear_combination (-(R : ℂ) ^ 2 * rhAlpha (0 + 1) R 0) * I_sq
  · simp only [hT]
    rw [Finset.sum_range_succ']
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add, pow_zero, mul_one]
    have h2 : rhAlpha (n + 1 + 1) R (0 + 1 + 1) = I ^ n * rhCoeff (n + 2) n * ((R : ℂ)⁻¹) ^ n :=
      rhAlpha_two n R
    have h1 : rhAlpha (n + 1 + 1) R 1 =
        I ^ (n + 1) * rhCoeff (n + 2) (n + 2) * ((R : ℂ)⁻¹) ^ (n + 1) := rhAlpha_one (n + 1) R
    have h0 : rhAlpha (n + 1 + 1) R 0 =
        I ^ (n + 2) * rhCoeff (n + 2) (n + 2) * ((R : ℂ)⁻¹) ^ (n + 2) := rhAlpha_zero (n + 1) R
    have hrel := rhCoeff_last_two n
    rw [h2, h1, h0]
    generalize rhCoeff (n + 2) (n + 2) = A at hrel ⊢
    generalize rhCoeff (n + 2) n = B at hrel ⊢
    generalize (R : ℂ)⁻¹ = x at hRx ⊢
    rw [pow_succ I (n + 1), pow_succ I n, pow_succ x (n + 1), pow_succ x n]
    generalize I ^ n = J
    generalize x ^ n = X
    push_cast
    have hIx : I * I = -1 := by rw [← sq, I_sq]
    linear_combination (2 * J * X) * hrel +
      (-(J * A * X) * (2 * (n : ℂ) + 2 - (R : ℂ) * x)) * hRx +
      (J * A * X * ((2 * (n : ℂ) + 3) * (R : ℂ) * x - (R : ℂ) ^ 2 * x ^ 2)) * hIx

/-! ### The Jost function -/

private lemma pwl_N_ne (ℓ : ℕ) : ((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pwl_two_l_ne (ℓ := ℓ)) (rhCoeff_ne_zero ℓ ℓ)) (pow_ne_zero _ I_ne_zero)

/-- **QA-07.10 · The `ℓ`-wave Jost function is entire.** For `R > 0` and `V` continuous on
`[0, R]`, `F_ℓ` is entire. -/
theorem jostFunctionL_differentiable (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) : Differentiable ℂ (jostFunctionL ℓ R V) := by
  obtain ⟨hφ, hφ', -, -⟩ := regularSolutionL_differentiable ℓ R V hR.le hV R
  obtain ⟨hf, hf'⟩ := riccatiHankel_differentiable ℓ R
  unfold jostFunctionL
  exact ((hφ.mul hf').sub (hφ'.mul hf)).div_const _

/-- **QA-07.11 · Reflection symmetry.** For `R > 0` and a real potential on `[0, R]`,
`F_ℓ(-k̄) = conj F_ℓ(k)`; on the real axis `F_ℓ(-k) = conj F_ℓ(k)`. -/
theorem jostFunctionL_conj (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ) :
    jostFunctionL ℓ R V (-conj k) = conj (jostFunctionL ℓ R V k) := by
  have hRW := pwl_clamped_conj hR.le hReal
  have hk2 : (-(conj k)) ^ 2 = conj (k ^ 2) := by rw [neg_sq, map_pow]
  have hφ : regularSolutionL ℓ R V (-conj k) R = conj (regularSolutionL ℓ R V k R) := by
    unfold regularSolutionL
    rw [hk2, pwlReduced_conj (ℓ := ℓ) hRW]
    simp
  have hφ' : regularSolutionLDeriv ℓ R V (-conj k) R =
      conj (regularSolutionLDeriv ℓ R V k R) := by
    unfold regularSolutionLDeriv
    rw [hk2, pwlReduced_conj (ℓ := ℓ) hRW, pwlReducedDeriv_conj (ℓ := ℓ) hRW]
    simp only [map_add, map_mul, map_natCast, map_one, map_pow, conj_ofReal]
  obtain ⟨hf, hf'⟩ := riccatiHankel_conj ℓ k R
  have hsq : ((-1 : ℂ) ^ ℓ) * ((-1) ^ ℓ) = 1 := by rw [← mul_pow]; simp
  set N : ℂ := (2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ with hNdef
  have hN0 : N ≠ 0 := pwl_N_ne ℓ
  have hN : conj N = (-1) ^ ℓ * N := by
    simp only [hNdef, map_mul, map_add, map_natCast, map_ofNat, map_one, rhCoeff_conj, map_pow,
      conj_I]
    rw [neg_pow]; ring
  unfold jostFunctionL
  rw [← hNdef, hφ, hφ', hf, hf', map_div₀, hN, map_sub, map_mul, map_mul]
  rw [div_eq_div_iff hN0 (mul_ne_zero (pow_ne_zero _ (by norm_num)) hN0)]
  linear_combination (N * (conj (regularSolutionL ℓ R V k R) * conj (riccatiHankelDeriv ℓ k R) -
    conj (regularSolutionLDeriv ℓ R V k R) * conj (riccatiHankel ℓ k R))) * hsq

private lemma pwl_jost_at_zero (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R) :
    jostFunctionL ℓ R V 0 = -(((R : ℂ)⁻¹) ^ (ℓ + 1) *
      (ℓ * regularSolutionL ℓ R V 0 R + R * regularSolutionLDeriv ℓ R V 0 R)) / (2 * ℓ + 1) := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  obtain ⟨h0, h0'⟩ := riccatiHankel_at_zero ℓ R
  have hc : rhCoeff ℓ ℓ ≠ 0 := rhCoeff_ne_zero ℓ ℓ
  have hI : I ^ ℓ ≠ 0 := pow_ne_zero _ I_ne_zero
  have hl := pwl_two_l_ne (ℓ := ℓ)
  have hRx : (R : ℂ) * (R : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hR'
  unfold jostFunctionL
  rw [h0, h0', div_eq_div_iff (pwl_N_ne ℓ) hl]
  linear_combination ((2 * (ℓ : ℂ) + 1) * (I ^ ℓ * rhCoeff ℓ ℓ) * regularSolutionLDeriv ℓ R V 0 R *
    ((R : ℂ)⁻¹) ^ ℓ) * hRx

private lemma pwl_threshold_algebra (a P P' J e e' e₀ k R l : ℂ) (hk : k ≠ 0) (hR : R ≠ 0)
    (ha : a ≠ 0) (hWr : a * P' - (-l * a / R) * P = (0 - k ^ 2) * J) :
    (P * e' - P' * e) / k ^ 2 = a / R * ((R * e' + l * e) / k ^ 2) + e₀ * J / a +
      ((P - a) / k ^ 2 * (e' - (-l / R * e₀)) - (P' - (-l * a / R)) / k ^ 2 * (e - e₀)) := by
  have hJ : J = -(a * (P' + l * P / R)) / k ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hk)]
    linear_combination hWr
  subst hJ
  field_simp
  ring

private lemma pwl_J_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E₀ : ℂ) (R : ℝ) :
    Continuous fun E : ℂ => ∫ x in (0 : ℝ)..R, pwlPhi ℓ W E₀ x * pwlPhi ℓ W E x := by
  have hφ := pwlPhi_continuous (ℓ := ℓ) hW hWb
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (E : ℂ) (x : ℝ) => pwlPhi ℓ W E₀ x * pwlPhi ℓ W E x)
    ((hφ.comp (continuous_const.prodMk continuous_snd)).mul hφ) 0 R

private lemma pwl_slope_sq_tendsto {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Tendsto (fun k : ℂ => (g (k ^ 2) - g ((0 : ℂ) ^ 2)) / k ^ 2) (𝓝[≠] 0)
      (𝓝 (deriv g ((0 : ℂ) ^ 2))) := by
  have hsq : Tendsto (fun k : ℂ => k ^ 2) (𝓝[≠] 0) (𝓝[≠] ((0 : ℂ) ^ 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun k hk => ?_⟩
    · exact ((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds
    · have hk' : k ≠ 0 := hk
      show k ^ 2 ≠ (0 : ℂ) ^ 2
      rw [zero_pow two_ne_zero]
      exact pow_ne_zero 2 hk'
  have h := (hg ((0 : ℂ) ^ 2)).hasDerivAt.tendsto_slope.comp hsq
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, slope_def_field, show k ^ 2 - (0 : ℂ) ^ 2 = k ^ 2 by ring]

/-- **Threshold behaviour of the `ℓ`-wave Jost function (`ℓ ≥ 1`).** For `R > 0` and a
real potential continuous on `[0, R]`: `F_ℓ(0) = 0` exactly when the zero-energy regular solution
matches the decaying exterior solution `c r^{-ℓ}` at `R` (`ℓ φ(R) + R φ'(R) = 0`); and then `F_ℓ`
has a zero of order exactly two at `k = 0`: `F_ℓ = k² G` with `G` entire and `G(0) ≠ 0`. -/
theorem jostFunctionL_threshold (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    (jostFunctionL ℓ R V 0 = 0 ↔
        ℓ * regularSolutionL ℓ R V 0 R + R * regularSolutionLDeriv ℓ R V 0 R = 0) ∧
      (jostFunctionL ℓ R V 0 = 0 → ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        (∀ k, jostFunctionL ℓ R V k = k ^ 2 * G k) ∧ G 0 ≠ 0) := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hl := pwl_two_l_ne (ℓ := ℓ)
  have hiff : jostFunctionL ℓ R V 0 = 0 ↔
      ℓ * regularSolutionL ℓ R V 0 R + R * regularSolutionLDeriv ℓ R V 0 R = 0 := by
    rw [pwl_jost_at_zero ℓ R V hR, div_eq_zero_iff, neg_eq_zero, or_iff_left hl,
      mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hR'))]
  refine ⟨hiff, fun hF0 => ?_⟩
  have hrel := hiff.mp hF0
  obtain ⟨M, hM⟩ := pwl_clamped_bounded hR.le hV
  have hW := pwl_clamped_continuous hR.le hV
  have hRW := pwl_clamped_conj hR.le hReal
  set W := clampedPotential R V with hWdef
  set a := regularSolutionL ℓ R V 0 R with ha_def
  set b := regularSolutionLDeriv ℓ R V 0 R with hb_def
  have hb : b = -ℓ * a / R := by
    field_simp; linear_combination hrel
  have hE0 : conj ((0 : ℂ) ^ 2) = (0 : ℂ) ^ 2 := by simp
  have ha : a ≠ 0 := by
    intro ha0
    have hb0 : b = 0 := by rw [hb, ha0]; ring
    exact pwl_edge_ne_zero (ℓ := ℓ) hW hM hRW hE0 hR ⟨ha0, hb0⟩
  -- exterior values at threshold
  obtain ⟨hf0, hf0'⟩ := riccatiHankel_at_zero ℓ R
  have he₀' : riccatiHankelDeriv ℓ 0 R = -ℓ / R * riccatiHankel ℓ 0 R := by
    rw [hf0', hf0, div_eq_mul_inv]; ring
  have he₀ne : riccatiHankel ℓ 0 R ≠ 0 := by
    rw [hf0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ I_ne_zero) (rhCoeff_ne_zero ℓ ℓ))
      (pow_ne_zero _ (inv_ne_zero hR'))
  set e₀ := riccatiHankel ℓ 0 R with he₀
  set N : ℂ := (2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ with hNdef
  have hN0 : N ≠ 0 := pwl_N_ne ℓ
  set J : ℂ → ℂ := fun E => ∫ x in (0 : ℝ)..R, pwlPhi ℓ W ((0 : ℂ) ^ 2) x * pwlPhi ℓ W E x
    with hJdef
  -- the exact quotient
  have hquot : ∀ k : ℂ, k ≠ 0 → jostFunctionL ℓ R V k / k ^ 2 =
      (a / R * (((R : ℂ) * riccatiHankelDeriv ℓ k R + ℓ * riccatiHankel ℓ k R) / k ^ 2) +
        e₀ * J (k ^ 2) / a +
        ((regularSolutionL ℓ R V k R - a) / k ^ 2 * (riccatiHankelDeriv ℓ k R - (-ℓ / R * e₀)) -
          (regularSolutionLDeriv ℓ R V k R - b) / k ^ 2 *
            (riccatiHankel ℓ k R - e₀))) / N := by
    intro k hk
    have hw := pwl_wronskian (ℓ := ℓ) hW hM ((0 : ℂ) ^ 2) (k ^ 2) hR.le
    have hw' : a * regularSolutionLDeriv ℓ R V k R - (-ℓ * a / R) * regularSolutionL ℓ R V k R =
        (0 - k ^ 2) * J (k ^ 2) := by
      rw [← hb, show (0 : ℂ) - k ^ 2 = (0 : ℂ) ^ 2 - k ^ 2 by ring]
      exact hw
    have halg := pwl_threshold_algebra a (regularSolutionL ℓ R V k R)
      (regularSolutionLDeriv ℓ R V k R) (J (k ^ 2)) (riccatiHankel ℓ k R)
      (riccatiHankelDeriv ℓ k R) e₀ k R ℓ hk hR' ha hw'
    rw [← hb] at halg
    rw [← halg]
    unfold jostFunctionL
    rw [← hNdef]
    ring
  -- the limit of the quotient
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  have hJc : Continuous J := pwl_J_continuous (ℓ := n + 1) hW hM ((0 : ℂ) ^ 2) R
  have t1 : Tendsto (fun k : ℂ => J (k ^ 2)) (𝓝[≠] 0) (𝓝 (J ((0 : ℂ) ^ 2))) :=
    ((hJc.comp (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 := rh_threshold_tendsto n hR
  obtain ⟨hφd, hφd', -, -⟩ := regularSolutionL_differentiable (n + 1) R V hR.le hV R
  have hPd : Differentiable ℂ fun E : ℂ => (R : ℂ) ^ (n + 1 + 1) * pwlReduced (n + 1) W E R :=
    (differentiable_const _).mul (pwlReduced_differentiable (ℓ := n + 1) hW hM R)
  have hP'd : Differentiable ℂ fun E : ℂ => ((n + 1 : ℕ) + 1 : ℂ) * (R : ℂ) ^ (n + 1) *
      pwlReduced (n + 1) W E R + (R : ℂ) ^ (n + 1 + 1) * pwlReducedDeriv (n + 1) W E R :=
    ((differentiable_const _).mul (pwlReduced_differentiable (ℓ := n + 1) hW hM R)).add
      ((differentiable_const _).mul (pwlReducedDeriv_differentiable (ℓ := n + 1) hW hM R))
  have t3 := pwl_slope_sq_tendsto hPd
  have t4 := pwl_slope_sq_tendsto hP'd
  obtain ⟨hfd, hfd'⟩ := riccatiHankel_differentiable (n + 1) R
  have t5 : Tendsto (fun k : ℂ => riccatiHankelDeriv (n + 1) k R - (-((n + 1 : ℕ) : ℂ) / R * e₀))
      (𝓝[≠] 0) (𝓝 0) := by
    have := (hfd'.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [he₀'] at this
    simpa using this.sub_const (-((n + 1 : ℕ) : ℂ) / R * e₀)
  have t6 : Tendsto (fun k : ℂ => riccatiHankel (n + 1) k R - e₀) (𝓝[≠] 0) (𝓝 0) := by
    have := ((hfd.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).sub_const e₀
    simp only [he₀, sub_self] at this ⊢
    exact this
  have htot := (((t2.const_mul (a / R)).add (t1.const_mul e₀ |>.div_const a)).add
    ((t3.mul t5).sub (t4.mul t6))).div_const N
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = (a / R * ((R : ℂ) ^ 2 * (I ^ (n + 1) * rhCoeff (n + 1) (n + 1) * ((R : ℂ)⁻¹) ^ (n + 1)) /
        (2 * (n : ℂ) + 1)) + e₀ * J ((0 : ℂ) ^ 2) / a +
      (deriv (fun E : ℂ => (R : ℂ) ^ (n + 1 + 1) * pwlReduced (n + 1) W E R) ((0 : ℂ) ^ 2) * 0 -
        deriv (fun E : ℂ => ((n + 1 : ℕ) + 1 : ℂ) * (R : ℂ) ^ (n + 1) * pwlReduced (n + 1) W E R +
          (R : ℂ) ^ (n + 1 + 1) * pwlReducedDeriv (n + 1) W E R) ((0 : ℂ) ^ 2) * 0)) / N := ⟨_, rfl⟩
  have hlim : Tendsto (fun k => jostFunctionL (n + 1) R V k / k ^ 2) (𝓝[≠] 0) (𝓝 L) := by
    rw [hL]
    refine htot.congr' (eventually_nhdsWithin_of_forall fun k hk => ?_)
    show _ = jostFunctionL (n + 1) R V k / k ^ 2
    rw [hquot k hk]
    rfl
  -- `L ≠ 0`
  have hLne : L ≠ 0 := by
    obtain ⟨j, hj, hJ0⟩ := pwl_phi_sq_pos (ℓ := n + 1) hW hM hRW hE0 hR
    have hac : conj a = a := by
      show conj ((R : ℂ) ^ (n + 1 + 1) * pwlReduced (n + 1) W ((0 : ℂ) ^ 2) R) =
        (R : ℂ) ^ (n + 1 + 1) * pwlReduced (n + 1) W ((0 : ℂ) ^ 2) R
      rw [map_mul, ← pwlReduced_conj (ℓ := n + 1) hRW, hE0]
      simp
    have ha_re := (Complex.conj_eq_iff_re.mp hac).symm
    have hJ0' : J ((0 : ℂ) ^ 2) = (j : ℂ) := hJ0
    have he₀x : I ^ (n + 1) * rhCoeff (n + 1) (n + 1) * ((R : ℂ)⁻¹) ^ (n + 1) = e₀ := by
      rw [hf0]
    rw [hL, he₀x, hJ0', mul_zero, mul_zero, sub_zero, add_zero]
    intro hL0
    have hn1 : (2 * (n : ℂ) + 1) ≠ 0 := by
      have : (2 * (n : ℂ) + 1) = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    have hkey : (j : ℂ) + R * a ^ 2 / (2 * (n : ℂ) + 1) = 0 := by
      rw [div_eq_zero_iff, or_iff_left hN0] at hL0
      have := congrArg (fun z => z * a / e₀) hL0
      simp only [zero_mul, zero_div] at this
      rw [← this]
      field_simp
      ring
    rw [ha_re] at hkey
    have hpos : (0 : ℝ) < j + R * a.re ^ 2 / (2 * n + 1) := by positivity
    have h0 : ((j + R * a.re ^ 2 / (2 * n + 1) : ℝ) : ℂ) = 0 := by
      push_cast; exact hkey
    exact hpos.ne' (by exact_mod_cast h0)
  -- the entire quotient `G = F / k²`
  have hFd := jostFunctionL_differentiable (n + 1) R V hR hV
  have hF' : HasDerivAt (jostFunctionL (n + 1) R V) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hk : Tendsto (fun k : ℂ => k) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have := hk.mul hlim
    rw [zero_mul] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun k hk => ?_)
    have hk' : k ≠ 0 := hk
    rw [slope_def_field, hF0, sub_zero, sub_zero]
    field_simp
  have hd1 : Differentiable ℂ (dslope (jostFunctionL (n + 1) R V) 0) :=
    differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hFd.differentiableOn)
  have hds0 : dslope (jostFunctionL (n + 1) R V) 0 0 = 0 := by rw [dslope_same, hF'.deriv]
  have hGk : ∀ k, k ≠ 0 → dslope (dslope (jostFunctionL (n + 1) R V) 0) 0 k =
      jostFunctionL (n + 1) R V k / k ^ 2 := by
    intro k hk
    rw [dslope_of_ne _ hk, slope_def_field, hds0, dslope_of_ne _ hk, slope_def_field, hF0]
    field_simp
    ring
  set G := dslope (dslope (jostFunctionL (n + 1) R V) 0) 0 with hGdef
  have hG : Differentiable ℂ G :=
    differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hd1.differentiableOn)
  refine ⟨G, hG, fun k => ?_, ?_⟩
  · by_cases hk : k = 0
    · subst hk; simp [hF0]
    · rw [hGk k hk]; field_simp
  · have hGt : Tendsto (fun k => jostFunctionL (n + 1) R V k / k ^ 2) (𝓝[≠] 0) (𝓝 (G 0)) :=
      (hG.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun k hk => hGk k hk)
    rw [tendsto_nhds_unique hGt hlim]
    exact hLne

/-- **QA-07.12 · No zeros on the positive real axis.** For `R > 0`, a real potential continuous
on `[0, R]` and real `k > 0`, `F_ℓ(k) ≠ 0`. -/
theorem jostFunctionL_ne_zero_of_pos (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) {k : ℝ}
    (hk : 0 < k) : jostFunctionL ℓ R V k ≠ 0 := by
  obtain ⟨M, hM⟩ := pwl_clamped_bounded hR.le hV
  have hW := pwl_clamped_continuous hR.le hV
  have hRW := pwl_clamped_conj hR.le hReal
  set W := clampedPotential R V with hWdef
  have hE : conj ((k : ℂ) ^ 2) = (k : ℂ) ^ 2 := by simp
  have hφr : conj (regularSolutionL ℓ R V k R) = regularSolutionL ℓ R V k R := by
    show conj ((R : ℂ) ^ (ℓ + 1) * pwlReduced ℓ W ((k : ℂ) ^ 2) R) =
      (R : ℂ) ^ (ℓ + 1) * pwlReduced ℓ W ((k : ℂ) ^ 2) R
    rw [map_mul, ← pwlReduced_conj (ℓ := ℓ) hRW, hE]
    simp
  have hφ'r : conj (regularSolutionLDeriv ℓ R V k R) = regularSolutionLDeriv ℓ R V k R := by
    show conj ((ℓ + 1) * (R : ℂ) ^ ℓ * pwlReduced ℓ W ((k : ℂ) ^ 2) R +
        (R : ℂ) ^ (ℓ + 1) * pwlReducedDeriv ℓ W ((k : ℂ) ^ 2) R) =
      (ℓ + 1) * (R : ℂ) ^ ℓ * pwlReduced ℓ W ((k : ℂ) ^ 2) R +
        (R : ℂ) ^ (ℓ + 1) * pwlReducedDeriv ℓ W ((k : ℂ) ^ 2) R
    simp only [map_add, map_mul]
    rw [← pwlReduced_conj (ℓ := ℓ) hRW, ← pwlReducedDeriv_conj (ℓ := ℓ) hRW, hE]
    simp only [map_natCast, map_one, conj_ofReal, map_pow]
  intro hF
  have hW0 : regularSolutionL ℓ R V k R * riccatiHankelDeriv ℓ k R -
      regularSolutionLDeriv ℓ R V k R * riccatiHankel ℓ k R = 0 := by
    unfold jostFunctionL at hF
    rcases div_eq_zero_iff.mp hF with h | h
    · exact h
    · exact absurd h (pwl_N_ne ℓ)
  have hW1 : regularSolutionL ℓ R V k R * conj (riccatiHankelDeriv ℓ k R) -
      regularSolutionLDeriv ℓ R V k R * conj (riccatiHankel ℓ k R) = 0 := by
    have h := congrArg conj hW0
    rw [map_sub, map_mul, map_mul, hφr, hφ'r, map_zero] at h
    exact h
  obtain ⟨hc1, hc2⟩ := riccatiHankel_conj ℓ (k : ℂ) R
  rw [conj_ofReal] at hc1 hc2
  have hsq : ((-1 : ℂ) ^ ℓ) * ((-1) ^ ℓ) = 1 := by rw [← mul_pow]; simp
  have hWr := riccatiHankel_wronskian ℓ (k : ℂ) hR
  have hwr : riccatiHankel ℓ k R * conj (riccatiHankelDeriv ℓ k R) -
      riccatiHankelDeriv ℓ k R * conj (riccatiHankel ℓ k R) = -2 * I * (k : ℂ) ^ (2 * ℓ + 1) := by
    have e1 : conj (riccatiHankel ℓ k R) = (-1) ^ ℓ * riccatiHankel ℓ (-k) R := by
      rw [hc1, ← mul_assoc, hsq, one_mul]
    have e2 : conj (riccatiHankelDeriv ℓ k R) = (-1) ^ ℓ * riccatiHankelDeriv ℓ (-k) R := by
      rw [hc2, ← mul_assoc, hsq, one_mul]
    rw [e1, e2]
    linear_combination (-(-1 : ℂ) ^ ℓ) * hWr + (-(2 * I * (k : ℂ) ^ (2 * ℓ + 1))) * hsq
  have hne : (-2 * I * (k : ℂ) ^ (2 * ℓ + 1)) ≠ 0 := by
    have : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (pow_ne_zero _ this)
  have h1 : regularSolutionL ℓ R V k R * (-2 * I * (k : ℂ) ^ (2 * ℓ + 1)) = 0 := by
    rw [← hwr]
    linear_combination riccatiHankel ℓ k R * hW1 - conj (riccatiHankel ℓ k R) * hW0
  have h2 : regularSolutionLDeriv ℓ R V k R * (-2 * I * (k : ℂ) ^ (2 * ℓ + 1)) = 0 := by
    rw [← hwr]
    linear_combination riccatiHankelDeriv ℓ k R * hW1 - conj (riccatiHankelDeriv ℓ k R) * hW0
  exact pwl_edge_ne_zero (ℓ := ℓ) hW hM hRW hE hR
    ⟨(mul_eq_zero.mp h1).resolve_right hne, (mul_eq_zero.mp h2).resolve_right hne⟩

/-- **Levinson's theorem for `ℓ ≥ 1`, compact support, conditional form.** For
`ℓ ≥ 1`, `R > 0` and a real potential continuous on `[0, R]`, assume that `F_ℓ → -1` at infinity
in the closed upper half-plane and that its zeros in the open upper half-plane are finitely many
and simple. Then any continuous argument `θ` of `F_ℓ` on `(0, ∞)` satisfies
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F_ℓ(k) = 0}`; a zero-energy state counts as a bound state.
Entireness, reflection symmetry, absence of positive real zeros and the threshold order (0 or 2)
are proved (QA-07.10–QA-07.12), not assumed. -/
theorem jostFunctionL_levinson (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hlim : Tendsto (jostFunctionL ℓ R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 < k.im ∧ jostFunctionL ℓ R V k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → jostFunctionL ℓ R V k = 0 →
      deriv (jostFunctionL ℓ R V) k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionL ℓ R V k = ‖jostFunctionL ℓ R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunctionL ℓ R V k = 0} : ℝ) := by
  have hsym : ∀ k : ℝ, jostFunctionL ℓ R V (-(k : ℂ)) = conj (jostFunctionL ℓ R V k) :=
    fun k => by
      have h := jostFunctionL_conj ℓ R V hR hReal k
      rwa [conj_ofReal] at h
  have hreal : ∀ k : ℝ, 0 < k → jostFunctionL ℓ R V k ≠ 0 := fun k hk =>
    jostFunctionL_ne_zero_of_pos ℓ R V hR hV hReal hk
  have hFd := jostFunctionL_differentiable ℓ R V hR hV
  by_cases h0 : jostFunctionL ℓ R V 0 = 0
  · obtain ⟨G, hG, hFG, hG0⟩ := (jostFunctionL_threshold ℓ hℓ R V hR hV hReal).2 h0
    exact levinson_count_even_threshold _ G 2 (Or.inr rfl) hG hFG hG0 hsym hlim hfin hsimple
      hreal θ hθc hθ
  · exact levinson_count_even_threshold _ (jostFunctionL ℓ R V) 0 (Or.inl rfl) hFd
      (fun k => by simp) h0 hsym hlim hfin hsimple hreal θ hθc hθ

/-! ### Bounds on the exterior solution -/

/-- `‖f_ℓ(k, s)‖ ≤ A e^{-Im k · s} (‖k‖ + 1/s)^ℓ` and
`‖f_ℓ'(k, s)‖ ≤ A e^{-Im k · s} (‖k‖ + 1/s)^{ℓ+1}` for `s > 0`. -/
private lemma rh_norm_le (ℓ : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℂ) (s : ℝ), 0 < s →
    ‖riccatiHankel ℓ k s‖ ≤ A * Real.exp (-(k.im * s)) * (‖k‖ + 1 / s) ^ ℓ ∧
      ‖riccatiHankelDeriv ℓ k s‖ ≤ A * Real.exp (-(k.im * s)) * (‖k‖ + 1 / s) ^ (ℓ + 1) := by
  refine ⟨∑ j ∈ Finset.range (ℓ + 1), ‖rhCoeff ℓ j‖ * (1 + j), by positivity, fun k s hs => ?_⟩
  set y := ‖k‖ + 1 / s with hy
  have hs1 : 0 < 1 / s := by positivity
  have hky : ‖k‖ ≤ y := by linarith
  have hsy : 1 / s ≤ y := by linarith [norm_nonneg k]
  have hy0 : 0 ≤ y := by positivity
  have hx : ‖((s : ℂ)⁻¹)‖ = 1 / s := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, one_div]
  have hexp : ‖exp (I * k * s)‖ = Real.exp (-(k.im * s)) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hE0 : 0 ≤ Real.exp (-(k.im * s)) := (Real.exp_pos _).le
  have hpow : ∀ j ∈ Finset.range (ℓ + 1), ‖k‖ ^ (ℓ - j) * (1 / s) ^ j ≤ y ^ ℓ := by
    intro j hj
    have hjl : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc ‖k‖ ^ (ℓ - j) * (1 / s) ^ j ≤ y ^ (ℓ - j) * y ^ j := by gcongr
      _ = y ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hjl]
  constructor
  · unfold riccatiHankel
    rw [norm_mul, hexp]
    calc Real.exp (-(k.im * s)) * ‖∑ j ∈ Finset.range (ℓ + 1),
          I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) * ((s : ℂ)⁻¹) ^ j‖
        ≤ Real.exp (-(k.im * s)) * ∑ j ∈ Finset.range (ℓ + 1), ‖rhCoeff ℓ j‖ * (1 + j) * y ^ ℓ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j hj => ?_)) hE0
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, norm_pow,
            norm_pow, hx]
          have h1 := hpow j hj
          have h2 : ‖rhCoeff ℓ j‖ ≤ ‖rhCoeff ℓ j‖ * (1 + j) := by
            have : (0 : ℝ) ≤ j := j.cast_nonneg
            nlinarith [norm_nonneg (rhCoeff ℓ j)]
          calc ‖rhCoeff ℓ j‖ * ‖k‖ ^ (ℓ - j) * (1 / s) ^ j
              = ‖rhCoeff ℓ j‖ * (‖k‖ ^ (ℓ - j) * (1 / s) ^ j) := by ring
            _ ≤ ‖rhCoeff ℓ j‖ * (1 + j) * y ^ ℓ := by
              have := pow_nonneg hy0 ℓ
              have : 0 ≤ ‖k‖ ^ (ℓ - j) * (1 / s) ^ j := by positivity
              nlinarith [norm_nonneg (rhCoeff ℓ j)]
      _ = _ := by rw [← Finset.sum_mul]; ring
  · unfold riccatiHankelDeriv
    rw [norm_mul, hexp]
    calc Real.exp (-(k.im * s)) * ‖∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * k ^ (ℓ - j) *
          (I * k * ((s : ℂ)⁻¹) ^ j - j * ((s : ℂ)⁻¹) ^ (j + 1))‖
        ≤ Real.exp (-(k.im * s)) * ∑ j ∈ Finset.range (ℓ + 1),
            ‖rhCoeff ℓ j‖ * (1 + j) * y ^ (ℓ + 1) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j hj => ?_)) hE0
          have hjl : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hin : ‖I * k * ((s : ℂ)⁻¹) ^ j - j * ((s : ℂ)⁻¹) ^ (j + 1)‖ ≤
              ‖k‖ * (1 / s) ^ j + j * (1 / s) ^ (j + 1) := by
            refine (norm_sub_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul, norm_I, one_mul, norm_pow, hx, norm_mul, norm_pow, hx,
              Complex.norm_natCast]
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, norm_pow]
          have h3 : ‖k‖ ^ (ℓ - j) * (‖k‖ * (1 / s) ^ j + j * (1 / s) ^ (j + 1)) ≤
              (1 + j) * y ^ (ℓ + 1) := by
            have e1 : ‖k‖ ^ (ℓ - j) * (‖k‖ * (1 / s) ^ j) ≤ y ^ (ℓ - j) * (y * y ^ j) := by gcongr
            have e2 : ‖k‖ ^ (ℓ - j) * (j * (1 / s) ^ (j + 1)) ≤ y ^ (ℓ - j) * (j * y ^ (j + 1)) := by
              gcongr
            have e3 : y ^ (ℓ - j) * (y * y ^ j) = y ^ (ℓ + 1) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            have e4 : y ^ (ℓ - j) * (j * y ^ (j + 1)) = j * y ^ (ℓ + 1) := by
              rw [mul_left_comm, ← pow_add]; congr 2; omega
            nlinarith
          calc ‖rhCoeff ℓ j‖ * ‖k‖ ^ (ℓ - j) *
                ‖I * k * ((s : ℂ)⁻¹) ^ j - j * ((s : ℂ)⁻¹) ^ (j + 1)‖
              ≤ ‖rhCoeff ℓ j‖ * ‖k‖ ^ (ℓ - j) * (‖k‖ * (1 / s) ^ j + j * (1 / s) ^ (j + 1)) := by
                gcongr
            _ = ‖rhCoeff ℓ j‖ * (‖k‖ ^ (ℓ - j) * (‖k‖ * (1 / s) ^ j + j * (1 / s) ^ (j + 1))) := by
                ring
            _ ≤ ‖rhCoeff ℓ j‖ * ((1 + j) * y ^ (ℓ + 1)) := by gcongr
            _ = ‖rhCoeff ℓ j‖ * (1 + j) * y ^ (ℓ + 1) := by ring
      _ = _ := by rw [← Finset.sum_mul]; ring

/-! ### Decay of the exterior solution in the upper half-plane -/

private lemma pwlz_exp_decay {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun x : ℝ => C * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have h := this.const_mul C
  rw [mul_zero] at h
  exact h

/-- For `Im k > 0`, `f_ℓ(k, x) → 0` and `f_ℓ'(k, x) → 0` as `x → ∞`. -/
private lemma rh_tendsto_zero (ℓ : ℕ) {k : ℂ} (hk : 0 < k.im) :
    Tendsto (fun x : ℝ => riccatiHankel ℓ k x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => riccatiHankelDeriv ℓ k x) atTop (𝓝 0) := by
  obtain ⟨A, hA, hb⟩ := rh_norm_le ℓ
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  constructor
  · refine squeeze_zero_norm' ?_ (pwlz_exp_decay hk (A * (‖k‖ + 1) ^ ℓ))
    filter_upwards [hev] with x hx
    have hx0 : 0 < x := by linarith
    refine (hb k x hx0).1.trans ?_
    have h1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
    have : (‖k‖ + 1 / x) ^ ℓ ≤ (‖k‖ + 1) ^ ℓ := by gcongr
    calc A * Real.exp (-(k.im * x)) * (‖k‖ + 1 / x) ^ ℓ
        ≤ A * Real.exp (-(k.im * x)) * (‖k‖ + 1) ^ ℓ := by gcongr
      _ = A * (‖k‖ + 1) ^ ℓ * Real.exp (-(k.im * x)) := by ring
  · refine squeeze_zero_norm' ?_ (pwlz_exp_decay hk (A * (‖k‖ + 1) ^ (ℓ + 1)))
    filter_upwards [hev] with x hx
    have hx0 : 0 < x := by linarith
    refine (hb k x hx0).2.trans ?_
    have h1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
    have : (‖k‖ + 1 / x) ^ (ℓ + 1) ≤ (‖k‖ + 1) ^ (ℓ + 1) := by gcongr
    calc A * Real.exp (-(k.im * x)) * (‖k‖ + 1 / x) ^ (ℓ + 1)
        ≤ A * Real.exp (-(k.im * x)) * (‖k‖ + 1) ^ (ℓ + 1) := by gcongr
      _ = A * (‖k‖ + 1) ^ (ℓ + 1) * Real.exp (-(k.im * x)) := by ring

/-- Cauchy estimate: for `Im k > 0`, the `k`-derivatives of `f_ℓ(·, x)` and `f_ℓ'(·, x)` tend to
`0` as `x → ∞`. -/
private lemma rh_deriv_tendsto_zero (ℓ : ℕ) {k : ℂ} (hk : 0 < k.im) :
    Tendsto (fun x : ℝ => deriv (fun q => riccatiHankel ℓ q x) k) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => deriv (fun q => riccatiHankelDeriv ℓ q x) k) atTop (𝓝 0) := by
  obtain ⟨A, hA, hb⟩ := rh_norm_le ℓ
  set ρ := k.im / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have hsph : ∀ z ∈ Metric.sphere k ρ, ρ ≤ z.im ∧ ‖z‖ ≤ ‖k‖ + ρ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have h1 : |(z - k).im| ≤ ‖z - k‖ := abs_im_le_norm _
    rw [hz, sub_im] at h1
    refine ⟨by linarith [(abs_le.mp h1).1], ?_⟩
    calc ‖z‖ = ‖k + (z - k)‖ := by ring_nf
      _ ≤ ‖k‖ + ‖z - k‖ := norm_add_le _ _
      _ = ‖k‖ + ρ := by rw [hz]
  constructor
  · refine squeeze_zero_norm' ?_ (pwlz_exp_decay hρ0 (A * (‖k‖ + ρ + 1) ^ ℓ / ρ))
    filter_upwards [hev] with x hx
    have hx0 : 0 < x := by linarith
    have h1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (C := A * (‖k‖ + ρ + 1) ^ ℓ * Real.exp (-(ρ * x))) hρ0
      ((riccatiHankel_differentiable ℓ x).1.diffContOnCl) fun z hz => ?_).trans (le_of_eq ?_)
    · obtain ⟨hzi, hzn⟩ := hsph z hz
      refine (hb z x hx0).1.trans ?_
      have he : Real.exp (-(z.im * x)) ≤ Real.exp (-(ρ * x)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      have hp : (‖z‖ + 1 / x) ^ ℓ ≤ (‖k‖ + ρ + 1) ^ ℓ := by gcongr
      calc A * Real.exp (-(z.im * x)) * (‖z‖ + 1 / x) ^ ℓ
          ≤ A * Real.exp (-(ρ * x)) * (‖k‖ + ρ + 1) ^ ℓ := by gcongr
        _ = A * (‖k‖ + ρ + 1) ^ ℓ * Real.exp (-(ρ * x)) := by ring
    · ring
  · refine squeeze_zero_norm' ?_ (pwlz_exp_decay hρ0 (A * (‖k‖ + ρ + 1) ^ (ℓ + 1) / ρ))
    filter_upwards [hev] with x hx
    have hx0 : 0 < x := by linarith
    have h1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (C := A * (‖k‖ + ρ + 1) ^ (ℓ + 1) * Real.exp (-(ρ * x))) hρ0
      ((riccatiHankel_differentiable ℓ x).2.diffContOnCl) fun z hz => ?_).trans (le_of_eq ?_)
    · obtain ⟨hzi, hzn⟩ := hsph z hz
      refine (hb z x hx0).2.trans ?_
      have he : Real.exp (-(z.im * x)) ≤ Real.exp (-(ρ * x)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      have hp : (‖z‖ + 1 / x) ^ (ℓ + 1) ≤ (‖k‖ + ρ + 1) ^ (ℓ + 1) := by gcongr
      calc A * Real.exp (-(z.im * x)) * (‖z‖ + 1 / x) ^ (ℓ + 1)
          ≤ A * Real.exp (-(ρ * x)) * (‖k‖ + ρ + 1) ^ (ℓ + 1) := by gcongr
        _ = A * (‖k‖ + ρ + 1) ^ (ℓ + 1) * Real.exp (-(ρ * x)) := by ring
    · ring

/-- The exterior Wronskian identity on `[R, x]`:
`W(f(k₁), f(k₂))(R) = W(f(k₁), f(k₂))(x) - (k₁² - k₂²) ∫_R^x f(k₁) f(k₂)`. -/
private lemma rh_wronskian_interval (ℓ : ℕ) {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) (k₁ k₂ : ℂ) :
    riccatiHankel ℓ k₁ R * riccatiHankelDeriv ℓ k₂ R -
        riccatiHankelDeriv ℓ k₁ R * riccatiHankel ℓ k₂ R =
      (riccatiHankel ℓ k₁ x * riccatiHankelDeriv ℓ k₂ x -
        riccatiHankelDeriv ℓ k₁ x * riccatiHankel ℓ k₂ x) -
      (k₁ ^ 2 - k₂ ^ 2) * ∫ s in R..x, riccatiHankel ℓ k₁ s * riccatiHankel ℓ k₂ s := by
  have hpos : ∀ s ∈ uIcc R x, s ≠ 0 := fun s hs => by
    rw [uIcc_of_le hx] at hs; exact (hR.trans_le hs.1).ne'
  have hd : ∀ s ∈ uIcc R x, HasDerivAt (fun t => riccatiHankel ℓ k₁ t * riccatiHankelDeriv ℓ k₂ t -
      riccatiHankelDeriv ℓ k₁ t * riccatiHankel ℓ k₂ t)
      ((k₁ ^ 2 - k₂ ^ 2) * (riccatiHankel ℓ k₁ s * riccatiHankel ℓ k₂ s)) s := by
    intro s hs
    obtain ⟨a1, a2⟩ := riccatiHankel_ode ℓ k₁ (hpos s hs)
    obtain ⟨b1, b2⟩ := riccatiHankel_ode ℓ k₂ (hpos s hs)
    refine ((a1.mul b2).sub (a2.mul b1)).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun s => (k₁ ^ 2 - k₂ ^ 2) *
      (riccatiHankel ℓ k₁ s * riccatiHankel ℓ k₂ s)) (uIcc R x) := fun s hs =>
    (continuousAt_const.mul (((riccatiHankel_ode ℓ k₁ (hpos s hs)).1.continuousAt).mul
      ((riccatiHankel_ode ℓ k₂ (hpos s hs)).1.continuousAt))).continuousWithinAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hF
  linear_combination hF

/-- The clamped exterior solution `p ↦ f_ℓ(g p, max p.2 R)` is jointly continuous. -/
private lemma rh_clamped_continuous (ℓ : ℕ) {R : ℝ} (hR : 0 < R) {g : ℂ × ℝ → ℂ}
    (hg : Continuous g) : Continuous fun p : ℂ × ℝ => riccatiHankel ℓ (g p) (max p.2 R) := by
  have hne : ∀ p : ℂ × ℝ, ((max p.2 R : ℝ) : ℂ) ≠ 0 := fun p =>
    ofReal_ne_zero.mpr (lt_max_of_lt_right hR).ne'
  have hm : Continuous fun p : ℂ × ℝ => ((max p.2 R : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_snd.max continuous_const)
  have hinv : Continuous fun p : ℂ × ℝ => ((max p.2 R : ℝ) : ℂ)⁻¹ := hm.inv₀ hne
  unfold riccatiHankel
  refine ((continuous_const.mul hg).mul hm).cexp.mul ?_
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_const.mul (hg.pow _)).mul (hinv.pow _))

/-- `q ↦ ∫_R^x f_ℓ(q, s) f_ℓ(k, s) ds` is continuous. -/
private lemma rh_integral_continuous (ℓ : ℕ) {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) (k : ℂ) :
    Continuous fun q : ℂ => ∫ s in R..x, riccatiHankel ℓ q s * riccatiHankel ℓ k s := by
  have h1 := rh_clamped_continuous ℓ hR (g := fun p => p.1) continuous_fst
  have h2 := rh_clamped_continuous ℓ hR (g := fun _ => k) continuous_const
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (q : ℂ) (s : ℝ) => riccatiHankel ℓ q (max s R) * riccatiHankel ℓ k (max s R))
    (h1.mul h2) R x
  refine h.congr fun q => intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hx] at hs
  show riccatiHankel ℓ q (max s R) * riccatiHankel ℓ k (max s R) = _
  rw [max_eq_left hs.1]

/-- `Q(y) = f ∂ₖf' - f' ∂ₖf` at `y`. For `R ≤ x`, `Q(R) = Q(x) + 2k ∫_R^x f(k, s)² ds`. -/
private lemma rh_Q_identity (ℓ : ℕ) {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) (k : ℂ) :
    riccatiHankel ℓ k R * deriv (fun q => riccatiHankelDeriv ℓ q R) k -
        riccatiHankelDeriv ℓ k R * deriv (fun q => riccatiHankel ℓ q R) k =
      (riccatiHankel ℓ k x * deriv (fun q => riccatiHankelDeriv ℓ q x) k -
        riccatiHankelDeriv ℓ k x * deriv (fun q => riccatiHankel ℓ q x) k) +
      2 * k * ∫ s in R..x, riccatiHankel ℓ k s ^ 2 := by
  set h : ℂ → ℂ := fun q =>
    (riccatiHankel ℓ q R * riccatiHankelDeriv ℓ k R - riccatiHankelDeriv ℓ q R * riccatiHankel ℓ k R) -
      (riccatiHankel ℓ q x * riccatiHankelDeriv ℓ k x - riccatiHankelDeriv ℓ q x * riccatiHankel ℓ k x)
    with hh
  set I₀ : ℂ → ℂ := fun q => ∫ s in R..x, riccatiHankel ℓ q s * riccatiHankel ℓ k s with hI₀
  have hI₀c : Continuous I₀ := rh_integral_continuous ℓ hR hx k
  have hhq : ∀ q, h q = -((q + k) * (q - k)) * I₀ q := by
    intro q
    simp only [hh, hI₀]
    rw [rh_wronskian_interval ℓ hR hx q k]
    ring
  obtain ⟨dR, dR'⟩ := riccatiHankel_differentiable ℓ R
  obtain ⟨dx, dx'⟩ := riccatiHankel_differentiable ℓ x
  have hD : HasDerivAt h
      ((deriv (fun q => riccatiHankel ℓ q R) k * riccatiHankelDeriv ℓ k R -
          deriv (fun q => riccatiHankelDeriv ℓ q R) k * riccatiHankel ℓ k R) -
        (deriv (fun q => riccatiHankel ℓ q x) k * riccatiHankelDeriv ℓ k x -
          deriv (fun q => riccatiHankelDeriv ℓ q x) k * riccatiHankel ℓ k x)) k :=
    ((((dR k).hasDerivAt.mul_const _).sub ((dR' k).hasDerivAt.mul_const _)).sub
      (((dx k).hasDerivAt.mul_const _).sub ((dx' k).hasDerivAt.mul_const _)))
  have hs := hasDerivAt_iff_tendsto_slope.mp hD
  have hs2 : Tendsto (fun q => -((q + k) * I₀ q)) (𝓝[≠] k) (𝓝 (-((k + k) * I₀ k))) :=
    (((continuous_id.add continuous_const).mul hI₀c).neg.tendsto k).mono_left nhdsWithin_le_nhds
  have hk0 : h k = 0 := by rw [hhq]; ring
  have heq : slope h k =ᶠ[𝓝[≠] k] fun q => -((q + k) * I₀ q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hqk : q - k ≠ 0 := sub_ne_zero.mpr hq
    rw [slope_def_field, hk0, sub_zero, hhq]
    field_simp
  have := tendsto_nhds_unique (hs.congr' heq) hs2
  have hsq : (∫ s in R..x, riccatiHankel ℓ k s ^ 2) = I₀ k := by
    simp only [hI₀, sq]
  rw [hsq]
  linear_combination (-1 : ℂ) * this

/-! ### The exterior solution on the imaginary axis -/

/-- `a_j(ℓ + ½)` as a real number. -/
private noncomputable def rhCoeffR (ℓ j : ℕ) : ℝ :=
  (ℓ + j).factorial / (2 ^ j * j.factorial * (ℓ - j).factorial)

/-- On the imaginary axis `k = iκ`, `f_ℓ = i^ℓ e^{-κs} p(s)` and `f_ℓ' = i^ℓ e^{-κs} q(s)` with
`p = ∑ a_j κ^{ℓ-j} s^{-j}`, `q = ∑ a_j κ^{ℓ-j} (-κ s^{-j} - j s^{-j-1})` real. -/
private lemma rh_imag (ℓ : ℕ) (κ s : ℝ) :
    riccatiHankel ℓ (I * κ) s = I ^ ℓ * ((Real.exp (-(κ * s)) *
      ∑ j ∈ Finset.range (ℓ + 1), rhCoeffR ℓ j * κ ^ (ℓ - j) * s⁻¹ ^ j : ℝ) : ℂ) ∧
    riccatiHankelDeriv ℓ (I * κ) s = I ^ ℓ * ((Real.exp (-(κ * s)) *
      ∑ j ∈ Finset.range (ℓ + 1), rhCoeffR ℓ j * κ ^ (ℓ - j) *
        (-κ * s⁻¹ ^ j - j * s⁻¹ ^ (j + 1)) : ℝ) : ℂ) := by
  have he : exp (I * (I * κ) * s) = ((Real.exp (-(κ * s)) : ℝ) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast
    linear_combination ((κ : ℂ) * s) * I_sq
  have hpow : ∀ j ∈ Finset.range (ℓ + 1), I ^ ℓ = I ^ j * I ^ (ℓ - j) := by
    intro j hj
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hR' : ∀ j, rhCoeff ℓ j = ((rhCoeffR ℓ j : ℝ) : ℂ) := fun j => rhCoeff_eq_real ℓ j
  unfold riccatiHankel riccatiHankelDeriv
  rw [he, ofReal_mul, ofReal_mul]
  generalize ((Real.exp (-(κ * s)) : ℝ) : ℂ) = E
  constructor
  · rw [ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hpow j hj, hR' j]
    push_cast
    ring
  · rw [ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hpow j hj, hR' j]
    push_cast
    rw [mul_pow]
    linear_combination (E * I ^ j * (rhCoeffR ℓ j : ℂ) * I ^ (ℓ - j) * (κ : ℂ) ^ (ℓ - j) *
      κ * ((s : ℂ)⁻¹) ^ j) * I_sq

private lemma rh_p_pos (ℓ : ℕ) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) :
    0 < ∑ j ∈ Finset.range (ℓ + 1), rhCoeffR ℓ j * κ ^ (ℓ - j) * s⁻¹ ^ j := by
  have hc : ∀ j, 0 < rhCoeffR ℓ j := fun j => by
    have := rhCoeff_real_pos ℓ j; simpa [rhCoeffR] using this
  rw [Finset.sum_range_succ]
  have h1 : 0 ≤ ∑ j ∈ Finset.range ℓ, rhCoeffR ℓ j * κ ^ (ℓ - j) * s⁻¹ ^ j :=
    Finset.sum_nonneg fun j _ => by have := hc j; positivity
  have h2 : 0 < rhCoeffR ℓ ℓ * κ ^ (ℓ - ℓ) * s⁻¹ ^ ℓ := by
    rw [Nat.sub_self, pow_zero, mul_one]; have := hc ℓ; positivity
  linarith

private lemma rh_q_nonpos (ℓ : ℕ) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) :
    ∑ j ∈ Finset.range (ℓ + 1), rhCoeffR ℓ j * κ ^ (ℓ - j) * (-κ * s⁻¹ ^ j - j * s⁻¹ ^ (j + 1))
      ≤ 0 := by
  have hc : ∀ j, 0 < rhCoeffR ℓ j := fun j => by
    have := rhCoeff_real_pos ℓ j; simpa [rhCoeffR] using this
  refine Finset.sum_nonpos fun j _ => ?_
  have h1 : 0 ≤ rhCoeffR ℓ j * κ ^ (ℓ - j) := by have := hc j; positivity
  have h2 : 0 ≤ κ * s⁻¹ ^ j + j * s⁻¹ ^ (j + 1) := by positivity
  nlinarith

/-! ### Generic hypotheses on an `ℓ`-wave regular solution -/

/-- The properties of the `ℓ`-wave regular solution used for the upper-half-plane zeros. -/
private structure PWLHyp (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (φ φd : ℂ → ℝ → ℂ) : Prop where
  pos : 0 < R
  one_le : 1 ≤ ℓ
  real : ∀ r ∈ Icc 0 R, (V r).im = 0
  cont : Continuous fun p : ℂ × ℝ => φ p.1 p.2
  contd : Continuous fun p : ℂ × ℝ => φd p.1 p.2
  ode : ∀ k : ℂ, ∀ r ∈ Ioc 0 R, HasDerivAt (φ k) (φd k r) r ∧
    HasDerivAt (φd k) (((ℓ * (ℓ + 1) : ℂ) / (r : ℂ) ^ 2 + V r - k ^ 2) * φ k r) r
  zero : ∀ k, φ k 0 = 0
  origin : ∀ k, Tendsto (fun r : ℝ => φ k r / (r : ℂ) ^ (ℓ + 1)) (𝓝[≠] 0) (𝓝 1)
  cnj : ∀ k r, conj (φ k r) = φ (conj k) r
  cnjd : ∀ k r, conj (φd k r) = φd (conj k) r
  even : ∀ k r, φ (-k) r = φ k r
  diff : ∀ r, Differentiable ℂ fun k => φ k r
  diffd : ∀ r, Differentiable ℂ fun k => φd k r

/-- The Jost function built from `φ`. -/
private noncomputable def pwlzJost (ℓ : ℕ) (R : ℝ) (φ φd : ℂ → ℝ → ℂ) (k : ℂ) : ℂ :=
  (φ k R * riccatiHankelDeriv ℓ k R - φd k R * riccatiHankel ℓ k R) /
    ((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ)

section Generic

variable {R : ℝ} {V : ℝ → ℂ} {φ φd : ℂ → ℝ → ℂ}

private lemma PWLHyp.cont_r (h : PWLHyp ℓ R V φ φd) (k : ℂ) : Continuous (φ k) :=
  h.cont.comp (continuous_const.prodMk continuous_id)

private lemma PWLHyp.contd_r (h : PWLHyp ℓ R V φ φd) (k : ℂ) : Continuous (φd k) :=
  h.contd.comp (continuous_const.prodMk continuous_id)

/-- Energy Wronskian at the edge. -/
private lemma PWLHyp.wronskian (h : PWLHyp ℓ R V φ φd) (k₁ k₂ : ℂ) :
    φ k₁ R * φd k₂ R - φd k₁ R * φ k₂ R =
      (k₁ ^ 2 - k₂ ^ 2) * ∫ x in (0 : ℝ)..R, φ k₁ x * φ k₂ x := by
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.pos.le
    (f := fun x => φ k₁ x * φd k₂ x - φd k₁ x * φ k₂ x)
    (f' := fun x => (k₁ ^ 2 - k₂ ^ 2) * (φ k₁ x * φ k₂ x))
    (((h.cont_r k₁).mul (h.contd_r k₂)).sub ((h.contd_r k₁).mul (h.cont_r k₂))).continuousOn
    (fun x hx => by
      obtain ⟨g1, g1'⟩ := h.ode k₁ x ⟨hx.1, hx.2.le⟩
      obtain ⟨g2, g2'⟩ := h.ode k₂ x ⟨hx.1, hx.2.le⟩
      refine ((g1.mul g2').sub (g1'.mul g2)).congr_deriv ?_
      ring)
    ((continuous_const.mul ((h.cont_r k₁).mul (h.cont_r k₂))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at key
  have h0 : φ k₁ 0 * φd k₂ 0 - φd k₁ 0 * φ k₂ 0 = 0 := by
    rw [h.zero k₁, h.zero k₂]; ring
  rw [h0, sub_zero] at key
  exact key.symm

/-- Near the origin the regular solution does not vanish. -/
private lemma PWLHyp.ne_zero_near (h : PWLHyp ℓ R V φ φd) (k : ℂ) :
    ∃ δ, 0 < δ ∧ δ ≤ R ∧ ∀ r ∈ Ioo 0 δ, φ k r ≠ 0 := by
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), φ k r / (r : ℂ) ^ (ℓ + 1) ≠ 0 :=
    (h.origin k).eventually (eventually_ne_nhds one_ne_zero)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min ε R, lt_min hε h.pos, min_le_right _ _, fun r hr => ?_⟩
  have hrb : r ∈ Metric.ball (0 : ℝ) ε ∩ {0}ᶜ := by
    refine ⟨?_, hr.1.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2.trans_le (min_le_left _ _)
  intro h0
  exact hsub hrb (by simp [h0])

/-- `∫₀ᴿ |φ_k|² > 0`. -/
private lemma PWLHyp.norm_integral_pos (h : PWLHyp ℓ R V φ φd) (k : ℂ) :
    0 < ∫ x in (0 : ℝ)..R, normSq (φ k x) := by
  obtain ⟨δ, hδ, hδR, hne⟩ := h.ne_zero_near k
  have hgc : Continuous fun x => normSq (φ k x) := continuous_normSq.comp (h.cont_r k)
  have hpos : 0 < ∫ x in (0 : ℝ)..δ, normSq (φ k x) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hgc.intervalIntegrable _ _)
      (fun x hx => normSq_pos.mpr (hne x hx)) hδ
  have hnn : 0 ≤ ∫ x in δ..R, normSq (φ k x) :=
    intervalIntegral.integral_nonneg hδR fun x _ => normSq_nonneg _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 δ)
    (hgc.intervalIntegrable δ R)]
  linarith

private lemma PWLHyp.integral_conj (h : PWLHyp ℓ R V φ φd) (k : ℂ) :
    (∫ x in (0 : ℝ)..R, φ (conj k) x * φ k x) =
      ((∫ x in (0 : ℝ)..R, normSq (φ k x) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext x
  rw [normSq_eq_conj_mul_self, h.cnj]

private lemma PWLHyp.jost_differentiable (h : PWLHyp ℓ R V φ φd) :
    Differentiable ℂ (pwlzJost ℓ R φ φd) := by
  obtain ⟨he, hed⟩ := riccatiHankel_differentiable ℓ R
  unfold pwlzJost
  exact (((h.diff R).mul hed).sub ((h.diffd R).mul he)).div_const _

/-- The zero condition `φ(R) f'(R) = φ'(R) f(R)`. -/
private lemma pwlz_zero_cond {k : ℂ} (hz : pwlzJost ℓ R φ φd k = 0) :
    φ k R * riccatiHankelDeriv ℓ k R = φd k R * riccatiHankel ℓ k R := by
  unfold pwlzJost at hz
  rw [div_eq_zero_iff, or_iff_left (pwl_N_ne ℓ)] at hz
  exact sub_eq_zero.mp hz

/-- At a zero with `k ≠ 0`, the regular solution is a multiple of `f_ℓ(k, ·)` at `R`. -/
private lemma pwlz_alpha (hR : 0 < R) {k : ℂ} (hk : k ≠ 0)
    (hz : φ k R * riccatiHankelDeriv ℓ k R = φd k R * riccatiHankel ℓ k R) :
    ∃ α : ℂ, φ k R = α * riccatiHankel ℓ k R ∧ φd k R = α * riccatiHankelDeriv ℓ k R := by
  by_cases he : riccatiHankel ℓ k R = 0
  · have hW := riccatiHankel_wronskian ℓ k hR
    rw [he] at hW
    have hne : 2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero _ (by norm_num)))
        (pow_ne_zero _ hk)
    have hed : riccatiHankelDeriv ℓ k R ≠ 0 := by
      intro h0; rw [h0] at hW; apply hne; rw [← hW]; ring
    refine ⟨φd k R / riccatiHankelDeriv ℓ k R, ?_, by field_simp⟩
    rw [he, mul_zero] at hz ⊢
    exact (mul_eq_zero.mp hz).resolve_right hed
  · refine ⟨φ k R / riccatiHankel ℓ k R, by field_simp, ?_⟩
    field_simp
    linear_combination -hz

end Generic

section Generic2

variable {R : ℝ} {V : ℝ → ℂ} {φ φd : ℂ → ℝ → ℂ}

/-- **Bound-state zeros lie on the imaginary axis.** -/
private lemma PWLHyp.re_eq_zero (h : PWLHyp ℓ R V φ φd) {k : ℂ} (hk : 0 < k.im)
    (hz : pwlzJost ℓ R φ φd k = 0) : k.re = 0 := by
  have hR := h.pos
  have hk0 : k ≠ 0 := fun h0 => by rw [h0] at hk; simp at hk
  obtain ⟨α, hα1, hα2⟩ := pwlz_alpha hR hk0 (pwlz_zero_cond hz)
  have hW := h.wronskian (conj k) k
  rw [h.integral_conj, ← h.cnj, ← h.cnjd, hα1, hα2] at hW
  have hN := h.norm_integral_pos k
  set Nφ := ∫ x in (0 : ℝ)..R, normSq (φ k x)
  set D := conj k ^ 2 - k ^ 2 with hD
  obtain ⟨hc1, hc2⟩ := riccatiHankel_conj ℓ k R
  have hsq : ((-1 : ℂ) ^ ℓ) * ((-1) ^ ℓ) = 1 := by rw [← mul_pow]; simp
  have hk1im : (-conj k).im = k.im := by simp
  -- the identity at every `x ≥ R`
  have key : ∀ x, R ≤ x → D * ((Nφ : ℂ) + normSq α *
      ((∫ s in R..x, normSq (riccatiHankel ℓ k s) : ℝ) : ℂ)) =
      normSq α * (-1) ^ ℓ * (riccatiHankel ℓ (-conj k) x * riccatiHankelDeriv ℓ k x -
        riccatiHankelDeriv ℓ (-conj k) x * riccatiHankel ℓ k x) := by
    intro x hx
    have hEW := rh_wronskian_interval ℓ hR hx (-conj k) k
    have hint : (∫ s in R..x, riccatiHankel ℓ (-conj k) s * riccatiHankel ℓ k s) =
        (-1) ^ ℓ * ((∫ s in R..x, normSq (riccatiHankel ℓ k s) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      congr 1; funext s
      rw [(riccatiHankel_conj ℓ k s).1, normSq_eq_conj_mul_self]
      ring
    rw [hint, neg_sq, hc1, hc2, ← hD] at hEW
    rw [normSq_eq_conj_mul_self]
    simp only [map_mul] at hW
    linear_combination (-1 : ℂ) * hW + ((-1) ^ ℓ * (conj α * α)) * hEW +
      (-(conj α * α * (conj (riccatiHankel ℓ k R) * riccatiHankelDeriv ℓ k R -
        conj (riccatiHankelDeriv ℓ k R) * riccatiHankel ℓ k R) +
        conj α * α * D * ((∫ s in R..x, normSq (riccatiHankel ℓ k s) : ℝ) : ℂ))) * hsq
  -- the right-hand side tends to `0`
  have hlim : Tendsto (fun x : ℝ => ‖normSq α * (-1) ^ ℓ * (riccatiHankel ℓ (-conj k) x *
      riccatiHankelDeriv ℓ k x - riccatiHankelDeriv ℓ (-conj k) x * riccatiHankel ℓ k x)‖)
      atTop (𝓝 0) := by
    obtain ⟨a1, a2⟩ := rh_tendsto_zero ℓ (k := -conj k) (by rw [hk1im]; exact hk)
    obtain ⟨b1, b2⟩ := rh_tendsto_zero ℓ hk
    have := ((a1.mul b2).sub (a2.mul b1)).const_mul ((normSq α : ℂ) * (-1) ^ ℓ)
    simp only [mul_zero, sub_zero] at this
    have := this.norm
    simpa [mul_assoc] using this
  have hbound : ∀ x, R ≤ x → ‖D‖ * Nφ ≤ ‖normSq α * (-1) ^ ℓ *
      (riccatiHankel ℓ (-conj k) x * riccatiHankelDeriv ℓ k x -
        riccatiHankelDeriv ℓ (-conj k) x * riccatiHankel ℓ k x)‖ := by
    intro x hx
    rw [← key x hx, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hI : 0 ≤ ∫ s in R..x, normSq (riccatiHankel ℓ k s) :=
      intervalIntegral.integral_nonneg hx fun s _ => normSq_nonneg _
    have hpos : 0 ≤ Nφ + normSq α * ∫ s in R..x, normSq (riccatiHankel ℓ k s) := by
      have := normSq_nonneg α; positivity
    rw [show ((Nφ : ℂ) + normSq α * ((∫ s in R..x, normSq (riccatiHankel ℓ k s) : ℝ) : ℂ)) =
      ((Nφ + normSq α * ∫ s in R..x, normSq (riccatiHankel ℓ k s) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hpos]
    have := mul_nonneg (normSq_nonneg α) hI
    linarith
  have hle : ‖D‖ * Nφ ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨R, hbound⟩)
  have hD0 : D = 0 := by
    have : ‖D‖ = 0 := le_antisymm (by nlinarith [norm_nonneg D]) (norm_nonneg D)
    exact norm_eq_zero.mp this
  have hfac : D = (conj k - k) * (conj k + k) := by rw [hD]; ring
  rw [hfac] at hD0
  rcases mul_eq_zero.mp hD0 with h1 | h1
  · have := congrArg Complex.im h1
    simp at this
    linarith
  · have := congrArg Complex.re h1
    simp at this
    linarith

private lemma PWLHyp.imag_of_zero (h : PWLHyp ℓ R V φ φd) {k : ℂ} (hk : 0 < k.im)
    (hz : pwlzJost ℓ R φ φd k = 0) : k = I * (k.im : ℂ) := by
  have hre := h.re_eq_zero hk hz
  apply Complex.ext <;> simp [hre]

/-- On the imaginary axis `φ` is real. -/
private lemma PWLHyp.conj_imag (h : PWLHyp ℓ R V φ φd) (κ : ℝ) (x : ℝ) :
    conj (φ (I * κ) x) = φ (I * κ) x := by
  rw [h.cnj, show conj (I * (κ : ℂ)) = -(I * κ) by simp [map_mul, conj_I, conj_ofReal], h.even]

/-- **Bound-state zeros are simple.** -/
private lemma PWLHyp.deriv_ne_zero (h : PWLHyp ℓ R V φ φd) {k : ℂ} (hk : 0 < k.im)
    (hz : pwlzJost ℓ R φ φd k = 0) : deriv (pwlzJost ℓ R φ φd) k ≠ 0 := by
  have hR := h.pos
  have hk0 := h.imag_of_zero hk hz
  have hzero := pwlz_zero_cond hz
  set κ := k.im with hκ
  have hκ0 : 0 < κ := hk
  -- exterior values on the imaginary axis
  set u : ℝ → ℝ := fun s => Real.exp (-(κ * s)) *
    ∑ j ∈ Finset.range (ℓ + 1), rhCoeffR ℓ j * κ ^ (ℓ - j) * s⁻¹ ^ j with hu
  have hfk : ∀ s, riccatiHankel ℓ k s = I ^ ℓ * (u s : ℂ) := fun s => by
    rw [hk0]; exact (rh_imag ℓ κ s).1
  have huR : 0 < u R := mul_pos (Real.exp_pos _) (rh_p_pos ℓ hκ0.le hR)
  have hIl : I ^ ℓ ≠ 0 := pow_ne_zero _ I_ne_zero
  have he0 : riccatiHankel ℓ k R ≠ 0 := by
    rw [hfk]; exact mul_ne_zero hIl (ofReal_ne_zero.mpr huR.ne')
  set e := riccatiHankel ℓ k R with he
  set e' := riccatiHankelDeriv ℓ k R with he'
  set a := φ k R with ha
  set b := φd k R with hb
  set α := a / e with hα
  have hα1 : a = α * e := by rw [hα]; field_simp
  have hα2 : b = α * e' := by rw [hα]; field_simp; linear_combination -hzero
  have har : a = ((a.re : ℝ) : ℂ) := by
    have := h.conj_imag κ R
    rw [← hk0] at this
    exact (Complex.conj_eq_iff_re.mp this).symm
  -- derivatives in `k`
  set P' := deriv (fun q => φ q R) k
  set Q' := deriv (fun q => φd q R) k
  have hP : HasDerivAt (fun q => φ q R) P' k := (h.diff R k).hasDerivAt
  have hQ : HasDerivAt (fun q => φd q R) Q' k := (h.diffd R k).hasDerivAt
  obtain ⟨dR, dR'⟩ := riccatiHankel_differentiable ℓ R
  set ė := deriv (fun q => riccatiHankel ℓ q R) k
  set ė' := deriv (fun q => riccatiHankelDeriv ℓ q R) k
  set N : ℂ := (2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ with hN
  have hN0 : N ≠ 0 := pwl_N_ne ℓ
  have hF : HasDerivAt (pwlzJost ℓ R φ φd) ((P' * e' + a * ė' - (Q' * e + b * ė)) / N) k :=
    ((hP.mul (dR' k).hasDerivAt).sub (hQ.mul (dR k).hasDerivAt)).div_const _
  -- the derivative of the energy Wronskian at the zero
  set J : ℂ → ℂ := fun q => ∫ x in (0 : ℝ)..R, φ k x * φ q x with hJdef
  have hJc : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℂ) (x : ℝ) => φ k x * φ q x)
      (((h.cont_r k).comp continuous_snd).mul h.cont) 0 R
  have hWd : a * Q' - b * P' = -(2 * k) * J k := by
    have hd : HasDerivAt (fun q => a * φd q R - b * φ q R) (a * Q' - b * P') k :=
      (hQ.const_mul a).sub (hP.const_mul b)
    have hs := hasDerivAt_iff_tendsto_slope.mp hd
    have hs2 : Tendsto (fun q => -((k + q) * J q)) (𝓝[≠] k) (𝓝 (-((k + k) * J k))) :=
      (((continuous_const.add continuous_id).mul hJc).neg.tendsto k).mono_left nhdsWithin_le_nhds
    have heq : slope (fun q => a * φd q R - b * φ q R) k =ᶠ[𝓝[≠] k]
        fun q => -((k + q) * J q) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hqk : q - k ≠ 0 := sub_ne_zero.mpr hq
      rw [slope_def_field]
      have w1 := h.wronskian k q
      have w2 := h.wronskian k k
      simp only [a, b, J] at w1 w2 ⊢
      rw [w1, w2]
      field_simp
      ring
    have := tendsto_nhds_unique (hs.congr' heq) hs2
    rw [this]; ring
  -- `J k = ∫ |φ|²`
  have hJN : J k = ((∫ x in (0 : ℝ)..R, normSq (φ k x) : ℝ) : ℂ) := by
    rw [← h.integral_conj]
    simp only [J]
    congr 1; funext x
    congr 1
    rw [← h.cnj, hk0, h.conj_imag]
  have hNφ := h.norm_integral_pos k
  set Nφ := ∫ x in (0 : ℝ)..R, normSq (φ k x)
  -- `α f(k, s)` is real
  have hαf : ∀ s, α * riccatiHankel ℓ k s = ((a.re * (u s / u R) : ℝ) : ℂ) := by
    intro s
    rw [hα, he, hfk s, hfk R]
    conv_lhs => rw [har]
    push_cast
    have := ofReal_ne_zero.mpr huR.ne'
    field_simp
  intro hd0
  have hD0 : (P' * e' + a * ė' - (Q' * e + b * ė)) / N = 0 := by rw [← hF.deriv]; exact hd0
  have hnum : P' * e' + a * ė' - (Q' * e + b * ė) = 0 := by
    rwa [div_eq_zero_iff, or_iff_left hN0] at hD0
  -- the identity at every `x ≥ R`
  have key : ∀ x, R ≤ x → 2 * k * ((Nφ : ℂ) +
      ((∫ s in R..x, (a.re * (u s / u R)) ^ 2 : ℝ) : ℂ)) =
      -(α ^ 2 * (riccatiHankel ℓ k x * deriv (fun q => riccatiHankelDeriv ℓ q x) k -
        riccatiHankelDeriv ℓ k x * deriv (fun q => riccatiHankel ℓ q x) k)) := by
    intro x hx
    have hQid : e * ė' - e' * ė = (riccatiHankel ℓ k x * deriv (fun q => riccatiHankelDeriv ℓ q x) k -
        riccatiHankelDeriv ℓ k x * deriv (fun q => riccatiHankel ℓ q x) k) +
        2 * k * ∫ s in R..x, riccatiHankel ℓ k s ^ 2 := rh_Q_identity ℓ hR hx k
    have hint : α ^ 2 * ∫ s in R..x, riccatiHankel ℓ k s ^ 2 =
        ((∫ s in R..x, (a.re * (u s / u R)) ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      congr 1; funext s
      rw [ofReal_pow, ← hαf s]; ring
    rw [← hint, ← hJN]
    linear_combination hWd - α ^ 2 * hQid + α * hnum + (P' + α * ė) * hα2 -
      (α * ė' + Q') * hα1
  have hQlim : Tendsto (fun x : ℝ => riccatiHankel ℓ k x * deriv (fun q => riccatiHankelDeriv ℓ q x) k -
      riccatiHankelDeriv ℓ k x * deriv (fun q => riccatiHankel ℓ q x) k) atTop (𝓝 0) := by
    obtain ⟨a1, a2⟩ := rh_tendsto_zero ℓ hk
    obtain ⟨b1, b2⟩ := rh_deriv_tendsto_zero ℓ hk
    have := (a1.mul b2).sub (a2.mul b1)
    simpa using this
  have hbound : ∀ x, R ≤ x → 2 * κ * Nφ ≤ ‖α ^ 2 * (riccatiHankel ℓ k x *
      deriv (fun q => riccatiHankelDeriv ℓ q x) k -
        riccatiHankelDeriv ℓ k x * deriv (fun q => riccatiHankel ℓ q x) k)‖ := by
    intro x hx
    rw [← norm_neg, ← key x hx]
    have hG : 0 ≤ ∫ s in R..x, (a.re * (u s / u R)) ^ 2 :=
      intervalIntegral.integral_nonneg hx fun s _ => sq_nonneg _
    have hpos : 0 ≤ κ * (Nφ + ∫ s in R..x, (a.re * (u s / u R)) ^ 2) := by positivity
    rw [show 2 * k * ((Nφ : ℂ) + ((∫ s in R..x, (a.re * (u s / u R)) ^ 2 : ℝ) : ℂ)) =
      (2 * I) * (((κ * (Nφ + ∫ s in R..x, (a.re * (u s / u R)) ^ 2)) : ℝ) : ℂ) by
        rw [hk0]; push_cast; ring]
    have hn : ‖(2 * I) * (((κ * (Nφ + ∫ s in R..x, (a.re * (u s / u R)) ^ 2)) : ℝ) : ℂ)‖ =
        2 * (κ * (Nφ + ∫ s in R..x, (a.re * (u s / u R)) ^ 2)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]; simp
    rw [hn]
    nlinarith
  have hlim2 : Tendsto (fun x : ℝ => ‖α ^ 2 * (riccatiHankel ℓ k x *
      deriv (fun q => riccatiHankelDeriv ℓ q x) k -
        riccatiHankelDeriv ℓ k x * deriv (fun q => riccatiHankel ℓ q x) k)‖) atTop (𝓝 0) := by
    have := (hQlim.const_mul (α ^ 2)).norm
    simpa using this
  have hle : 2 * κ * Nφ ≤ 0 := ge_of_tendsto hlim2 (eventually_atTop.mpr ⟨R, hbound⟩)
  have : 0 < 2 * κ * Nφ := by positivity
  linarith

end Generic2

section Generic3

variable {R : ℝ} {V : ℝ → ℂ} {φ φd : ℂ → ℝ → ℂ}

/-- **Energy bound.** A bound-state zero `k = iκ` has `κ² < M` whenever `|V| ≤ M` on `[0, R]`. -/
private lemma PWLHyp.im_sq_lt (h : PWLHyp ℓ R V φ φd) {M : ℝ} (hM : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ M)
    {k : ℂ} (hk : 0 < k.im) (hz : pwlzJost ℓ R φ φd k = 0) : k.im ^ 2 < M := by
  have hR := h.pos
  have hk0 := h.imag_of_zero hk hz
  have hzero := pwlz_zero_cond hz
  set κ := k.im with hκ
  have hκ0 : 0 < κ := hk
  have hL : (0 : ℝ) < ℓ * (ℓ + 1) := by
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast h.one_le
    positivity
  by_contra hcon
  replace hcon := not_lt.mp hcon
  set g : ℝ → ℝ := fun r => (conj (φ k r) * φd k r).re with hg
  set g' : ℝ → ℝ := fun r =>
    normSq (φd k r) + (ℓ * (ℓ + 1) / r ^ 2 + (V r).re + κ ^ 2) * normSq (φ k r) with hg'
  have hgc : Continuous g :=
    continuous_re.comp ((continuous_conj.comp (h.cont_r k)).mul (h.contd_r k))
  have hgd : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r := by
    intro r hr
    obtain ⟨h1, h2⟩ := h.ode k r ⟨hr.1, hr.2.le⟩
    have h4 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt r (h1.star.mul h2)
    have hVr : V r = ((V r).re : ℂ) :=
      Complex.ext (by simp) (by simp [h.real r ⟨hr.1.le, hr.2.le⟩])
    have hq : ((ℓ * (ℓ + 1) : ℂ) / (r : ℂ) ^ 2 + V r - k ^ 2) =
        ((ℓ * (ℓ + 1) / r ^ 2 + (V r).re + κ ^ 2 : ℝ) : ℂ) := by
      rw [hVr, hk0]; push_cast
      linear_combination (-(κ : ℂ) ^ 2) * I_sq
    convert h4 using 1
    · funext x; simp only [Function.comp_apply, reCLM_apply, starRingEnd_apply, g, Pi.mul_apply]
    · rw [hq]
      simp only [reCLM_apply, hg']
      rw [show star (φd k r) * φd k r + star (φ k r) *
          (((ℓ * (ℓ + 1) / r ^ 2 + (V r).re + κ ^ 2 : ℝ) : ℂ) * φ k r) =
          ((normSq (φd k r) + (ℓ * (ℓ + 1) / r ^ 2 + (V r).re + κ ^ 2) * normSq (φ k r) : ℝ) : ℂ) by
        push_cast
        rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
        simp only [starRingEnd_apply]; ring]
      rw [ofReal_re]
  have hq0 : ∀ r ∈ Ioo 0 R, 0 ≤ (V r).re + κ ^ 2 := by
    intro r hr
    have := (abs_le.mp ((Complex.abs_re_le_norm (V r)).trans (hM r ⟨hr.1.le, hr.2.le⟩))).1
    linarith
  obtain ⟨δ, hδ, hδR, hne⟩ := h.ne_zero_near k
  have hstrict : StrictMonoOn g (Icc 0 δ) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g') (convex_Icc 0 δ) hgc.continuousOn
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (hgd x ⟨hx.1, hx.2.trans_le hδR⟩).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have h1 : 0 < normSq (φ k x) := normSq_pos.mpr (hne x hx)
      have h2 : 0 < ℓ * (ℓ + 1) / x ^ 2 + (V x).re + κ ^ 2 := by
        have := hq0 x ⟨hx.1, hx.2.trans_le hδR⟩
        have : 0 < ℓ * (ℓ + 1) / x ^ 2 := by have := hx.1; positivity
        linarith
      have := normSq_nonneg (φd k x)
      have := mul_pos h2 h1
      simp only [hg']; linarith
  have hmono : MonotoneOn g (Icc δ R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc δ R) hgc.continuousOn
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (hgd x ⟨hδ.trans hx.1, hx.2⟩).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hx0 : 0 < x := hδ.trans hx.1
      have h2 : 0 ≤ ℓ * (ℓ + 1) / x ^ 2 + (V x).re + κ ^ 2 := by
        have := hq0 x ⟨hx0, hx.2⟩
        have : 0 < ℓ * (ℓ + 1) / x ^ 2 := by positivity
        linarith
      have := normSq_nonneg (φd k x)
      have := mul_nonneg h2 (normSq_nonneg (φ k x))
      simp only [hg']; linarith
  have hg0 : g 0 = 0 := by simp [hg, h.zero k]
  have hgδ : g 0 < g δ := hstrict ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ
  have hgR : g δ ≤ g R := hmono ⟨le_rfl, hδR⟩ ⟨hδR, le_rfl⟩ hδR
  -- the edge value of `g` from the zero condition
  obtain ⟨hev, hedv⟩ := rh_imag ℓ κ R
  set U := Real.exp (-(κ * R)) * ∑ j ∈ Finset.range (ℓ + 1), rhCoeffR ℓ j * κ ^ (ℓ - j) * R⁻¹ ^ j
    with hU
  set U' := Real.exp (-(κ * R)) * ∑ j ∈ Finset.range (ℓ + 1), rhCoeffR ℓ j * κ ^ (ℓ - j) *
    (-κ * R⁻¹ ^ j - j * R⁻¹ ^ (j + 1)) with hU'
  have hUpos : 0 < U := mul_pos (Real.exp_pos _) (rh_p_pos ℓ hκ0.le hR)
  have hU'neg : U' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (rh_q_nonpos ℓ hκ0.le hR)
  rw [hk0, hev, hedv] at hzero
  have hb : φd k R * U = φ k R * U' := by
    have h5 : I ^ ℓ * (φd k R * U) = I ^ ℓ * (φ k R * U') := by
      rw [hk0]; linear_combination (-1 : ℂ) * hzero
    exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ I_ne_zero) h5
  have hgU : g R * U = normSq (φ k R) * U' := by
    have h6 : conj (φ k R) * φd k R * U = (normSq (φ k R) : ℂ) * U' := by
      rw [mul_assoc, hb, normSq_eq_conj_mul_self]; ring
    have h7 := congrArg Complex.re h6
    simp only [re_mul_ofReal, ofReal_re] at h7
    simpa [hg] using h7
  have := mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg (φ k R)) hU'neg
  have : 0 < g R * U := mul_pos (by linarith) hUpos
  linarith

/-- **Finitely many zeros in the open upper half-plane.** -/
private lemma PWLHyp.finite_zeros (h : PWLHyp ℓ R V φ φd) (hV : ContinuousOn V (Icc 0 R))
    {z₀ : ℂ} (hz₀ : pwlzJost ℓ R φ φd z₀ ≠ 0) :
    Set.Finite {k : ℂ | 0 < k.im ∧ pwlzJost ℓ R φ φd k = 0} := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, h.pos.le⟩)
  by_contra hinf
  have hsub : {k : ℂ | 0 < k.im ∧ pwlzJost ℓ R φ φd k = 0} ⊆ Metric.closedBall 0 (M + 1) := by
    rintro k ⟨hk, hz⟩
    have hk0 := h.imag_of_zero hk hz
    have hb := h.im_sq_lt hM hk hz
    rw [Metric.mem_closedBall, dist_zero_right, hk0, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos hk]
    nlinarith
  obtain ⟨z, -, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall 0 (M + 1)) hsub
  have hfreq : ∃ᶠ w in 𝓝[≠] z, pwlzJost ℓ R φ φd w = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun w hw => hw.2
  have han : AnalyticOnNhd ℂ (pwlzJost ℓ R φ φd) univ :=
    h.jost_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  exact hz₀ (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ z) hfreq (mem_univ z₀))

end Generic3

/-! ### The `ℓ`-wave regular solution satisfies the generic hypotheses -/

private lemma pwlz_hyp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} {V : ℝ → ℂ} (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    PWLHyp ℓ R V (regularSolutionL ℓ R V) (regularSolutionLDeriv ℓ R V) := by
  have hRW := pwl_clamped_conj hR.le hReal
  have hD := regularSolutionL_differentiable ℓ R V hR.le hV
  have hk2 : ∀ k : ℂ, (conj k) ^ 2 = conj (k ^ 2) := fun k => (map_pow _ _ _).symm
  exact
    { pos := hR
      one_le := hℓ
      real := hReal
      cont := (hD 0).2.2.1
      contd := (hD 0).2.2.2
      ode := fun k r hr => regularSolutionL_ode ℓ R V hR.le hV k hr
      zero := fun k => (regularSolutionL_origin ℓ R V hR.le hV k).1
      origin := fun k => (regularSolutionL_origin ℓ R V hR.le hV k).2.1
      cnj := fun k r => by
        unfold regularSolutionL
        rw [hk2, pwlReduced_conj (ℓ := ℓ) hRW]
        simp
      cnjd := fun k r => by
        unfold regularSolutionLDeriv
        rw [hk2, pwlReduced_conj (ℓ := ℓ) hRW, pwlReducedDeriv_conj (ℓ := ℓ) hRW]
        simp only [map_add, map_mul, map_natCast, map_one, map_pow, conj_ofReal]
      even := fun k r => by unfold regularSolutionL; rw [neg_sq]
      diff := fun r => (hD r).1
      diffd := fun r => (hD r).2.1 }

private lemma pwlz_jost_eq (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) :
    pwlzJost ℓ R (regularSolutionL ℓ R V) (regularSolutionLDeriv ℓ R V) = jostFunctionL ℓ R V :=
  rfl

/-! ### Upper-half-plane zeros: main results -/

/-- **QA-07.13 · Upper-half-plane zeros of `F_ℓ` are bound states (`ℓ ≥ 1`).** For `R > 0` and a
real potential continuous on `[0, R]`, a zero `k` of the `ℓ`-wave Jost function with `Im k > 0`
lies on the imaginary axis (`Re k = 0`, so `k = iκ` and the energy `k² = -κ²` is real), and its
binding energy is below any bound `M` of `|V|` on `[0, R]`: `κ² < M`. -/
theorem jostFunctionL_upper_zero_bound_state (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ)
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) {k : ℂ}
    (hk : 0 < k.im) (hZero : jostFunctionL ℓ R V k = 0) :
    k.re = 0 ∧ ∀ M : ℝ, (∀ r ∈ Icc 0 R, ‖V r‖ ≤ M) → k.im ^ 2 < M := by
  have h := pwlz_hyp hℓ hR hV hReal
  rw [← pwlz_jost_eq] at hZero
  exact ⟨h.re_eq_zero hk hZero, fun M hM => h.im_sq_lt hM hk hZero⟩

/-- **QA-07.14 · Upper-half-plane zeros of `F_ℓ` are simple (`ℓ ≥ 1`).** -/
theorem jostFunctionL_upper_zero_simple (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ)
    (hk : 0 < k.im) (hZero : jostFunctionL ℓ R V k = 0) :
    deriv (jostFunctionL ℓ R V) k ≠ 0 := by
  have h := pwlz_hyp hℓ hR hV hReal
  rw [← pwlz_jost_eq] at hZero ⊢
  exact h.deriv_ne_zero hk hZero

/-- **QA-07.15 · Finitely many bound states (`ℓ ≥ 1`).** The `ℓ`-wave Jost function has only
finitely many zeros in the open upper half-plane. -/
theorem jostFunctionL_upper_zeros_finite (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    Set.Finite {k : ℂ | 0 < k.im ∧ jostFunctionL ℓ R V k = 0} := by
  have h := pwlz_hyp hℓ hR hV hReal
  have h1 : pwlzJost ℓ R (regularSolutionL ℓ R V) (regularSolutionLDeriv ℓ R V) ((1 : ℝ) : ℂ) ≠ 0 := by
    rw [pwlz_jost_eq]; exact jostFunctionL_ne_zero_of_pos ℓ R V hR hV hReal one_pos
  rw [← pwlz_jost_eq]
  exact h.finite_zeros hV h1

/-- **Levinson's theorem for `ℓ ≥ 1`, compact support, assuming only the high-energy
limit.** -/
theorem jostFunctionL_levinson_of_tendsto (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hlim : Tendsto (jostFunctionL ℓ R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      (𝓝 (-1)))
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionL ℓ R V k = ‖jostFunctionL ℓ R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunctionL ℓ R V k = 0} : ℝ) :=
  jostFunctionL_levinson ℓ hℓ R V hR hV hReal hlim
    (jostFunctionL_upper_zeros_finite ℓ hℓ R V hR hV hReal)
    (fun k hk hz => jostFunctionL_upper_zero_simple ℓ hℓ R V hR hV hReal k hk hz) θ hθc hθ

/-! ### High energy: the Wronskian integral identity -/

open scoped Interval

private lemma pwl_pow_inv_pow {r : ℝ} (hr : r ≠ 0) {n j : ℕ} (hj : j ≤ n) :
    (r : ℂ) ^ n * ((r : ℂ)⁻¹) ^ j = (r : ℂ) ^ (n - j) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hr'), one_mul]

private lemma pwlhe_w_cont (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    Continuous (pwlReduced ℓ (clampedPotential R V) (k ^ 2)) ∧
      Continuous (pwlReducedDeriv ℓ (clampedPotential R V) (k ^ 2)) := by
  obtain ⟨M, hM⟩ := pwl_clamped_bounded hR hV
  have hW := pwl_clamped_continuous hR hV
  constructor
  · have := (pwlReduced_continuous (ℓ := ℓ) hW hM).comp₂ (continuous_const (y := k ^ 2))
      continuous_id
    simpa using this
  · have := (pwlReducedDeriv_continuous (ℓ := ℓ) hW hM).comp₂ (continuous_const (y := k ^ 2))
      continuous_id
    simpa using this

/-- `φ_ℓ(k, r) f_ℓ(κ, r)` written as a function continuous on `ℝ`. -/
private lemma pwlhe_prod_eq (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (k κ : ℂ) (r : ℝ) :
    regularSolutionL ℓ R V k r * riccatiHankel ℓ κ r =
      exp (I * κ * r) * pwlReduced ℓ (clampedPotential R V) (k ^ 2) r *
        ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * κ ^ (ℓ - j) * (r : ℂ) ^ (ℓ + 1 - j) := by
  by_cases hr : r = 0
  · subst hr
    have : ∀ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * κ ^ (ℓ - j) *
        ((0 : ℝ) : ℂ) ^ (ℓ + 1 - j) = 0 := by
      intro j hj
      have : ℓ + 1 - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow this]
    rw [Finset.sum_eq_zero this]
    simp [regularSolutionL]
  · unfold regularSolutionL riccatiHankel
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjl : j ≤ ℓ + 1 := by have := Finset.mem_range.mp hj; omega
    rw [← pwl_pow_inv_pow hr hjl]
    ring

private lemma pwlhe_prod_cont (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k κ : ℂ) :
    Continuous fun t => regularSolutionL ℓ R V k t * riccatiHankel ℓ κ t := by
  have hw := (pwlhe_w_cont ℓ R V hR hV k).1
  have : (fun t : ℝ => regularSolutionL ℓ R V k t * riccatiHankel ℓ κ t) = fun t : ℝ =>
      exp (I * κ * t) * pwlReduced ℓ (clampedPotential R V) (k ^ 2) t *
        ∑ j ∈ Finset.range (ℓ + 1), I ^ j * rhCoeff ℓ j * κ ^ (ℓ - j) * (t : ℂ) ^ (ℓ + 1 - j) :=
    funext fun t => pwlhe_prod_eq ℓ R V k κ t
  rw [this]
  refine ((by fun_prop : Continuous fun t : ℝ => exp (I * κ * t)).mul hw).mul ?_
  exact continuous_finsetSum _ fun j _ => by fun_prop

private lemma pwlhe_integrable (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k κ : ℂ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    IntervalIntegrable (fun s => V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ κ s)
      MeasureTheory.volume 0 r := by
  have hsub : uIcc 0 r ⊆ Icc 0 R := by
    rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2
  have h := (hV.mono hsub).mul (pwlhe_prod_cont ℓ R V hR hV k κ).continuousOn
  refine (h.congr fun s _ => ?_).intervalIntegrable
  simp only [Pi.mul_apply, mul_assoc]

/-- The Wronskian `W(φ_ℓ(k), f_ℓ(κ))` tends to `-(2ℓ+1) a_ℓ i^ℓ` at the origin. -/
private lemma pwlhe_wronskian_origin (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k κ : ℂ) :
    Tendsto (fun r : ℝ => regularSolutionL ℓ R V k r * riccatiHankelDeriv ℓ κ r -
        regularSolutionLDeriv ℓ R V k r * riccatiHankel ℓ κ r) (𝓝[>] 0)
      (𝓝 (-((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ))) := by
  obtain ⟨hw, hwD⟩ := pwlhe_w_cont ℓ R V hR hV k
  set w := pwlReduced ℓ (clampedPotential R V) (k ^ 2) with hwdef
  set wD := pwlReducedDeriv ℓ (clampedPotential R V) (k ^ 2) with hwDdef
  set c : ℕ → ℂ := fun j => I ^ j * rhCoeff ℓ j * κ ^ (ℓ - j) with hc
  set Ψ : ℝ → ℂ := fun r => exp (I * κ * r) * ∑ j ∈ Finset.range (ℓ + 1), c j *
    (w r * (I * κ * (r : ℂ) ^ (ℓ + 1 - j) - (j + ℓ + 1) * (r : ℂ) ^ (ℓ - j)) -
      wD r * (r : ℂ) ^ (ℓ + 1 - j)) with hΨ
  have hΨc : Continuous Ψ := by
    simp only [hΨ]
    refine (by fun_prop : Continuous fun t : ℝ => exp (I * κ * t)).mul ?_
    exact continuous_finsetSum _ fun j _ => by fun_prop
  have hΨ0 : Ψ 0 = -((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ) := by
    simp only [hΨ, ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [Finset.sum_eq_single ℓ]
    · have hw0 : w 0 = 1 := pwlReduced_zero (ℓ := ℓ) _ _
      rw [hw0]
      simp only [hc, Nat.sub_self, pow_zero, Nat.add_sub_cancel_left, pow_one, mul_zero,
        zero_sub, mul_one, sub_zero]
      ring
    · intro j hj hjl
      have h1 : ℓ + 1 - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      have h2 : ℓ - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow h1, zero_pow h2]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) h
  have heq : ∀ r : ℝ, r ≠ 0 → regularSolutionL ℓ R V k r * riccatiHankelDeriv ℓ κ r -
      regularSolutionLDeriv ℓ R V k r * riccatiHankel ℓ κ r = Ψ r := by
    intro r hr
    simp only [hΨ, regularSolutionL, regularSolutionLDeriv, riccatiHankel, riccatiHankelDeriv,
      ← hwdef, ← hwDdef]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjl : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := pwl_pow_inv_pow hr (n := ℓ + 1) (j := j) (by omega)
    have h2 := pwl_pow_inv_pow hr (n := ℓ + 1) (j := j + 1) (by omega)
    have h3 := pwl_pow_inv_pow hr (n := ℓ) (j := j) hjl
    rw [show ℓ + 1 - (j + 1) = ℓ - j by omega] at h2
    linear_combination (exp (I * κ * r) * c j * (w r * I * κ - wD r)) * h1 -
      (exp (I * κ * r) * c j * w r * j) * h2 - (exp (I * κ * r) * c j * w r * (ℓ + 1)) * h3
  have h := (hΨc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hΨ0] at h
  exact h.congr' (eventually_nhdsWithin_of_forall fun r hr => (heq r (ne_of_gt hr)).symm)

/-- **Wronskian integral identity.** For `0 < r ≤ R` and `κ² = k²`,
`W(φ_ℓ(k), f_ℓ(κ))(r) = -(2ℓ+1) a_ℓ i^ℓ - ∫₀ʳ V φ_ℓ(k) f_ℓ(κ)`. -/
theorem regularSolutionL_wronskian_eq (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k κ : ℂ) (hκ : κ ^ 2 = k ^ 2) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolutionL ℓ R V k r * riccatiHankelDeriv ℓ κ r -
        regularSolutionLDeriv ℓ R V k r * riccatiHankel ℓ κ r =
      -((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ) -
        ∫ s in (0 : ℝ)..r, V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ κ s := by
  set Wf : ℝ → ℂ := fun t => regularSolutionL ℓ R V k t * riccatiHankelDeriv ℓ κ t -
    regularSolutionLDeriv ℓ R V k t * riccatiHankel ℓ κ t with hWf
  have hderiv : ∀ t ∈ Ioc 0 R, HasDerivAt Wf
      (-(V t * regularSolutionL ℓ R V k t * riccatiHankel ℓ κ t)) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := regularSolutionL_ode ℓ R V hR.le hV k ht
    obtain ⟨h3, h4⟩ := riccatiHankel_ode ℓ κ ht.1.ne'
    convert (h1.mul h4).sub (h2.mul h3) using 1
    linear_combination (regularSolutionL ℓ R V k t * riccatiHankel ℓ κ t) * hκ
  have hint : IntervalIntegrable
      (fun t => -(V t * regularSolutionL ℓ R V k t * riccatiHankel ℓ κ t))
      MeasureTheory.volume 0 r :=
    (pwlhe_integrable ℓ R V hR.le hV k κ ⟨hr.1.le, hr.2⟩).neg
  have ha := pwlhe_wronskian_origin ℓ R V hR.le hV k κ
  have hb : Tendsto Wf (𝓝[<] r) (𝓝 (Wf r)) :=
    (hderiv r hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1
    (fun t ht => hderiv t ⟨ht.1, ht.2.le.trans hr.2⟩) hint ha hb
  rw [intervalIntegral.integral_neg] at hFTC
  simp only [hWf] at hFTC ⊢
  linear_combination -hFTC

/-- **QA-07.16 · Integral representation of the `ℓ`-wave Jost function.** For `R > 0` and `V`
continuous on `[0, R]`, `F_ℓ(k) = -1 - (1/N) ∫₀ᴿ V φ_ℓ(k) f_ℓ(k)`, `N = (2ℓ + 1) a_ℓ i^ℓ`. -/
theorem jostFunctionL_eq_neg_one_sub_integral (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    jostFunctionL ℓ R V k = -1 -
      (∫ s in (0 : ℝ)..R, V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ k s) /
        ((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ) := by
  have h := regularSolutionL_wronskian_eq ℓ R V hR hV k k rfl ⟨hR, le_rfl⟩
  unfold jostFunctionL
  rw [h, sub_div, neg_div, div_self (pwl_N_ne ℓ)]

/-- Basis decomposition at a point. -/
private lemma pwlhe_rep (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolutionL ℓ R V k r * (2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1)) =
      (-((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ) -
          ∫ s in (0 : ℝ)..r, V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ k s) *
          riccatiHankel ℓ (-k) r -
        (-((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ) - ∫ s in (0 : ℝ)..r, V s *
          regularSolutionL ℓ R V k s * riccatiHankel ℓ (-k) s) * riccatiHankel ℓ k r := by
  have h1 := regularSolutionL_wronskian_eq ℓ R V hR hV k k rfl hr
  have h2 := regularSolutionL_wronskian_eq ℓ R V hR hV k (-k) (by ring) hr
  have hext := riccatiHankel_wronskian ℓ k hr.1
  rw [← h1, ← h2]
  linear_combination (-(regularSolutionL ℓ R V k r)) * hext

/-- **QA-07.17 · Green-function Volterra equation for the `ℓ`-wave regular solution.** For
`R > 0`, `V` continuous on `[0, R]`, `k ≠ 0` and `0 < r ≤ R`,
`φ_ℓ(k, r) = φ_ℓ⁰(k, r) + ∫₀ʳ G(r, s) V(s) φ_ℓ(k, s) ds` with the free regular solution
`freeRegularSolutionL` and the free Green function `freeGreenL`. -/
theorem regularSolutionL_volterra (ℓ : ℕ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolutionL ℓ R V k r = freeRegularSolutionL ℓ k r +
      ∫ s in (0 : ℝ)..r, freeGreenL ℓ k r s * V s * regularSolutionL ℓ R V k s := by
  have hW : (2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ hk)
  have hrep := pwlhe_rep ℓ R V hR hV k hr
  have hrI : r ∈ Icc 0 R := ⟨hr.1.le, hr.2⟩
  have hint1 := pwlhe_integrable ℓ R V hR.le hV k (-k) hrI
  have hint2 := pwlhe_integrable ℓ R V hR.le hV k k hrI
  have hfun : (fun s => freeGreenL ℓ k r s * V s * regularSolutionL ℓ R V k s) = fun s =>
      riccatiHankel ℓ k r / (2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1)) *
          (V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ (-k) s) -
        riccatiHankel ℓ (-k) r / (2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1)) *
          (V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ k s) := by
    funext s
    unfold freeGreenL
    ring
  rw [hfun, intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [← mul_div_cancel_right₀ (regularSolutionL ℓ R V k r) hW, hrep]
  unfold freeRegularSolutionL
  field_simp
  ring

/-! ### High energy: a `k`-uniform bound on `φ_ℓ` -/

/-- Small-`r` bound from the rescaled Volterra equation: if `r‖k‖ ≤ 1` and `B ≤ ‖k‖²`, then
`‖φ_ℓ(k, r)‖ ≤ 3 r^{ℓ+1}` (`ℓ ≥ 1`). -/
private lemma pwlhe_small (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hkB : B ≤ ‖k‖ ^ 2) {r : ℝ} (hr : r ∈ Icc 0 R) (hrk : r * ‖k‖ ≤ 1) :
    ‖regularSolutionL ℓ R V k r‖ ≤ 3 * r ^ (ℓ + 1) := by
  set w := pwlReduced ℓ (clampedPotential R V) (k ^ 2) with hw
  have hwc : Continuous w := (pwlhe_w_cont ℓ R V hR hV k).1
  obtain ⟨r₁, hr₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hr.1⟩
    hwc.norm.continuousOn
  set m := ‖w r₁‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  have hle : ∀ t ∈ Icc 0 r, ‖w t‖ ≤ m := fun t ht => hmax ht
  have hr₁R : r₁ ∈ Icc 0 R := ⟨hr₁.1, hr₁.2.trans hr.2⟩
  have hvol := (regularSolutionL_reduced_volterra ℓ R V hR hV k).2.1 r₁ hr₁R
  rw [← hw] at hvol
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR⟩)
  have hBk0 : 0 ≤ B + ‖k‖ ^ 2 := by positivity
  have hl3 : (3 : ℝ) ≤ 2 * ℓ + 1 := by
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hC : ∀ t ∈ Ι (0 : ℝ) 1, ‖pwlKernel ℓ t * ((V (r₁ * t) - k ^ 2) * w (r₁ * t))‖ ≤
      1 / 3 * ((B + ‖k‖ ^ 2) * m) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have hrt : r₁ * t ∈ Icc 0 r :=
      ⟨mul_nonneg hr₁.1 ht0, (mul_le_of_le_one_right hr₁.1 ht.2).trans hr₁.2⟩
    have hrtR : r₁ * t ∈ Icc 0 R := ⟨hrt.1, hrt.2.trans hr.2⟩
    have ht4 : t ^ (2 * ℓ + 2) ≤ t := pow_le_of_le_one ht0 ht.2 (by omega)
    have ht5 : 0 ≤ t ^ (2 * ℓ + 2) := pow_nonneg ht0 _
    have hK : ‖pwlKernel ℓ t‖ ≤ 1 / 3 := by
      unfold pwlKernel
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        apply div_nonneg (by linarith) (by linarith))]
      rw [div_le_iff₀ (by linarith)]
      nlinarith [ht.2]
    rw [norm_mul, norm_mul]
    have hVk : ‖V (r₁ * t) - k ^ 2‖ ≤ B + ‖k‖ ^ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow]; exact add_le_add (hB _ hrtR) le_rfl)
    have h1 := hle _ hrt
    exact mul_le_mul hK (mul_le_mul hVk h1 (norm_nonneg _) hBk0) (by positivity) (by norm_num)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hC
  rw [sub_zero, abs_one, mul_one] at hint
  have hX : r₁ ^ 2 * (B + ‖k‖ ^ 2) ≤ 2 := by
    have h1 : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁.1 hr₁.2 2
    have h2 : r ^ 2 * ‖k‖ ^ 2 ≤ 1 := by
      have : (r * ‖k‖) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hr.1 (norm_nonneg _)) hrk
      nlinarith
    nlinarith [sq_nonneg r₁, sq_nonneg r]
  have hmle : m ≤ 3 := by
    have hwr : ‖w r₁‖ ≤ 1 + r₁ ^ 2 * (1 / 3 * ((B + ‖k‖ ^ 2) * m)) := by
      rw [congrArg norm hvol]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      gcongr
    rw [← hm] at hwr
    nlinarith [mul_le_mul_of_nonneg_right hX hm0]
  have hφ : regularSolutionL ℓ R V k r = (r : ℂ) ^ (ℓ + 1) * w r := rfl
  rw [hφ, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1]
  have := hle r ⟨hr.1, le_rfl⟩
  have : 0 ≤ r ^ (ℓ + 1) := pow_nonneg hr.1 _
  nlinarith

/-- **`k`-uniform bound on the `ℓ`-wave regular solution (`ℓ ≥ 1`).** For `R > 0` and
`V` continuous on `[0, R]` there are constants `C`, `K₀ > 0` such that for `Im k ≥ 0`,
`‖k‖ ≥ K₀` and `0 < s ≤ R`, `‖φ_ℓ(k, s)‖ (‖k‖ + 1/s)^ℓ ≤ (C/‖k‖) e^{Im k · s}`. -/
theorem regularSolutionL_norm_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ k : ℂ, 0 ≤ k.im → K₀ ≤ ‖k‖ → ∀ s ∈ Ioc 0 R,
      ‖regularSolutionL ℓ R V k s‖ * (‖k‖ + 1 / s) ^ ℓ ≤ C / ‖k‖ * Real.exp (k.im * s) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR.le⟩)
  obtain ⟨A, hA0, hA⟩ := rh_norm_le ℓ
  set A1 := A + 1 with hA1
  have hA1 : 1 ≤ A1 := by linarith
  have hAb : ∀ (k : ℂ) (s : ℝ), 0 < s →
      ‖riccatiHankel ℓ k s‖ ≤ A1 * Real.exp (-(k.im * s)) * (‖k‖ + 1 / s) ^ ℓ := by
    intro k s hs
    refine (hA k s hs).1.trans ?_
    gcongr; linarith
  set N0 := ‖((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ : ℂ)‖ with hN0
  set T : ℝ := 2 ^ ℓ with hT
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  set C := 3 * T + 2 * A1 * T ^ 2 * N0 + 6 * A1 ^ 2 * T ^ 3 * B * R with hC
  set K₀ := max (max 1 (1 / R)) (max B (2 * A1 ^ 2 * T ^ 2 * B * R)) with hK₀
  refine ⟨C, K₀, lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro k hk hkK s hs
  set K := ‖k‖ with hKdef
  have hK1 : 1 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hkK
  have hK : 0 < K := by linarith
  have hk0 : k ≠ 0 := norm_pos_iff.mp hK
  have hRK : 1 / R ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hkK
  have hBK : B ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hkK
  have hABRK : 2 * A1 ^ 2 * T ^ 2 * B * R ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hkK
  have hkB : B ≤ K ^ 2 := hBK.trans (le_self_pow₀ hK1 (by norm_num))
  set y := k.im with hy
  set φ := regularSolutionL ℓ R V k with hφdef
  have haR : 1 / K ≤ R := by
    rw [div_le_iff₀ hK]; rw [div_le_iff₀ hR] at hRK; linarith
  have hφc : Continuous φ :=
    Continuous.comp (g := fun p : ℂ × ℝ => regularSolutionL ℓ R V p.1 p.2)
      (f := fun r : ℝ => ((k, r) : ℂ × ℝ))
      (regularSolutionL_differentiable ℓ R V hR.le hV 0).2.2.1 (continuous_const.prodMk continuous_id)
  let ψ : ℝ → ℝ := fun t => ‖φ t‖ * Real.exp (-(y * t))
  have hψc : Continuous ψ := by fun_prop
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨R, haR, le_rfl⟩ hψc.continuousOn
  set M := ψ r₀ with hM
  have hM0 : 0 ≤ M := by positivity
  have hr₀pos : 0 < r₀ := lt_of_lt_of_le (by positivity) hr₀.1
  have hr₀K : 1 ≤ r₀ * K := by
    have := hr₀.1; rw [div_le_iff₀ hK] at this; linarith
  set Kl := K ^ ℓ with hKldef
  have hKl : 0 < Kl := by positivity
  -- the pointwise bound `‖φ t‖ (K + 1/t)^ℓ ≤ P e^{yt}`
  set P := 3 * T / K + T * Kl * M with hPdef
  have hP : ∀ t ∈ Ioc 0 R, ‖φ t‖ * (K + 1 / t) ^ ℓ ≤ P * Real.exp (y * t) := by
    intro t ht
    have ht0 := ht.1
    have hE1 : 1 ≤ Real.exp (y * t) := Real.one_le_exp (mul_nonneg hk ht0.le)
    have hP0 : 0 ≤ P := by positivity
    by_cases htK : t * K ≤ 1
    · have hsmall := pwlhe_small ℓ hℓ R V hR.le hV B hB k hkB ⟨ht0.le, ht.2⟩ htK
      have htle : t ≤ 1 / K := by rw [le_div_iff₀ hK]; linarith
      have h2t : K + 1 / t ≤ 2 / t := by
        have : K ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
        rw [show 2 / t = 1 / t + 1 / t by ring]; linarith
      have h1 : ‖φ t‖ * (K + 1 / t) ^ ℓ ≤ 3 * t ^ (ℓ + 1) * (2 / t) ^ ℓ := by
        gcongr
      have h3 : 3 * t ^ (ℓ + 1) * (2 / t) ^ ℓ = 3 * T * t := by
        rw [div_pow, hT]; field_simp; ring
      have h4 : 3 * T * t ≤ 3 * T / K := by
        rw [show 3 * T / K = 3 * T * (1 / K) by ring]
        exact mul_le_mul_of_nonneg_left htle (by positivity)
      have h5 : 3 * T / K ≤ P := by
        have : 0 ≤ T * Kl * M := by positivity
        linarith
      calc ‖φ t‖ * (K + 1 / t) ^ ℓ ≤ P := by linarith
        _ ≤ P * Real.exp (y * t) := le_mul_of_one_le_right hP0 hE1
    · push Not at htK
      have htI : t ∈ Icc (1 / K) R := ⟨by rw [div_le_iff₀ hK]; linarith, ht.2⟩
      have hψt : ψ t ≤ M := hmax htI
      have hφt : ‖φ t‖ ≤ M * Real.exp (y * t) := by
        have : ‖φ t‖ = ψ t * Real.exp (y * t) := by
          simp only [ψ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [this]; exact mul_le_mul_of_nonneg_right hψt (Real.exp_pos _).le
      have h1t : 1 / t ≤ K := by rw [div_le_iff₀ ht0]; linarith
      have hpow : (K + 1 / t) ^ ℓ ≤ T * Kl := by
        calc (K + 1 / t) ^ ℓ ≤ (2 * K) ^ ℓ := by gcongr; linarith
          _ = T * Kl := by rw [mul_pow]
      calc ‖φ t‖ * (K + 1 / t) ^ ℓ ≤ M * Real.exp (y * t) * (T * Kl) := by gcongr
        _ = T * Kl * M * Real.exp (y * t) := by ring
        _ ≤ P * Real.exp (y * t) := by
            gcongr; have : 0 ≤ 3 * T / K := by positivity
            linarith
  have hP0 : 0 ≤ P := by positivity
  -- integral bounds at `r₀`
  have hr₀I : r₀ ∈ Ioc 0 R := ⟨hr₀pos, hr₀.2⟩
  have hI2 : ‖∫ s in (0 : ℝ)..r₀, V s * φ s * riccatiHankel ℓ k s‖ ≤ B * A1 * P * R := by
    have hC2 : ∀ t ∈ Ι (0 : ℝ) r₀, ‖V t * φ t * riccatiHankel ℓ k t‖ ≤ B * A1 * P := by
      intro t ht
      rw [Set.uIoc_of_le hr₀pos.le] at ht
      have htR : t ∈ Ioc 0 R := ⟨ht.1, ht.2.trans hr₀.2⟩
      have hext := hAb k t ht.1
      rw [← hy] at hext
      rw [norm_mul, norm_mul]
      calc ‖V t‖ * ‖φ t‖ * ‖riccatiHankel ℓ k t‖
          ≤ B * ‖φ t‖ * (A1 * Real.exp (-(y * t)) * (K + 1 / t) ^ ℓ) := by
            gcongr; exact hB t ⟨ht.1.le, htR.2⟩
        _ = B * A1 * Real.exp (-(y * t)) * (‖φ t‖ * (K + 1 / t) ^ ℓ) := by ring
        _ ≤ B * A1 * Real.exp (-(y * t)) * (P * Real.exp (y * t)) := by
            refine mul_le_mul_of_nonneg_left (hP t htR) ?_; positivity
        _ = B * A1 * P := by
            rw [show B * A1 * Real.exp (-(y * t)) * (P * Real.exp (y * t)) =
              B * A1 * P * (Real.exp (-(y * t)) * Real.exp (y * t)) by ring, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, mul_one]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hC2).trans ?_
    rw [sub_zero, abs_of_pos hr₀pos]
    exact mul_le_mul_of_nonneg_left hr₀.2 (by positivity)
  have hI1 : ‖∫ s in (0 : ℝ)..r₀, V s * φ s * riccatiHankel ℓ (-k) s‖ ≤
      B * A1 * P * Real.exp (y * r₀) ^ 2 * R := by
    have hC1 : ∀ t ∈ Ι (0 : ℝ) r₀, ‖V t * φ t * riccatiHankel ℓ (-k) t‖ ≤
        B * A1 * P * Real.exp (y * r₀) ^ 2 := by
      intro t ht
      rw [Set.uIoc_of_le hr₀pos.le] at ht
      have htR : t ∈ Ioc 0 R := ⟨ht.1, ht.2.trans hr₀.2⟩
      have hext := hAb (-k) t ht.1
      rw [norm_neg, Complex.neg_im, neg_mul, neg_neg, ← hy] at hext
      have hexp : Real.exp (y * t) ≤ Real.exp (y * r₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)
      rw [norm_mul, norm_mul]
      calc ‖V t‖ * ‖φ t‖ * ‖riccatiHankel ℓ (-k) t‖
          ≤ B * ‖φ t‖ * (A1 * Real.exp (y * t) * (K + 1 / t) ^ ℓ) := by
            gcongr; exact hB t ⟨ht.1.le, htR.2⟩
        _ = B * A1 * Real.exp (y * t) * (‖φ t‖ * (K + 1 / t) ^ ℓ) := by ring
        _ ≤ B * A1 * Real.exp (y * t) * (P * Real.exp (y * t)) := by
            refine mul_le_mul_of_nonneg_left (hP t htR) ?_; positivity
        _ = B * A1 * P * Real.exp (y * t) ^ 2 := by ring
        _ ≤ B * A1 * P * Real.exp (y * r₀) ^ 2 := by gcongr
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hC1).trans ?_
    rw [sub_zero, abs_of_pos hr₀pos]
    exact mul_le_mul_of_nonneg_left hr₀.2 (by positivity)
  -- the representation at `r₀`
  have hrep := pwlhe_rep ℓ R V hR hV k hr₀I
  set Ep := Real.exp (y * r₀) with hEp
  set Em := Real.exp (-(y * r₀)) with hEm
  have hEE : Em * Ep = 1 := by rw [hEm, hEp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hEm1 : Em ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk hr₀pos.le))
  have hEm0 : 0 < Em := Real.exp_pos _
  have hEp0 : 0 < Ep := Real.exp_pos _
  have h1r : 1 / r₀ ≤ K := by rw [div_le_iff₀ hr₀pos]; linarith
  have hpow0 : (K + 1 / r₀) ^ ℓ ≤ T * Kl := by
    calc (K + 1 / r₀) ^ ℓ ≤ (2 * K) ^ ℓ := by gcongr; linarith
      _ = T * Kl := by rw [mul_pow]
  have hu1 : ‖riccatiHankel ℓ (-k) r₀‖ ≤ A1 * Ep * (T * Kl) := by
    have h := hAb (-k) r₀ hr₀pos
    rw [norm_neg, Complex.neg_im, neg_mul, neg_neg, ← hy] at h
    exact h.trans (by gcongr)
  have hu2 : ‖riccatiHankel ℓ k r₀‖ ≤ A1 * Em * (T * Kl) := by
    have h := hAb k r₀ hr₀pos
    rw [← hy] at h
    exact h.trans (by gcongr)
  have hnormW : ‖(2 * I * (-1) ^ ℓ * k ^ (2 * ℓ + 1) : ℂ)‖ = 2 * (K * Kl * Kl) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_I, norm_pow,
      Complex.norm_two, ← hKdef, hKldef]
    ring
  have hmain : ‖φ r₀‖ * (2 * (K * Kl * Kl)) ≤ (N0 + B * A1 * P * R) * (A1 * Ep * (T * Kl)) +
      (N0 + B * A1 * P * Ep ^ 2 * R) * (A1 * Em * (T * Kl)) := by
    rw [← hnormW, ← norm_mul, hrep]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) hu1 (norm_nonneg _) (by positivity)
      rw [norm_neg, ← hN0]; linarith
    · rw [norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) hu2 (norm_nonneg _) (by positivity)
      rw [norm_neg, ← hN0]; linarith
  have hMφ : M = ‖φ r₀‖ * Em := rfl
  have hN00 : 0 ≤ N0 := norm_nonneg _
  have hq : 0 ≤ B * A1 * P * R := by positivity
  -- multiply by `Em`
  have hmain2 : M * (K * Kl * Kl) ≤ (N0 + B * A1 * P * R) * (A1 * (T * Kl)) := by
    have h := mul_le_mul_of_nonneg_right hmain hEm0.le
    have hE2 : Em ^ 2 ≤ 1 := pow_le_one₀ hEm0.le hEm1
    have hexp : ((N0 + B * A1 * P * R) * (A1 * Ep * (T * Kl)) +
        (N0 + B * A1 * P * Ep ^ 2 * R) * (A1 * Em * (T * Kl))) * Em =
        (N0 + B * A1 * P * R) * (A1 * (T * Kl)) +
          (N0 * Em ^ 2 + B * A1 * P * R) * (A1 * (T * Kl)) := by
      have : Ep * Em = 1 := by rw [mul_comm]; exact hEE
      linear_combination (A1 * T * Kl * (N0 + B * A1 * P * R) + A1 * T * Kl * B * A1 * P * R * Ep * Em +
        A1 * T * Kl * B * A1 * P * R) * this
    rw [hexp] at h
    have hNE : N0 * Em ^ 2 ≤ N0 := by
      have := mul_le_mul_of_nonneg_left hE2 hN00
      rwa [mul_one] at this
    have : (N0 * Em ^ 2 + B * A1 * P * R) * (A1 * (T * Kl)) ≤
        (N0 + B * A1 * P * R) * (A1 * (T * Kl)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : M * (K * Kl * Kl) * 2 ≤ (N0 + B * A1 * P * R) * (A1 * (T * Kl)) * 2 := by
      calc M * (K * Kl * Kl) * 2 = ‖φ r₀‖ * (2 * (K * Kl * Kl)) * Em := by rw [hMφ]; ring
        _ ≤ _ := h
        _ ≤ _ := by linarith
    linarith
  -- solve for `Z = Kl M`
  set Z := Kl * M with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hKZ : K * Z ≤ A1 * T * N0 + A1 ^ 2 * T * B * R * (3 * T / K) +
      A1 ^ 2 * T * B * R * T * Z := by
    have hP' : P = 3 * T / K + T * Z := by rw [hPdef, hZ]; ring
    rw [hP'] at hmain2
    have e1 : M * (K * Kl * Kl) = K * Z * Kl := by rw [hZ]; ring
    have e2 : (N0 + B * A1 * (3 * T / K + T * Z) * R) * (A1 * (T * Kl)) =
        (A1 * T * N0 + A1 ^ 2 * T * B * R * (3 * T / K) + A1 ^ 2 * T * B * R * T * Z) * Kl := by
      ring
    have h1 : K * Z * Kl ≤ (A1 * T * N0 + A1 ^ 2 * T * B * R * (3 * T / K) +
        A1 ^ 2 * T * B * R * T * Z) * Kl := by
      rw [← e1, ← e2]; exact hmain2
    exact le_of_mul_le_mul_right h1 hKl
  have hhalf : A1 ^ 2 * T * B * R * T ≤ K / 2 := by
    have : A1 ^ 2 * T * B * R * T = A1 ^ 2 * T ^ 2 * B * R := by ring
    linarith
  have hZle : Z ≤ 2 * A1 * T * N0 / K + 6 * A1 ^ 2 * T ^ 2 * B * R / K ^ 2 := by
    have h3 : A1 ^ 2 * T * B * R * T * Z ≤ K / 2 * Z := mul_le_mul_of_nonneg_right hhalf hZ0
    have h4 : K * Z / 2 ≤ A1 * T * N0 + A1 ^ 2 * T * B * R * (3 * T / K) := by linarith
    have h5 : Z ≤ 2 * (A1 * T * N0 + A1 ^ 2 * T * B * R * (3 * T / K)) / K := by
      rw [le_div_iff₀ hK]; linarith
    have h6 : 2 * (A1 * T * N0 + A1 ^ 2 * T * B * R * (3 * T / K)) / K =
        2 * A1 * T * N0 / K + 6 * A1 ^ 2 * T ^ 2 * B * R / K ^ 2 := by
      field_simp; ring
    linarith
  have hPle : P ≤ C / K := by
    have hP' : P = 3 * T / K + T * Z := by rw [hPdef, hZ]; ring
    have hK2 : 6 * A1 ^ 2 * T ^ 3 * B * R / K ^ 2 ≤ 6 * A1 ^ 2 * T ^ 3 * B * R / K := by
      exact div_le_div_of_nonneg_left (by positivity) hK (le_self_pow₀ hK1 (by norm_num))
    calc P = 3 * T / K + T * Z := hP'
      _ ≤ 3 * T / K + T * (2 * A1 * T * N0 / K + 6 * A1 ^ 2 * T ^ 2 * B * R / K ^ 2) := by gcongr
      _ = 3 * T / K + 2 * A1 * T ^ 2 * N0 / K + 6 * A1 ^ 2 * T ^ 3 * B * R / K ^ 2 := by ring
      _ ≤ 3 * T / K + 2 * A1 * T ^ 2 * N0 / K + 6 * A1 ^ 2 * T ^ 3 * B * R / K := by linarith
      _ = C / K := by rw [hC]; ring
  calc ‖φ s‖ * (K + 1 / s) ^ ℓ ≤ P * Real.exp (y * s) := hP s hs
    _ ≤ C / K * Real.exp (y * s) := mul_le_mul_of_nonneg_right hPle (Real.exp_pos _).le

/-! ### High energy: the limit and Levinson's theorem -/

/-- **QA-07.18 · High-energy rate for the `ℓ`-wave Jost function (`ℓ ≥ 1`).** There are
constants `C`, `K₀` such that `‖F_ℓ(k) + 1‖ ≤ C / ‖k‖` for `Im k ≥ 0` and `‖k‖ ≥ K₀`. -/
theorem jostFunctionL_add_one_norm_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ k : ℂ, 0 ≤ k.im → K₀ ≤ ‖k‖ →
      ‖jostFunctionL ℓ R V k + 1‖ ≤ C / ‖k‖ := by
  obtain ⟨C, K₀, hK₀, hb⟩ := regularSolutionL_norm_le ℓ hℓ R V hR hV
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR.le⟩)
  obtain ⟨A, hA0, hA⟩ := rh_norm_le ℓ
  set N0 := ‖((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ : ℂ)‖ with hN0
  have hN0pos : 0 < N0 := norm_pos_iff.mpr (pwl_N_ne ℓ)
  refine ⟨B * A * C * R / N0, K₀, hK₀, fun k hk hkK => ?_⟩
  have hK : 0 < ‖k‖ := hK₀.trans_le hkK
  have hF : jostFunctionL ℓ R V k + 1 =
      -(∫ s in (0 : ℝ)..R, V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ k s) /
        ((2 * ℓ + 1) * rhCoeff ℓ ℓ * I ^ ℓ) := by
    rw [jostFunctionL_eq_neg_one_sub_integral ℓ R V hR hV k]; ring
  rw [hF, norm_div, norm_neg, ← hN0]
  have hC0 : 0 ≤ C := by
    have h := hb k hk hkK R ⟨hR, le_rfl⟩
    have h1 : 0 ≤ ‖regularSolutionL ℓ R V k R‖ * (‖k‖ + 1 / R) ^ ℓ := by positivity
    have h2 : 0 ≤ C / ‖k‖ * Real.exp (k.im * R) := h1.trans h
    have := Real.exp_pos (k.im * R)
    have h3 : 0 ≤ C / ‖k‖ := nonneg_of_mul_nonneg_left h2 this
    exact (div_nonneg_iff.mp h3).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hK))
  have hCi : ∀ t ∈ Ι (0 : ℝ) R, ‖V t * regularSolutionL ℓ R V k t * riccatiHankel ℓ k t‖ ≤
      B * A * (C / ‖k‖) := by
    intro t ht
    rw [Set.uIoc_of_le hR.le] at ht
    have hext := (hA k t ht.1).1
    have hφ := hb k hk hkK t ht
    rw [norm_mul, norm_mul]
    calc ‖V t‖ * ‖regularSolutionL ℓ R V k t‖ * ‖riccatiHankel ℓ k t‖
        ≤ B * ‖regularSolutionL ℓ R V k t‖ *
            (A * Real.exp (-(k.im * t)) * (‖k‖ + 1 / t) ^ ℓ) := by
          gcongr; exact hB t ⟨ht.1.le, ht.2⟩
      _ = B * A * Real.exp (-(k.im * t)) *
            (‖regularSolutionL ℓ R V k t‖ * (‖k‖ + 1 / t) ^ ℓ) := by ring
      _ ≤ B * A * Real.exp (-(k.im * t)) * (C / ‖k‖ * Real.exp (k.im * t)) :=
          mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = B * A * (C / ‖k‖) := by
          rw [show B * A * Real.exp (-(k.im * t)) * (C / ‖k‖ * Real.exp (k.im * t)) =
            B * A * (C / ‖k‖) * (Real.exp (-(k.im * t)) * Real.exp (k.im * t)) by ring,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hCi
  rw [sub_zero, abs_of_pos hR] at hint
  calc ‖∫ s in (0 : ℝ)..R, V s * regularSolutionL ℓ R V k s * riccatiHankel ℓ k s‖ / N0
      ≤ B * A * (C / ‖k‖) * R / N0 := by gcongr
    _ = B * A * C * R / N0 / ‖k‖ := by field_simp

/-- **QA-07.19 · High-energy limit of the `ℓ`-wave Jost function (`ℓ ≥ 1`).** `F_ℓ(k) → -1` as
`|k| → ∞` within the closed upper half-plane. -/
theorem jostFunctionL_tendsto_neg_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) :
    Tendsto (jostFunctionL ℓ R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  obtain ⟨C, K₀, hK₀, hb⟩ := jostFunctionL_add_one_norm_le ℓ hℓ R V hR hV
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : Tendsto (fun k : ℂ => ‖k‖) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hlim : Tendsto (fun k : ℂ => C / ‖k‖)
      (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 0) := by
    simpa [div_eq_mul_inv] using hnorm.inv_tendsto_atTop.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ k in Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}, K₀ ≤ ‖k‖ :=
    hnorm.eventually (eventually_ge_atTop _)
  filter_upwards [hev, mem_inf_of_right (mem_principal_self _)] with k hkn hkim
  rw [sub_neg_eq_add]
  exact hb k hkim hkn

/-- **QA-07.20 · Levinson's theorem for every partial wave `ℓ ≥ 1` and a compactly supported
potential.** For `ℓ ≥ 1`, `R > 0` and a real potential continuous on `[0, R]`, every continuous
argument `θ` of the `ℓ`-wave Jost function on `(0, ∞)` has limits at `0+` and `+∞`, and
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F_ℓ(k) = 0}`: the number of bound states, a zero-energy state
counting as one. No property of `F_ℓ` is assumed. -/
theorem jostFunctionL_levinson_unconditional (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (V : ℝ → ℂ)
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionL ℓ R V k = ‖jostFunctionL ℓ R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunctionL ℓ R V k = 0} : ℝ) :=
  jostFunctionL_levinson_of_tendsto ℓ hℓ R V hR hV hReal
    (jostFunctionL_tendsto_neg_one ℓ hℓ R V hR hV) θ hθc hθ

end Coelestis.AdvancedQuantum
