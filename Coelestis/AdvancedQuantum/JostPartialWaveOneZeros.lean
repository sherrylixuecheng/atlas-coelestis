import Coelestis.AdvancedQuantum.JostPartialWaveOne

/-!
# QA-07 · Upper-half-plane zeros of the `ℓ = 1` Jost function

**Theory.** For the `p`-wave radial equation `-φ'' + (2/r² + V) φ = k² φ` with a real potential
supported in `[0, R]`, the zeros of the `ℓ = 1` Jost function `F₁` (`jostFunction1_differentiable`) in the open upper
half-plane are the bound states: they lie on the imaginary axis `k = iκ`, with binding energy
`κ² < max |V|`; each is simple; and there are finitely many. These are two of the three remaining
hypotheses of the conditional `ℓ = 1` Levinson count `jostFunction1_levinson`, which therefore holds assuming only
the high-energy limit `F₁ → -1` (`jostFunction1_levinson_of_tendsto`).

**Setting and assumptions.** `0 < R`; `V : ℝ → ℂ` continuous on `[0, R]` and real there
(`(V r).im = 0`). Values of `V` outside `[0, R]` are not used.

**Proof sketch.** All arguments use only the energy Wronskian
`φ_{k₁}(R) φ'_{k₂}(R) - φ'_{k₁}(R) φ_{k₂}(R) = (k₁² - k₂²) ∫₀ᴿ φ_{k₁} φ_{k₂}` (boundary term at `0`
vanishes since `φ ~ r²`), the reflection `conj φ_k = φ_{k̄}` and the explicit exterior solution
`f₁ = e^{ikr}(k + i/r)`. Write `a = φ_k(R)`, `c = k + i/R`; a zero means
`a · i(kc - 1/R²) = φ'_k(R) c`.
* *Imaginary axis.* With `k₁ = k̄`, `k₂ = k`, the Wronskian and the zero condition give
  `2 Re k · (|a|² (|c|² - 1/R²) + 2 Im k · ‖φ_k‖² |c|²) = 0`; the bracket is positive for
  `Im k > 0`, so `Re k = 0`.
* *Simplicity.* Differentiating the Wronskian with `k₁ = k` at `k₂ = k` and the product rule give
  `a f₁(R) · 3i F₁'(k) = 2k ∫φ_k² f₁(R)² + a² (f₁ ∂ₖf₁' - f₁' ∂ₖf₁)(R)`. At `k = iκ`, where `φ` is
  real, this equals `-i e^{-2κR} (2κ ∫φ² (κ + 1/R)² + a² (κ² + 2κ/R)) ≠ 0`.
* *Energy bound.* `g = Re(φ̄ φ')` has `g' = |φ'|² + (2/r² + V + κ²)|φ|²`, nonnegative when
  `κ² ≥ max|V|` and positive near `0`, so `g(R) > 0`; but the zero condition gives
  `g(R) = -|a|² (κ² + κ/R + 1/R²)/(κ + 1/R) ≤ 0`.
* *Finiteness.* The zeros lie in a compact disc, `F₁` is entire and `F₁(1) ≠ 0` (`jostFunction1_ne_zero_of_pos`); an
  infinite set of zeros would accumulate, so `F₁ ≡ 0` by the identity theorem.

**Not covered.** The high-energy limit `F₁ → -1` in the closed upper half-plane, still a
hypothesis of `jostFunction1_levinson_of_tendsto`; general `ℓ ≥ 2`; potentials without compact support.

Catalogue: partial QA-07 (unnumbered `jostFunction1_upper_zero_bound_state`, `jostFunction1_upper_zero_simple`, `jostFunction1_upper_zeros_finite`, `jostFunction1_levinson_of_tendsto`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum


/-! ### Reality of the regular solution (copied from `JostPartialWaveOne`, where it is private) -/

private lemma pw1z_term_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) :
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
      simp only [pw1z_term_conj hReal n E (r * t), map_mul, map_sub, hReal, pw1Kernel, conj_ofReal]

private lemma pw1z_reduced_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) (E : ℂ) (r : ℝ) :
    pw1Reduced W (conj E) r = conj (pw1Reduced W E r) := by
  rw [pw1Reduced, pw1Reduced, Complex.conj_tsum]
  exact tsum_congr fun n => pw1z_term_conj hReal n E r

private lemma pw1z_reducedDeriv_conj {W : ℝ → ℂ} (hReal : ∀ s, conj (W s) = W s) (E : ℂ)
    (r : ℝ) : pw1ReducedDeriv W (conj E) r = conj (pw1ReducedDeriv W E r) := by
  unfold pw1ReducedDeriv
  rw [map_mul, conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  congr 1
  funext t
  simp [pw1z_reduced_conj hReal E (r * t), hReal]

private lemma pw1z_clamped_conj {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (s : ℝ) :
    conj (clampedPotential R V s) = clampedPotential R V s :=
  Complex.conj_eq_iff_im.mpr (hReal _ (clampedPotential_arg_mem hR s))

/-! ### Generic hypotheses on a regular solution of the `ℓ = 1` equation -/

/-- The properties of the `ℓ = 1` regular solution used below. -/
private structure PW1Hyp (R : ℝ) (V : ℝ → ℂ) (φ φd : ℂ → ℝ → ℂ) : Prop where
  pos : 0 < R
  real : ∀ r ∈ Icc 0 R, (V r).im = 0
  cont : Continuous fun p : ℂ × ℝ => φ p.1 p.2
  contd : Continuous fun p : ℂ × ℝ => φd p.1 p.2
  ode : ∀ k : ℂ, ∀ r ∈ Ioc 0 R, HasDerivAt (φ k) (φd k r) r ∧
    HasDerivAt (φd k) ((2 / (r : ℂ) ^ 2 + V r - k ^ 2) * φ k r) r
  zero : ∀ k, φ k 0 = 0 ∧ φd k 0 = 0
  origin : ∀ k, Tendsto (fun r : ℝ => φ k r / (r : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 1)
  cnj : ∀ k r, conj (φ k r) = φ (conj k) r
  cnjd : ∀ k r, conj (φd k r) = φd (conj k) r
  even : ∀ k r, φ (-k) r = φ k r
  diff : ∀ r, Differentiable ℂ fun k => φ k r
  diffd : ∀ r, Differentiable ℂ fun k => φd k r

/-- The Jost function built from `φ`. -/
private noncomputable def pw1zJost (R : ℝ) (φ φd : ℂ → ℝ → ℂ) (k : ℂ) : ℂ :=
  (φ k R * exteriorSolution1Deriv k R - φd k R * exteriorSolution1 k R) / (3 * I)

variable {R : ℝ} {V : ℝ → ℂ} {φ φd : ℂ → ℝ → ℂ}

private lemma PW1Hyp.cont_r (h : PW1Hyp R V φ φd) (k : ℂ) : Continuous (φ k) :=
  h.cont.comp (continuous_const.prodMk continuous_id)

private lemma PW1Hyp.contd_r (h : PW1Hyp R V φ φd) (k : ℂ) : Continuous (φd k) :=
  h.contd.comp (continuous_const.prodMk continuous_id)

/-- Energy Wronskian at the edge. -/
private lemma PW1Hyp.wronskian (h : PW1Hyp R V φ φd) (k₁ k₂ : ℂ) :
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
    rw [(h.zero k₁).1, (h.zero k₂).1]; ring
  rw [h0, sub_zero] at key
  exact key.symm

/-- Near the origin the regular solution does not vanish. -/
private lemma PW1Hyp.ne_zero_near (h : PW1Hyp R V φ φd) (k : ℂ) :
    ∃ δ, 0 < δ ∧ δ ≤ R ∧ ∀ r ∈ Ioo 0 δ, φ k r ≠ 0 := by
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), φ k r / (r : ℂ) ^ 2 ≠ 0 :=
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
private lemma PW1Hyp.norm_integral_pos (h : PW1Hyp R V φ φd) (k : ℂ) :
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

private lemma PW1Hyp.integral_conj (h : PW1Hyp R V φ φd) (k : ℂ) :
    (∫ x in (0 : ℝ)..R, φ (conj k) x * φ k x) = ((∫ x in (0 : ℝ)..R, normSq (φ k x) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext x
  rw [normSq_eq_conj_mul_self, h.cnj]

/-- The edge value `e = f₁(k, R)` is nonzero in the open upper half-plane. -/
private lemma pw1z_ext_ne_zero {k : ℂ} (hk : 0 < k.im) {R : ℝ} (hR : 0 < R) :
    k + I / R ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp only [add_im, div_ofReal_im, I_im, zero_im] at this
  have : 0 < 1 / R := by positivity
  linarith

/-- **Bound-state zeros lie on the imaginary axis.** -/
private lemma PW1Hyp.re_eq_zero (h : PW1Hyp R V φ φd) {k : ℂ} (hk : 0 < k.im)
    (hz : pw1zJost R φ φd k = 0) : k.re = 0 := by
  have hR := h.pos
  have hW := h.wronskian (conj k) k
  rw [h.integral_conj, ← h.cnj, ← h.cnjd] at hW
  have hN : 0 < ∫ x in (0 : ℝ)..R, normSq (φ k x) := h.norm_integral_pos k
  set N := ∫ x in (0 : ℝ)..R, normSq (φ k x)
  set a := φ k R
  set b := φd k R
  set c := k + I / R with hc
  have hc0 : c ≠ 0 := pw1z_ext_ne_zero hk hR
  -- the zero condition
  have hz1 : a * (I * (k * c - 1 / (R : ℂ) ^ 2)) = b * c := by
    have hu : exp (I * k * R) ≠ 0 := exp_ne_zero _
    have h3 : (3 * I) ≠ 0 := mul_ne_zero three_ne_zero I_ne_zero
    unfold pw1zJost exteriorSolution1Deriv exteriorSolution1 at hz
    rw [div_eq_zero_iff, or_iff_left h3] at hz
    have e1 : exp (I * k * R) * (a * (I * (k * c - 1 / (R : ℂ) ^ 2)) - b * c) =
        a * (exp (I * k * R) * (I * k ^ 2 - k / R - I / R ^ 2)) -
          b * (exp (I * k * R) * (k + I / R)) := by
      rw [hc]; linear_combination (exp (I * k * R) * a * k / R) * I_sq
    rw [hz] at e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hu)
  have hz2 : conj a * (-I * (conj k * conj c - 1 / (R : ℂ) ^ 2)) = conj b * conj c := by
    have := congrArg conj hz1
    simpa [map_mul, map_sub, map_div₀, conj_I, conj_ofReal] using this
  have hcc : conj c = conj k - I / R := by
    rw [hc, map_add, map_div₀, conj_I, conj_ofReal]; ring
  have h1 : (conj a * b - conj b * a) * (conj c * c) =
      I * (conj a * a) * (k + conj k) * (conj c * c - 1 / (R : ℂ) ^ 2) := by
    rw [hcc] at hz2 ⊢
    rw [hc] at hz1 ⊢
    linear_combination (-(conj a * (conj k - I / R))) * hz1 + (a * (k + I / R)) * hz2
  rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, add_conj] at h1
  push_cast at h1
  have hsc : conj k ^ 2 - k ^ 2 = (2 * (k.re : ℂ)) * (-(2 * (k.im : ℂ) * I)) := by
    rw [show conj k ^ 2 - k ^ 2 = (k + conj k) * (-(k - conj k)) by ring, add_conj, sub_conj]
    push_cast; ring
  have key : I * ((2 * k.re * (normSq a * (normSq c - 1 / R ^ 2) +
      2 * k.im * N * normSq c) : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination (-1 : ℂ) * h1 + (normSq c : ℂ) * hW + ((N : ℂ) * normSq c) * hsc
  have key' : 2 * k.re * (normSq a * (normSq c - 1 / R ^ 2) + 2 * k.im * N * normSq c) = 0 := by
    exact_mod_cast (mul_eq_zero.mp key).resolve_left I_ne_zero
  have hcpos : 0 < normSq c := normSq_pos.mpr hc0
  have hcR : 0 < normSq c - 1 / R ^ 2 := by
    rw [hc, normSq_apply]
    simp only [add_re, add_im, div_ofReal_re, div_ofReal_im, I_re, I_im, zero_div, add_zero]
    have h2 : 0 < k.im * (k.im + 2 / R) := mul_pos hk (by positivity)
    have h3 : k.im * (k.im + 2 / R) = (k.im + 1 / R) * (k.im + 1 / R) - 1 / R ^ 2 := by
      field_simp; ring
    nlinarith [mul_self_nonneg k.re]
  have hbr : 0 < normSq a * (normSq c - 1 / R ^ 2) + 2 * k.im * N * normSq c := by
    have h4 := mul_nonneg (normSq_nonneg a) hcR.le
    have h5 : 0 < 2 * k.im * N * normSq c := mul_pos (mul_pos (mul_pos two_pos hk) hN) hcpos
    linarith
  rcases mul_eq_zero.mp key' with h2 | h2
  · linarith
  · linarith

/-! ### Exterior values on the imaginary axis and `k`-derivatives -/

private lemma pw1z_ext_hasDerivAt {R : ℝ} (hR : 0 < R) (k : ℂ) :
    HasDerivAt (fun q => exteriorSolution1 q R) (exp (I * k * R) * (I * R * k)) k ∧
      HasDerivAt (fun q => exteriorSolution1Deriv q R)
        (exp (I * k * R) * (-(R * k ^ 2) + I * k)) k := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have h1 : HasDerivAt (fun q : ℂ => I * q * R) (I * 1 * R) k :=
    ((hasDerivAt_id' k).const_mul I).mul_const (R : ℂ)
  have hE := h1.cexp
  constructor
  · refine (hE.mul ((hasDerivAt_id' k).add_const (I / R))).congr_deriv ?_
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  · have hp : HasDerivAt (fun q : ℂ => I * q ^ 2 - q / R - I / R ^ 2) (I * (2 * k) - 1 / R) k := by
      have := (((hasDerivAt_pow 2 k).const_mul I).sub ((hasDerivAt_id' k).div_const (R : ℂ))).sub_const
        (I / (R : ℂ) ^ 2)
      convert this using 1
      push_cast
      ring
    refine (hE.mul hp).congr_deriv ?_
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- Exterior values at `k = iκ`, with `u = e^{-κR}`. -/
private lemma pw1z_ext_imag (R κ : ℝ) :
    exteriorSolution1 (I * κ) R = I * exp (I * (I * κ) * R) * ((κ + 1 / R : ℝ) : ℂ) ∧
      exteriorSolution1Deriv (I * κ) R =
        -I * exp (I * (I * κ) * R) * ((κ ^ 2 + κ / R + 1 / R ^ 2 : ℝ) : ℂ) := by
  constructor
  · unfold exteriorSolution1; push_cast; ring
  · unfold exteriorSolution1Deriv; push_cast
    linear_combination (exp (I * (I * κ) * R) * I * (κ : ℂ) ^ 2) * I_sq

private lemma PW1Hyp.jost_differentiable (h : PW1Hyp R V φ φd) :
    Differentiable ℂ (pw1zJost R φ φd) := by
  have he : Differentiable ℂ fun q => exteriorSolution1 q R := by
    unfold exteriorSolution1; fun_prop
  have hed : Differentiable ℂ fun q => exteriorSolution1Deriv q R := by
    unfold exteriorSolution1Deriv; fun_prop
  unfold pw1zJost
  exact (((h.diff R).mul hed).sub ((h.diffd R).mul he)).div_const _

/-- The zero condition `φ(R) f₁'(R) = φ'(R) f₁(R)`. -/
private lemma pw1z_zero_cond {k : ℂ} (hz : pw1zJost R φ φd k = 0) :
    φ k R * exteriorSolution1Deriv k R = φd k R * exteriorSolution1 k R := by
  have h3 : (3 * I) ≠ 0 := mul_ne_zero three_ne_zero I_ne_zero
  unfold pw1zJost at hz
  rw [div_eq_zero_iff, or_iff_left h3] at hz
  exact sub_eq_zero.mp hz

private lemma PW1Hyp.imag_of_zero (h : PW1Hyp R V φ φd) {k : ℂ} (hk : 0 < k.im)
    (hz : pw1zJost R φ φd k = 0) : k = I * (k.im : ℂ) := by
  have hre := h.re_eq_zero hk hz
  apply Complex.ext <;> simp [hre]

/-- On the imaginary axis `φ` is real. -/
private lemma PW1Hyp.conj_imag (h : PW1Hyp R V φ φd) (κ : ℝ) (x : ℝ) :
    conj (φ (I * κ) x) = φ (I * κ) x := by
  rw [h.cnj, show conj (I * (κ : ℂ)) = -(I * κ) by simp [map_mul, conj_I, conj_ofReal], h.even]

/-- **Bound-state zeros are simple.** -/
private lemma PW1Hyp.deriv_ne_zero (h : PW1Hyp R V φ φd) {k : ℂ} (hk : 0 < k.im)
    (hz : pw1zJost R φ φd k = 0) : deriv (pw1zJost R φ φd) k ≠ 0 := by
  have hR := h.pos
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hk0 := h.imag_of_zero hk hz
  have hzero := pw1z_zero_cond hz
  set P' := deriv (fun q => φ q R) k
  set Q' := deriv (fun q => φd q R) k
  have hP : HasDerivAt (fun q => φ q R) P' k := (h.diff R k).hasDerivAt
  have hQ : HasDerivAt (fun q => φd q R) Q' k := (h.diffd R k).hasDerivAt
  obtain ⟨he, hed⟩ := pw1z_ext_hasDerivAt hR k
  set ė := exp (I * k * R) * (I * R * k)
  set ėd := exp (I * k * R) * (-(R * k ^ 2) + I * k)
  set e := exteriorSolution1 k R
  set ed := exteriorSolution1Deriv k R
  set a := φ k R
  set b := φd k R
  set D := (P' * ed + a * ėd - (Q' * e + b * ė)) / (3 * I)
  have hF : HasDerivAt (pw1zJost R φ φd) D k := ((hP.mul hed).sub (hQ.mul he)).div_const _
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
  have hD : 3 * I * D = P' * ed + a * ėd - (Q' * e + b * ė) := by
    simp only [D]; field_simp
  have hkey : a * e * (3 * I * D) = 2 * k * J k * e ^ 2 + a ^ 2 * (e * ėd - ed * ė) := by
    linear_combination (a * e) * hD + (-e ^ 2) * hWd + (e * P' + a * ė) * hzero
  intro hd0
  have hD0 : D = 0 := by rw [← hF.deriv]; exact hd0
  rw [hD0, mul_zero, mul_zero] at hkey
  -- evaluate at `k = iκ`
  set κ := k.im with hκ
  have hκ0 : 0 < κ := hk
  obtain ⟨hev, hedv⟩ := pw1z_ext_imag R κ
  set u := exp (I * (I * κ) * R) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  set A : ℝ := κ + 1 / R
  set B : ℝ := κ ^ 2 + κ / R + 1 / R ^ 2
  have he' : e = I * u * A := by simp only [e]; rw [hk0]; exact hev
  have hed' : ed = -I * u * B := by simp only [ed]; rw [hk0]; exact hedv
  have hė : ė = -(u * R * κ) := by
    simp only [ė]; rw [hk0]
    linear_combination (u * R * κ) * I_sq
  have hėd : ėd = u * (R * κ ^ 2 - κ) := by
    simp only [ėd]; rw [hk0]
    linear_combination (u * (κ - R * κ ^ 2)) * I_sq
  have hAB : (A : ℂ) * (R * κ ^ 2 - κ) - B * (R * κ) = -(κ ^ 2 + 2 * κ / R) := by
    simp only [A, B]; push_cast; field_simp; ring
  -- realness: `a² = |a|²`, `J = ∫ |φ|²`
  have ha : a ^ 2 = (normSq a : ℂ) := by
    rw [normSq_eq_conj_mul_self, sq]; congr 1
    simp only [a]; rw [hk0]; exact (h.conj_imag κ R).symm
  have hJN : J k = ((∫ x in (0 : ℝ)..R, normSq (φ k x) : ℝ) : ℂ) := by
    rw [← h.integral_conj]
    simp only [J]
    congr 1; funext x
    congr 1
    rw [← h.cnj, hk0, h.conj_imag]
  have hN := h.norm_integral_pos k
  set N := ∫ x in (0 : ℝ)..R, normSq (φ k x)
  rw [he', hed', hė, hėd, ha, hJN] at hkey
  have hfin : (I * u ^ 2) * ((-(2 * κ * N * A ^ 2 + normSq a * (κ ^ 2 + 2 * κ / R)) : ℝ) : ℂ) = 0 := by
    push_cast
    rw [hk0] at hkey
    linear_combination (-1 : ℂ) * hkey + (-2 * I * κ * N * u ^ 2 * A ^ 2) * I_sq -
      (I * u ^ 2 * normSq a) * hAB
  have hreal : 2 * κ * N * A ^ 2 + normSq a * (κ ^ 2 + 2 * κ / R) = 0 := by
    have := (mul_eq_zero.mp hfin).resolve_left (mul_ne_zero I_ne_zero (pow_ne_zero 2 hu0))
    have := ofReal_eq_zero.mp this
    linarith
  have hA : 0 < A := by positivity
  have h1 : 0 < 2 * κ * N * A ^ 2 := by positivity
  have h2 : 0 ≤ normSq a * (κ ^ 2 + 2 * κ / R) := by
    have : 0 ≤ κ ^ 2 + 2 * κ / R := by positivity
    exact mul_nonneg (normSq_nonneg a) this
  linarith

/-- **Energy bound.** A bound-state zero `k = iκ` has `κ² < M` whenever `|V| ≤ M` on `[0, R]`. -/
private lemma PW1Hyp.im_sq_lt (h : PW1Hyp R V φ φd) {M : ℝ} (hM : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ M)
    {k : ℂ} (hk : 0 < k.im) (hz : pw1zJost R φ φd k = 0) : k.im ^ 2 < M := by
  have hR := h.pos
  have hk0 := h.imag_of_zero hk hz
  have hzero := pw1z_zero_cond hz
  set κ := k.im with hκ
  by_contra hcon
  replace hcon := not_lt.mp hcon
  set g : ℝ → ℝ := fun r => (conj (φ k r) * φd k r).re with hg
  set g' : ℝ → ℝ := fun r =>
    normSq (φd k r) + (2 / r ^ 2 + (V r).re + κ ^ 2) * normSq (φ k r) with hg'
  have hgc : Continuous g :=
    continuous_re.comp ((continuous_conj.comp (h.cont_r k)).mul (h.contd_r k))
  have hgd : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r := by
    intro r hr
    obtain ⟨h1, h2⟩ := h.ode k r ⟨hr.1, hr.2.le⟩
    have h4 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt r (h1.star.mul h2)
    have hVr : V r = ((V r).re : ℂ) :=
      Complex.ext (by simp) (by simp [h.real r ⟨hr.1.le, hr.2.le⟩])
    have hq : (2 / (r : ℂ) ^ 2 + V r - k ^ 2) = ((2 / r ^ 2 + (V r).re + κ ^ 2 : ℝ) : ℂ) := by
      rw [hVr, hk0]; push_cast
      linear_combination (-(κ : ℂ) ^ 2) * I_sq
    convert h4 using 1
    · funext x; simp only [Function.comp_apply, reCLM_apply, starRingEnd_apply, g, Pi.mul_apply]
    · rw [hq]
      simp only [reCLM_apply, hg']
      rw [show star (φd k r) * φd k r + star (φ k r) * (((2 / r ^ 2 + (V r).re + κ ^ 2 : ℝ) : ℂ) *
          φ k r) = ((normSq (φd k r) + (2 / r ^ 2 + (V r).re + κ ^ 2) * normSq (φ k r) : ℝ) : ℂ) by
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
      have h2 : 0 < 2 / x ^ 2 + (V x).re + κ ^ 2 := by
        have := hq0 x ⟨hx.1, hx.2.trans_le hδR⟩
        have : 0 < 2 / x ^ 2 := by have := hx.1; positivity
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
      have h2 : 0 ≤ 2 / x ^ 2 + (V x).re + κ ^ 2 := by
        have := hq0 x ⟨hx0, hx.2⟩
        have : 0 < 2 / x ^ 2 := by positivity
        linarith
      have := normSq_nonneg (φd k x)
      have := mul_nonneg h2 (normSq_nonneg (φ k x))
      simp only [hg']; linarith
  have hg0 : g 0 = 0 := by simp [hg, (h.zero k).1]
  have hgδ : g 0 < g δ := hstrict ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ
  have hgR : g δ ≤ g R := hmono ⟨le_rfl, hδR⟩ ⟨hδR, le_rfl⟩ hδR
  -- the edge value of `g` from the zero condition
  obtain ⟨hev, hedv⟩ := pw1z_ext_imag R κ
  set u := exp (I * (I * κ) * R)
  have hu0 : u ≠ 0 := exp_ne_zero _
  set A : ℝ := κ + 1 / R
  set B : ℝ := κ ^ 2 + κ / R + 1 / R ^ 2
  rw [hk0, hev, hedv] at hzero
  have hb : φd k R * A = -(φ k R * B) := by
    have h5 : (I * u) * (φd k R * A) = (I * u) * (-(φ k R * B)) := by
      rw [hk0]; linear_combination (-1 : ℂ) * hzero
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero hu0) h5
  have hgA : g R * A = -(normSq (φ k R) * B) := by
    have h6 : conj (φ k R) * φd k R * A = -((normSq (φ k R) : ℂ) * B) := by
      rw [mul_assoc, hb, normSq_eq_conj_mul_self]; ring
    have h7 := congrArg Complex.re h6
    simp only [re_mul_ofReal, neg_re, ofReal_re] at h7
    simpa [hg] using h7
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have := mul_nonneg (normSq_nonneg (φ k R)) hB.le
  have : 0 < g R * A := mul_pos (by linarith) hA
  linarith

/-- **Finitely many zeros in the open upper half-plane.** -/
private lemma PW1Hyp.finite_zeros (h : PW1Hyp R V φ φd) (hV : ContinuousOn V (Icc 0 R))
    {z₀ : ℂ} (hz₀ : pw1zJost R φ φd z₀ ≠ 0) :
    Set.Finite {k : ℂ | 0 < k.im ∧ pw1zJost R φ φd k = 0} := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, h.pos.le⟩)
  by_contra hinf
  have hsub : {k : ℂ | 0 < k.im ∧ pw1zJost R φ φd k = 0} ⊆ Metric.closedBall 0 (M + 1) := by
    rintro k ⟨hk, hz⟩
    have hk0 := h.imag_of_zero hk hz
    have hb := h.im_sq_lt hM hk hz
    rw [Metric.mem_closedBall, dist_zero_right, hk0, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos hk]
    nlinarith
  obtain ⟨z, -, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall 0 (M + 1)) hsub
  have hfreq : ∃ᶠ w in 𝓝[≠] z, pw1zJost R φ φd w = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun w hw => hw.2
  have han : AnalyticOnNhd ℂ (pw1zJost R φ φd) univ :=
    h.jost_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  exact hz₀ (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ z) hfreq (mem_univ z₀))


/-! ### The `ℓ = 1` regular solution satisfies the generic hypotheses -/

private lemma pw1z_hyp {R : ℝ} {V : ℝ → ℂ} (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R))
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    PW1Hyp R V (regularSolution1 R V) (regularSolution1Deriv R V) := by
  have hRW := pw1z_clamped_conj hR.le hReal
  have hD := regularSolution1_differentiable R V hR.le hV
  have hk2 : ∀ k : ℂ, (conj k) ^ 2 = conj (k ^ 2) := fun k => (map_pow _ _ _).symm
  exact
    { pos := hR
      real := hReal
      cont := (hD 0).2.2.1
      contd := (hD 0).2.2.2
      ode := fun k r hr => regularSolution1_ode R V hR.le hV k hr
      zero := fun k => ⟨(regularSolution1_origin R V hR.le hV k).1,
        (regularSolution1_origin R V hR.le hV k).2.1⟩
      origin := fun k => (regularSolution1_origin R V hR.le hV k).2.2.1
      cnj := fun k r => by
        unfold regularSolution1
        rw [hk2, pw1z_reduced_conj hRW]
        simp
      cnjd := fun k r => by
        unfold regularSolution1Deriv
        rw [hk2, pw1z_reduced_conj hRW, pw1z_reducedDeriv_conj hRW]
        simp only [map_add, map_mul, map_ofNat, map_pow, conj_ofReal]
      even := fun k r => by unfold regularSolution1; rw [neg_sq]
      diff := fun r => (hD r).1
      diffd := fun r => (hD r).2.1 }

private lemma pw1z_jost_eq (R : ℝ) (V : ℝ → ℂ) :
    pw1zJost R (regularSolution1 R V) (regularSolution1Deriv R V) = jostFunction1 R V := rfl

/-! ### Main results -/

/-- **Upper-half-plane zeros of `F₁` are bound states.** For `R > 0` and a real
potential continuous on `[0, R]`, a zero `k` of the `ℓ = 1` Jost function with `Im k > 0` lies on
the imaginary axis (`Re k = 0`, so `k = iκ` and the energy `k² = -κ²` is real and negative), and
its binding energy is below any bound `M` of `|V|` on `[0, R]`: `κ² < M`. -/
theorem jostFunction1_upper_zero_bound_state (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) {k : ℂ}
    (hk : 0 < k.im) (hZero : jostFunction1 R V k = 0) :
    k.re = 0 ∧ ∀ M : ℝ, (∀ r ∈ Icc 0 R, ‖V r‖ ≤ M) → k.im ^ 2 < M := by
  have h := pw1z_hyp hR hV hReal
  rw [← pw1z_jost_eq] at hZero
  exact ⟨h.re_eq_zero hk hZero, fun M hM => h.im_sq_lt hM hk hZero⟩

/-- **Upper-half-plane zeros of `F₁` are simple.** For `R > 0` and a real potential
continuous on `[0, R]`, every zero of the `ℓ = 1` Jost function with `Im k > 0` is simple. -/
theorem jostFunction1_upper_zero_simple (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ)
    (hk : 0 < k.im) (hZero : jostFunction1 R V k = 0) :
    deriv (jostFunction1 R V) k ≠ 0 := by
  have h := pw1z_hyp hR hV hReal
  rw [← pw1z_jost_eq] at hZero ⊢
  exact h.deriv_ne_zero hk hZero

/-- **Finitely many bound states.** For `R > 0` and a real potential continuous on
`[0, R]`, the `ℓ = 1` Jost function has only finitely many zeros in the open upper half-plane. -/
theorem jostFunction1_upper_zeros_finite (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    Set.Finite {k : ℂ | 0 < k.im ∧ jostFunction1 R V k = 0} := by
  have h := pw1z_hyp hR hV hReal
  have h1 : pw1zJost R (regularSolution1 R V) (regularSolution1Deriv R V) ((1 : ℝ) : ℂ) ≠ 0 := by
    rw [pw1z_jost_eq]; exact jostFunction1_ne_zero_of_pos R V hR hV hReal one_pos
  rw [← pw1z_jost_eq]
  exact h.finite_zeros hV h1

/-- **Levinson's theorem for `ℓ = 1`, compact support, assuming only the high-energy
limit.** For `R > 0` and a real potential continuous on `[0, R]`, if `F₁ → -1` at infinity in the
closed upper half-plane, then any continuous argument `θ` of `F₁` on `(0, ∞)` satisfies
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F₁(k) = 0}`. Finiteness and simplicity of the
upper-half-plane zeros (`jostFunction1_upper_zero_simple`, `jostFunction1_upper_zeros_finite`) are proved, not assumed. -/
theorem jostFunction1_levinson_of_tendsto (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hlim : Tendsto (jostFunction1 R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      (𝓝 (-1)))
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunction1 R V k = ‖jostFunction1 R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunction1 R V k = 0} : ℝ) :=
  jostFunction1_levinson R V hR hV hReal hlim (jostFunction1_upper_zeros_finite R V hR hV hReal)
    (fun k hk hz => jostFunction1_upper_zero_simple R V hR hV hReal k hk hz) θ hθc hθ

end Coelestis.AdvancedQuantum
