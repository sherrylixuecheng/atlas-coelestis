import CoelestisShared.SchwartzSeminorm

/-!
# Gaussian wave packets as differentiable paths in Schwartz space (QD-13)

Theory. The Moyal evolution equation `moyal_evolution_wigner` takes as input a path `t ↦ ψ_t` of
Schwartz functions that is differentiable in the Schwartz topology. This module supplies such paths
for the Gaussian family `ψ_s(x) = λ(s) e^{-α(s)x² + w(s)x}`, which contains the harmonic-oscillator
coherent states (`α = 1/2`, `w(s) = a e^{-is}`) and the freely spreading packet
(`α(s) = 1/(2(1 + is))`, `w = 0`).

Version (one degree of freedom). States in `𝓢(ℝ, ℂ)`. The coefficients `α, w : ℝ → ℂ` are twice
differentiable with continuous second derivatives and `Re α(s) > 0` for every `s`; the prefactor
`λ` is differentiable at the time considered. Differentiability is in the Schwartz topology, in the
form used by `moyal_evolution_wigner`.

Results.
* `exists_schwartz_poly_gaussian`: `x ↦ q(x) e^{-αx² + wx}` is Schwartz for every complex
  polynomial `q` and `Re α > 0`.
* `gaussian_path_hasDeriv`: the path `ψ_s` above is differentiable at `t` in `𝓢(ℝ, ℂ)` with
  derivative `(λ'(t) + λ(t)(-α'(t)x² + w'(t)x)) e^{-α(t)x² + w(t)x}`.

Proof sketch. Every `x`-derivative of `q(x) e^{-αx² + wx}` is again of this form with
`q ↦ q' + (w - 2αx) q`; polynomial times `e^{-cx² + M|x|}` is bounded by the exponential series,
which gives the Schwartz bounds. For the path, the seminorm `(k, 0)` of the first-order Taylor
remainder is `O((s - t)²)` by the mean value inequality applied twice to `s ↦ e^{-α(s)x² + w(s)x}`,
uniformly in `x` because `Re α` and the derivatives of `α, w` are bounded on `[t - 1, t + 1]`.
Higher seminorms follow by induction on the number of `x`-derivatives: `d/dx` maps the family into
combinations of itself with coefficients `w(s)`, `-2α(s)`, and products with differentiable scalar
functions preserve the Taylor estimate. Estimates in all seminorms give convergence of difference
quotients in the Schwartz topology.

Not covered: Gaussian paths with `Re α` reaching zero, and paths outside the Gaussian family.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap Filter Topology Polynomial

/-! ### Gaussian factors and polynomial bounds -/

private noncomputable def gaussExp (α w : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-α * (x : ℂ) ^ 2 + w * x)

private lemma norm_gaussExp (α w : ℂ) (x : ℝ) :
    ‖gaussExp α w x‖ = Real.exp (-α.re * x ^ 2 + w.re * x) := by
  rw [gaussExp, Complex.norm_exp]
  congr 1
  have h2 : ((x : ℂ) ^ 2).re = x ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : ((x : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  simp [Complex.add_re, Complex.mul_re, h2, h3]

private lemma norm_gaussExp_le (α w : ℂ) (x : ℝ) {c M : ℝ} (hc : c ≤ α.re) (hM : ‖w‖ ≤ M) :
    ‖gaussExp α w x‖ ≤ Real.exp (-c * x ^ 2 + M * |x|) := by
  rw [norm_gaussExp]
  apply Real.exp_le_exp.mpr
  have h1 : -α.re * x ^ 2 ≤ -c * x ^ 2 := by nlinarith [sq_nonneg x]
  have h2 : w.re * x ≤ M * |x| := by
    calc w.re * x ≤ |w.re * x| := le_abs_self _
      _ = |w.re| * |x| := abs_mul _ _
      _ ≤ M * |x| :=
          mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm w).trans hM) (abs_nonneg x)
  linarith

private lemma poly_gauss_bound (m : ℕ) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ K : ℝ, ∀ x : ℝ, (1 + |x|) ^ m * Real.exp (-c * x ^ 2 + M * |x|) ≤ K := by
  refine ⟨(m.factorial : ℝ) * (4 / c) ^ m * Real.exp (M ^ 2 / (2 * c) + c / 2), fun x => ?_⟩
  set u := 1 + |x| with hu
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hu1 : 1 ≤ u := by rw [hu]; linarith
  have hxx : |x| ^ 2 = x ^ 2 := sq_abs x
  have hA : M * |x| - c * x ^ 2 / 2 ≤ M ^ 2 / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (c * |x| - M) ^ 2 = c ^ 2 * x ^ 2 - 2 * c * M * |x| + M ^ 2 := by
      rw [sub_sq, mul_pow, hxx]; ring
    nlinarith [sq_nonneg (c * |x| - M), hsq]
  have hB : -(c * x ^ 2 / 2) ≤ c / 2 - c * u ^ 2 / 4 := by
    rw [hu]
    nlinarith [mul_nonneg hc.le (sq_nonneg (|x| - 1))]
  have hArg : -c * x ^ 2 + M * |x| ≤ (M ^ 2 / (2 * c) + c / 2) + -(c * u ^ 2 / 4) := by
    linarith
  have hpow : u ^ m ≤ (u ^ 2) ^ m :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) m
  have hfact := Real.pow_div_factorial_le_exp (c * u ^ 2 / 4) (by positivity) m
  have hfpos : (0 : ℝ) < m.factorial := by positivity
  have hmain : (c * u ^ 2 / 4) ^ m * Real.exp (-(c * u ^ 2 / 4)) ≤ m.factorial := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := (div_le_iff₀ hfpos).mp hfact
    linarith [mul_comm (m.factorial : ℝ) (Real.exp (c * u ^ 2 / 4))]
  have hsplit : (u ^ 2) ^ m = (4 / c) ^ m * (c * u ^ 2 / 4) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  calc u ^ m * Real.exp (-c * x ^ 2 + M * |x|)
      ≤ (u ^ 2) ^ m * Real.exp ((M ^ 2 / (2 * c) + c / 2) + -(c * u ^ 2 / 4)) :=
        mul_le_mul hpow (Real.exp_le_exp.mpr hArg) (Real.exp_pos _).le (by positivity)
    _ = (4 / c) ^ m * ((c * u ^ 2 / 4) ^ m * Real.exp (-(c * u ^ 2 / 4))) *
          Real.exp (M ^ 2 / (2 * c) + c / 2) := by
        rw [Real.exp_add, hsplit]; ring
    _ ≤ (4 / c) ^ m * (m.factorial : ℝ) * Real.exp (M ^ 2 / (2 * c) + c / 2) := by
        gcongr
    _ = _ := by ring

private lemma norm_eval_le (q : ℂ[X]) (x : ℝ) :
    ‖q.eval (x : ℂ)‖ ≤
      (∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * (1 + |x|) ^ q.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc |x| ^ i ≤ (1 + |x|) ^ i :=
        pow_le_pow_left₀ (abs_nonneg x) (by linarith [abs_nonneg x]) i
    _ ≤ (1 + |x|) ^ q.natDegree :=
        pow_le_pow_right₀ (by linarith [abs_nonneg x])
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Uniform weighted bound for `polynomial × Gaussian`. -/
private lemma weight_bound (k : ℕ) (q : ℂ[X]) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ,
      (1 + |x|) ^ k * ‖q.eval (x : ℂ)‖ * Real.exp (-c * x ^ 2 + M * |x|) ≤ K := by
  set S := ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨K, hK⟩ := poly_gauss_bound (k + q.natDegree) hc M
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ _).trans (hK 0)
  refine ⟨S * K, mul_nonneg hS hK0, fun x => ?_⟩
  have h1 : 0 ≤ 1 + |x| := by linarith [abs_nonneg x]
  calc (1 + |x|) ^ k * ‖q.eval (x : ℂ)‖ * Real.exp (-c * x ^ 2 + M * |x|)
      ≤ (1 + |x|) ^ k * (S * (1 + |x|) ^ q.natDegree) * Real.exp (-c * x ^ 2 + M * |x|) := by
        gcongr; exact norm_eval_le q x
    _ = S * ((1 + |x|) ^ (k + q.natDegree) * Real.exp (-c * x ^ 2 + M * |x|)) := by
        rw [pow_add]; ring
    _ ≤ S * K := mul_le_mul_of_nonneg_left (hK x) hS

/-! ### Derivatives in `x` -/

private lemma gaussExp_hasDerivAt (α w : ℂ) (x : ℝ) :
    HasDerivAt (gaussExp α w) ((w - 2 * α * x) * gaussExp α w x) x := by
  have hIn : HasDerivAt (fun y : ℝ => -α * (y : ℂ) ^ 2 + w * y) (-α * (2 * x) + w) x := by
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      simpa using (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id (x : ℂ)).comp_ofReal
    exact ((h1.const_mul (-α)).add (h2.const_mul w)).congr_deriv (by ring)
  have h := hIn.cexp
  unfold gaussExp
  convert h using 1
  ring

lemma gauss_hasDerivAt (c α w : ℂ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))
      ((w - 2 * α * y) * (c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    simpa using (hasDerivAt_pow 2 (y : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id (y : ℂ)).comp_ofReal
  have hin := (h1.const_mul (-α)).add (h2.const_mul w)
  exact (hin.cexp.const_mul c).congr_deriv (by simp only [Pi.add_apply]; ring)

lemma gauss_deriv2 (c α w : ℂ) (z : ℝ) :
    deriv (deriv (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y))) z =
      ((w - 2 * α * z) ^ 2 - 2 * α) * (c * Complex.exp (-α * (z : ℂ) ^ 2 + w * z)) := by
  have hD : deriv (fun y : ℝ => c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) =
      fun y : ℝ => (w - 2 * α * y) * (c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) :=
    funext fun y => (gauss_hasDerivAt c α w y).deriv
  rw [hD]
  have hl : HasDerivAt (fun y : ℝ => w - 2 * α * (y : ℂ)) (-(2 * α)) z := by
    simpa using (((hasDerivAt_id (z : ℂ)).comp_ofReal).const_mul (2 * α)).const_sub w
  exact ((hl.mul (gauss_hasDerivAt c α w z)).deriv).trans (by ring)

/-- The polynomial `q' + (w - 2αX) q` with `(q e)' = (gstep q) e`. -/
private noncomputable def gstep (α w : ℂ) (q : ℂ[X]) : ℂ[X] :=
  derivative q + (C w - C (2 * α) * X) * q

private lemma gpolyFun_hasDerivAt (α w : ℂ) (q : ℂ[X]) (x : ℝ) :
    HasDerivAt (fun y : ℝ => q.eval (y : ℂ) * gaussExp α w y)
      ((gstep α w q).eval (x : ℂ) * gaussExp α w x) x := by
  have hq : HasDerivAt (fun y : ℝ => q.eval (y : ℂ)) ((derivative q).eval (x : ℂ)) x :=
    (q.hasDerivAt (x : ℂ)).comp_ofReal
  have h := hq.mul (gaussExp_hasDerivAt α w x)
  convert h using 1
  simp only [gstep, eval_add, eval_mul, eval_sub, eval_C, eval_X]
  ring

private lemma iteratedDeriv_gpolyFun (α w : ℂ) (n : ℕ) : ∀ q : ℂ[X],
    iteratedDeriv n (fun y : ℝ => q.eval (y : ℂ) * gaussExp α w y) =
      fun y : ℝ => ((gstep α w)^[n] q).eval (y : ℂ) * gaussExp α w y := by
  induction n with
  | zero => intro q; simp
  | succ n ih =>
    intro q
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hD : deriv (fun y : ℝ => q.eval (y : ℂ) * gaussExp α w y) =
        fun y : ℝ => (gstep α w q).eval (y : ℂ) * gaussExp α w y :=
      funext fun y => (gpolyFun_hasDerivAt α w q y).deriv
    rw [hD, ih]

/-- `x ↦ q(x) e^{-αx² + wx}` as a Schwartz function (`Re α > 0`). -/
private noncomputable def gpoly (q : ℂ[X]) (α w : ℂ) (hα : 0 < α.re) : 𝓢(ℝ, ℂ) where
  toFun y := q.eval (y : ℂ) * gaussExp α w y
  smooth' := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro m _
    rw [iteratedDeriv_gpolyFun]
    exact fun y => (gpolyFun_hasDerivAt α w _ y).differentiableAt
  decay' := by
    intro k n
    obtain ⟨K, -, hK⟩ := weight_bound k ((gstep α w)^[n] q) hα ‖w‖
    refine ⟨K, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_gpolyFun, norm_mul]
    have hx : ‖x‖ ^ k ≤ (1 + |x|) ^ k :=
      pow_le_pow_left₀ (norm_nonneg x) (by rw [Real.norm_eq_abs]; linarith) k
    calc ‖x‖ ^ k * (‖((gstep α w)^[n] q).eval (x : ℂ)‖ * ‖gaussExp α w x‖)
        ≤ (1 + |x|) ^ k * (‖((gstep α w)^[n] q).eval (x : ℂ)‖ *
            Real.exp (-α.re * x ^ 2 + ‖w‖ * |x|)) := by
          gcongr
          exact norm_gaussExp_le α w x le_rfl le_rfl
      _ ≤ K := by rw [← mul_assoc]; exact hK x

private lemma gpoly_apply (q : ℂ[X]) (α w : ℂ) (hα : 0 < α.re) (x : ℝ) :
    gpoly q α w hα x = q.eval (x : ℂ) * gaussExp α w x := rfl

/-- **Polynomial times complex Gaussian is Schwartz.** For `Re α > 0` and a complex polynomial `q`,
`x ↦ q(x) e^{-αx² + wx}` is a Schwartz function. -/
theorem exists_schwartz_poly_gaussian (q : ℂ[X]) (α w : ℂ) (hα : 0 < α.re) :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ x = q.eval (x : ℂ) * Complex.exp (-α * (x : ℂ) ^ 2 + w * x) :=
  ⟨gpoly q α w hα, fun _ => rfl⟩

private lemma derivCLM_gpoly (q : ℂ[X]) (α w : ℂ) (hα : 0 < α.re) :
    derivCLM ℂ ℂ (gpoly q α w hα) = gpoly (gstep α w q) α w hα := by
  ext x
  rw [derivCLM_apply, gpoly_apply]
  exact (gpolyFun_hasDerivAt α w q x).deriv


/-! ### Differentiability in the Schwartz topology through seminorm estimates -/

/-- First-order Taylor estimate of a path in the seminorm `(k, n)`. -/
private def SD (k n : ℕ) (Ψ : ℝ → 𝓢(ℝ, ℂ)) (Ψ' : 𝓢(ℝ, ℂ)) (t : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝 t,
    SchwartzMap.seminorm ℂ k n (Ψ s - Ψ t - ((s - t : ℝ) : ℂ) • Ψ') ≤ ε * |s - t|

private lemma SD.add {k n : ℕ} {Ψ Φ : ℝ → 𝓢(ℝ, ℂ)} {Ψ' Φ' : 𝓢(ℝ, ℂ)} {t : ℝ}
    (h1 : SD k n Ψ Ψ' t) (h2 : SD k n Φ Φ' t) :
    SD k n (fun s => Ψ s + Φ s) (Ψ' + Φ') t := by
  intro ε hε
  filter_upwards [h1 (ε / 2) (by positivity), h2 (ε / 2) (by positivity)] with s hs1 hs2
  have hEq : Ψ s + Φ s - (Ψ t + Φ t) - ((s - t : ℝ) : ℂ) • (Ψ' + Φ') =
      (Ψ s - Ψ t - ((s - t : ℝ) : ℂ) • Ψ') + (Φ s - Φ t - ((s - t : ℝ) : ℂ) • Φ') := by
    rw [smul_add]; abel
  rw [hEq]
  refine (map_add_le_add _ _ _).trans ?_
  linarith

private lemma SD.smul {k n : ℕ} {Ψ : ℝ → 𝓢(ℝ, ℂ)} {Ψ' : 𝓢(ℝ, ℂ)} {t : ℝ}
    (h : SD k n Ψ Ψ' t) (c : ℝ → ℂ) (c' : ℂ) (hc : HasDerivAt c c' t) :
    SD k n (fun s => c s • Ψ s) (c' • Ψ t + c t • Ψ') t := by
  intro ε hε
  set p : Seminorm ℂ 𝓢(ℝ, ℂ) := SchwartzMap.seminorm ℂ k n
  have hA : 0 < ‖c t‖ + 1 := by positivity
  have hB : 0 < p (Ψ t) + 1 := by positivity
  have hC : 0 < p Ψ' + 1 := by positivity
  have hO := hc.isLittleO.def (by positivity : 0 < ε / (3 * (p (Ψ t) + 1)))
  have hCont : ∀ᶠ s in 𝓝 t, ‖c s - c t‖ < min 1 (ε / (3 * (p Ψ' + 1))) := by
    have h0 := Metric.tendsto_nhds.mp hc.continuousAt.tendsto _
      (lt_min one_pos (by positivity : 0 < ε / (3 * (p Ψ' + 1))))
    simpa [dist_eq_norm] using h0
  filter_upwards [h (ε / (3 * (‖c t‖ + 1))) (by positivity), hO, hCont] with s hs ho hcs
  have hEq : c s • Ψ s - c t • Ψ t - ((s - t : ℝ) : ℂ) • (c' • Ψ t + c t • Ψ') =
      c s • (Ψ s - Ψ t - ((s - t : ℝ) : ℂ) • Ψ') +
        (c s - c t - ((s - t : ℝ) : ℂ) * c') • Ψ t +
        (((s - t : ℝ) : ℂ) * (c s - c t)) • Ψ' := by
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hcs1 : ‖c s‖ ≤ ‖c t‖ + 1 := by
    calc ‖c s‖ = ‖c t + (c s - c t)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c t‖ + ‖c s - c t‖ := norm_add_le _ _
      _ ≤ ‖c t‖ + 1 := by linarith [hcs.trans_le (min_le_left _ _)]
  have ho' : ‖c s - c t - ((s - t : ℝ) : ℂ) * c'‖ ≤ ε / (3 * (p (Ψ t) + 1)) * |s - t| := by
    rw [← Complex.real_smul, ← Real.norm_eq_abs]; exact ho
  have hcs2 : ‖c s - c t‖ ≤ ε / (3 * (p Ψ' + 1)) := (hcs.trans_le (min_le_right _ _)).le
  have t1 : ‖c s‖ * p (Ψ s - Ψ t - ((s - t : ℝ) : ℂ) • Ψ') ≤
      (‖c t‖ + 1) * (ε / (3 * (‖c t‖ + 1)) * |s - t|) :=
    mul_le_mul hcs1 hs (apply_nonneg _ _) hA.le
  have t2 : ‖c s - c t - ((s - t : ℝ) : ℂ) * c'‖ * p (Ψ t) ≤
      ε / (3 * (p (Ψ t) + 1)) * |s - t| * (p (Ψ t) + 1) :=
    mul_le_mul ho' (by linarith) (apply_nonneg _ _) (by positivity)
  have t3 : ‖((s - t : ℝ) : ℂ) * (c s - c t)‖ * p Ψ' ≤
      |s - t| * (ε / (3 * (p Ψ' + 1))) * (p Ψ' + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcs2 (abs_nonneg _)) (by linarith)
      (apply_nonneg _ _) (by positivity)
  have e1 : (‖c t‖ + 1) * (ε / (3 * (‖c t‖ + 1)) * |s - t|) = ε / 3 * |s - t| := by
    field_simp
  have e2 : ε / (3 * (p (Ψ t) + 1)) * |s - t| * (p (Ψ t) + 1) = ε / 3 * |s - t| := by
    field_simp
  have e3 : |s - t| * (ε / (3 * (p Ψ' + 1))) * (p Ψ' + 1) = ε / 3 * |s - t| := by
    field_simp
  rw [hEq]
  calc p (_ + _ + _) ≤ p (c s • (Ψ s - Ψ t - ((s - t : ℝ) : ℂ) • Ψ')) +
        p ((c s - c t - ((s - t : ℝ) : ℂ) * c') • Ψ t) +
        p ((((s - t : ℝ) : ℂ) * (c s - c t)) • Ψ') :=
        (map_add_le_add _ _ _).trans (add_le_add (map_add_le_add _ _ _) le_rfl)
    _ = ‖c s‖ * p (Ψ s - Ψ t - ((s - t : ℝ) : ℂ) • Ψ') +
        ‖c s - c t - ((s - t : ℝ) : ℂ) * c'‖ * p (Ψ t) +
        ‖((s - t : ℝ) : ℂ) * (c s - c t)‖ * p Ψ' := by
        rw [map_smul_eq_mul, map_smul_eq_mul, map_smul_eq_mul]
    _ ≤ ε * |s - t| := by linarith

private lemma SD.shift {k n : ℕ} {Ψ : ℝ → 𝓢(ℝ, ℂ)} {Ψ' : 𝓢(ℝ, ℂ)} {t : ℝ}
    (h : SD k n (fun s => derivCLM ℂ ℂ (Ψ s)) (derivCLM ℂ ℂ Ψ') t) : SD k (n + 1) Ψ Ψ' t := by
  intro ε hε
  filter_upwards [h ε hε] with s hs
  refine (schwartz_seminorm_succ_le k n _).trans ?_
  simpa only [map_sub, map_smul] using hs

private lemma tendsto_of_SD {Ψ : ℝ → 𝓢(ℝ, ℂ)} {Ψ' : 𝓢(ℝ, ℂ)} {t : ℝ}
    (h : ∀ k n, SD k n Ψ Ψ' t) :
    Tendsto (fun s => (s - t)⁻¹ • (Ψ s - Ψ t)) (𝓝[≠] t) (𝓝 Ψ') := by
  rw [(schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ _]
  rintro ⟨k, n⟩ ε hε
  filter_upwards [nhdsWithin_le_nhds (h k n (ε / 2) (by positivity)), self_mem_nhdsWithin]
    with s hs hne
  have hst : s - t ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
  have hEq : (s - t)⁻¹ • (Ψ s - Ψ t) - Ψ' =
      (((s - t)⁻¹ : ℝ) : ℂ) • (Ψ s - Ψ t - ((s - t : ℝ) : ℂ) • Ψ') := by
    ext x
    simp only [sub_apply, smul_apply, Complex.real_smul, smul_eq_mul]
    have hst' : ((s - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hst
    push_cast at hst' ⊢
    field_simp
  rw [hEq]
  show SchwartzMap.seminorm ℂ k n _ < ε
  rw [map_smul_eq_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs]
  have hpos : 0 < |s - t| := abs_pos.mpr hst
  calc |s - t|⁻¹ * _ ≤ |s - t|⁻¹ * (ε / 2 * |s - t|) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith


/-! ### Gaussian paths -/

private lemma gaussExp_param_hasDerivAt (α α' w w' : ℝ → ℂ) (x σ : ℝ)
    (hα : HasDerivAt α (α' σ) σ) (hw : HasDerivAt w (w' σ) σ) :
    HasDerivAt (fun s => gaussExp (α s) (w s) x)
      ((-α' σ * (x : ℂ) ^ 2 + w' σ * x) * gaussExp (α σ) (w σ) x) σ := by
  have hin : HasDerivAt (fun s => -α s * (x : ℂ) ^ 2 + w s * x)
      (-α' σ * (x : ℂ) ^ 2 + w' σ * x) σ :=
    (hα.neg.mul_const _).add (hw.mul_const _)
  have h := hin.cexp
  unfold gaussExp
  rw [mul_comm]
  exact h

private lemma norm_lin_le (a b : ℂ) (x M : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖-a * (x : ℂ) ^ 2 + b * x‖ ≤ 2 * M * (1 + |x|) ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have hx := abs_nonneg x
  have hsq : (1 + |x|) ^ 2 = 1 + 2 * |x| + x ^ 2 := by rw [add_sq, sq_abs]; ring
  calc ‖-a * (x : ℂ) ^ 2 + b * x‖ ≤ ‖a‖ * x ^ 2 + ‖b‖ * |x| := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ M * x ^ 2 + M * |x| := by gcongr
    _ ≤ 2 * M * (1 + |x|) ^ 2 := by
        rw [hsq]; nlinarith [mul_nonneg hM hx, mul_nonneg hM (sq_nonneg x)]

/-- Second-order Taylor bound by the mean value inequality, applied twice. -/
private lemma taylor2 (E r r2 : ℝ → ℂ) (t s Bx : ℝ) (hst : |s - t| ≤ 1)
    (hE : ∀ σ, HasDerivAt E (r σ * E σ) σ) (hr : ∀ σ, HasDerivAt r (r2 σ) σ)
    (hbound : ∀ σ ∈ Metric.closedBall t 1, ‖(r2 σ + r σ ^ 2) * E σ‖ ≤ Bx) :
    ‖E s - E t - ((s - t : ℝ) : ℂ) * (r t * E t)‖ ≤ Bx * (s - t) ^ 2 := by
  have htB : t ∈ Metric.closedBall t 1 := Metric.mem_closedBall_self zero_le_one
  have hE1 : ∀ σ, HasDerivAt (fun σ => r σ * E σ) ((r2 σ + r σ ^ 2) * E σ) σ := fun σ =>
    ((hr σ).mul (hE σ)).congr_deriv (by ring)
  have hMVT1 : ∀ σ ∈ Metric.closedBall t 1, ‖r σ * E σ - r t * E t‖ ≤ Bx * ‖σ - t‖ :=
    fun σ hσ => Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ => r σ * E σ) (fun σ _ => (hE1 σ).hasDerivWithinAt) hbound
      (convex_closedBall t 1) htB hσ
  have hg : ∀ σ, HasDerivAt (fun σ => E σ - ((σ - t : ℝ) : ℂ) * (r t * E t))
      (r σ * E σ - r t * E t) σ := by
    intro σ
    have h1 := (((hasDerivAt_id σ).sub_const t).ofReal_comp).mul_const (r t * E t)
    exact ((hE σ).sub h1).congr_deriv (by simp)
  have hS : ∀ σ ∈ Metric.closedBall t |s - t|, ‖r σ * E σ - r t * E t‖ ≤ Bx * |s - t| := by
    intro σ hσ
    rw [Metric.mem_closedBall, Real.dist_eq] at hσ
    have hσB : σ ∈ Metric.closedBall t 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq]; linarith
    have hBx : 0 ≤ Bx := (norm_nonneg _).trans (hbound t htB)
    calc _ ≤ Bx * ‖σ - t‖ := hMVT1 σ hσB
      _ ≤ Bx * |s - t| := by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hσ hBx
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => E σ - ((σ - t : ℝ) : ℂ) * (r t * E t))
    (fun σ _ => (hg σ).hasDerivWithinAt) hS (convex_closedBall t |s - t|)
    (Metric.mem_closedBall_self (abs_nonneg _))
    (by rw [Metric.mem_closedBall, Real.dist_eq])
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at h2
  calc _ = ‖E s - ((s - t : ℝ) : ℂ) * (r t * E t) - E t‖ := by ring_nf
    _ ≤ Bx * |s - t| * |s - t| := h2
    _ = Bx * (s - t) ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring

private lemma base_SD (α α' α'' w w' w'' : ℝ → ℂ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : ∀ s, HasDerivAt α' (α'' s) s)
    (hα'' : Continuous α'') (hw : ∀ s, HasDerivAt w (w' s) s)
    (hw' : ∀ s, HasDerivAt w' (w'' s) s) (hw'' : Continuous w'')
    (hpos : ∀ s, 0 < (α s).re) (t : ℝ) (q : ℂ[X]) (k : ℕ) :
    SD k 0 (fun s => gpoly q (α s) (w s) (hpos s))
      (gpoly (q * (C (-α' t) * X ^ 2 + C (w' t) * X)) (α t) (w t) (hpos t)) t := by
  have hBc : IsCompact (Metric.closedBall t (1 : ℝ)) := isCompact_closedBall t 1
  have htB : t ∈ Metric.closedBall t (1 : ℝ) := Metric.mem_closedBall_self zero_le_one
  have cα : Continuous α := continuous_iff_continuousAt.mpr fun s => (hα s).continuousAt
  have cα' : Continuous α' := continuous_iff_continuousAt.mpr fun s => (hα' s).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun s => (hw s).continuousAt
  have cw' : Continuous w' := continuous_iff_continuousAt.mpr fun s => (hw' s).continuousAt
  obtain ⟨M1, hM1⟩ := hBc.exists_bound_of_continuousOn cα'.continuousOn
  obtain ⟨M2, hM2⟩ := hBc.exists_bound_of_continuousOn hα''.continuousOn
  obtain ⟨M3, hM3⟩ := hBc.exists_bound_of_continuousOn cw'.continuousOn
  obtain ⟨M4, hM4⟩ := hBc.exists_bound_of_continuousOn hw''.continuousOn
  obtain ⟨M5, hM5⟩ := hBc.exists_bound_of_continuousOn cw.continuousOn
  set M := |M1| + |M2| + |M3| + |M4| + |M5| with hMdef
  have hM0 : 0 ≤ M := by positivity
  have a1 := abs_nonneg M1; have a2 := abs_nonneg M2; have a3 := abs_nonneg M3
  have a4 := abs_nonneg M4; have a5 := abs_nonneg M5
  have b1 : ∀ s ∈ Metric.closedBall t (1 : ℝ), ‖α' s‖ ≤ M := fun s hs =>
    (hM1 s hs).trans (by linarith [le_abs_self M1])
  have b2 : ∀ s ∈ Metric.closedBall t (1 : ℝ), ‖α'' s‖ ≤ M := fun s hs =>
    (hM2 s hs).trans (by linarith [le_abs_self M2])
  have b3 : ∀ s ∈ Metric.closedBall t (1 : ℝ), ‖w' s‖ ≤ M := fun s hs =>
    (hM3 s hs).trans (by linarith [le_abs_self M3])
  have b4 : ∀ s ∈ Metric.closedBall t (1 : ℝ), ‖w'' s‖ ≤ M := fun s hs =>
    (hM4 s hs).trans (by linarith [le_abs_self M4])
  have b5 : ∀ s ∈ Metric.closedBall t (1 : ℝ), ‖w s‖ ≤ M := fun s hs =>
    (hM5 s hs).trans (by linarith [le_abs_self M5])
  obtain ⟨s0, -, hmin⟩ := hBc.exists_isMinOn ⟨t, htB⟩
    (Complex.continuous_re.comp cα).continuousOn
  have hc : 0 < (α s0).re := hpos s0
  have hcle : ∀ s ∈ Metric.closedBall t (1 : ℝ), (α s0).re ≤ (α s).re := fun s hs => hmin hs
  obtain ⟨K, hK0, hK⟩ := weight_bound (k + 4) q hc M
  have hA0 : 0 ≤ (2 * M + 4 * M ^ 2) * K := by positivity
  intro ε hε
  have hball : ∀ᶠ s in 𝓝 t, |s - t| < min 1 (ε / ((2 * M + 4 * M ^ 2) * K + 1)) := by
    filter_upwards [Metric.ball_mem_nhds t (lt_min one_pos
      (by positivity : 0 < ε / ((2 * M + 4 * M ^ 2) * K + 1)))] with s hs
    rwa [Metric.mem_ball, Real.dist_eq] at hs
  filter_upwards [hball] with s hs
  have hs1 : |s - t| ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have hsε : |s - t| ≤ ε / ((2 * M + 4 * M ^ 2) * K + 1) := (hs.trans_le (min_le_right _ _)).le
  have hfin : (2 * M + 4 * M ^ 2) * K * (s - t) ^ 2 ≤ ε * |s - t| := by
    have h1 : (2 * M + 4 * M ^ 2) * K * |s - t| ≤ ε := by
      calc (2 * M + 4 * M ^ 2) * K * |s - t| ≤ ((2 * M + 4 * M ^ 2) * K + 1) * |s - t| := by
            nlinarith [abs_nonneg (s - t)]
        _ ≤ ((2 * M + 4 * M ^ 2) * K + 1) * (ε / ((2 * M + 4 * M ^ 2) * K + 1)) :=
            mul_le_mul_of_nonneg_left hsε (by positivity)
        _ = ε := by field_simp
    calc (2 * M + 4 * M ^ 2) * K * (s - t) ^ 2 =
          ((2 * M + 4 * M ^ 2) * K * |s - t|) * |s - t| := by rw [mul_assoc _ |s - t|, abs_mul_abs_self]; ring
      _ ≤ ε * |s - t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  refine (seminorm_le_bound ℂ k 0 _
    (by positivity : (0 : ℝ) ≤ (2 * M + 4 * M ^ 2) * K * (s - t) ^ 2) fun x => ?_).trans hfin
  rw [norm_iteratedFDeriv_zero]
  have hval : (gpoly q (α s) (w s) (hpos s) - gpoly q (α t) (w t) (hpos t) -
      ((s - t : ℝ) : ℂ) • gpoly (q * (C (-α' t) * X ^ 2 + C (w' t) * X)) (α t) (w t) (hpos t)) x =
      q.eval (x : ℂ) * (gaussExp (α s) (w s) x - gaussExp (α t) (w t) x -
        ((s - t : ℝ) : ℂ) * ((-α' t * (x : ℂ) ^ 2 + w' t * x) * gaussExp (α t) (w t) x)) := by
    simp only [sub_apply, smul_apply, gpoly_apply, smul_eq_mul, eval_mul, eval_add, eval_C,
      eval_pow, eval_X]
    ring
  rw [hval, norm_mul]
  have hu1 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  have hT := taylor2 (fun σ => gaussExp (α σ) (w σ) x)
    (fun σ => -α' σ * (x : ℂ) ^ 2 + w' σ * x) (fun σ => -α'' σ * (x : ℂ) ^ 2 + w'' σ * x) t s
    ((2 * M + 4 * M ^ 2) * (1 + |x|) ^ 4 * Real.exp (-(α s0).re * x ^ 2 + M * |x|)) hs1
    (fun σ => gaussExp_param_hasDerivAt α α' w w' x σ (hα σ) (hw σ))
    (fun σ => (hα' σ).neg.mul_const _ |>.add ((hw' σ).mul_const _))
    (by
      intro σ hσ
      have hr := norm_lin_le (α' σ) (w' σ) x M (b1 σ hσ) (b3 σ hσ)
      have hr2 := norm_lin_le (α'' σ) (w'' σ) x M (b2 σ hσ) (b4 σ hσ)
      have hE := norm_gaussExp_le (α σ) (w σ) x (hcle σ hσ) (b5 σ hσ)
      have hu24 : (1 + |x|) ^ 2 ≤ (1 + |x|) ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
      rw [norm_mul]
      refine mul_le_mul ?_ hE (norm_nonneg _) (by positivity)
      calc ‖-α'' σ * (x : ℂ) ^ 2 + w'' σ * x + (-α' σ * (x : ℂ) ^ 2 + w' σ * x) ^ 2‖
          ≤ ‖-α'' σ * (x : ℂ) ^ 2 + w'' σ * x‖ + ‖-α' σ * (x : ℂ) ^ 2 + w' σ * x‖ ^ 2 := by
            rw [← norm_pow]; exact norm_add_le _ _
        _ ≤ 2 * M * (1 + |x|) ^ 2 + (2 * M * (1 + |x|) ^ 2) ^ 2 := by
            gcongr
        _ ≤ (2 * M + 4 * M ^ 2) * (1 + |x|) ^ 4 := by
            nlinarith [mul_le_mul_of_nonneg_left hu24 (by positivity : (0 : ℝ) ≤ 2 * M)])
  have hxk : ‖x‖ ^ k * (1 + |x|) ^ 4 ≤ (1 + |x|) ^ (k + 4) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; linarith) k) (by positivity)
  have hKx := hK x
  have hq0 := norm_nonneg (q.eval (x : ℂ))
  have hexp0 := (Real.exp_pos (-(α s0).re * x ^ 2 + M * |x|)).le
  calc ‖x‖ ^ k * (‖q.eval (x : ℂ)‖ * ‖_‖)
      ≤ ‖x‖ ^ k * (‖q.eval (x : ℂ)‖ * ((2 * M + 4 * M ^ 2) * (1 + |x|) ^ 4 *
          Real.exp (-(α s0).re * x ^ 2 + M * |x|) * (s - t) ^ 2)) := by gcongr
    _ = (2 * M + 4 * M ^ 2) * ((‖x‖ ^ k * (1 + |x|) ^ 4) * ‖q.eval (x : ℂ)‖ *
          Real.exp (-(α s0).re * x ^ 2 + M * |x|)) * (s - t) ^ 2 := by ring
    _ ≤ (2 * M + 4 * M ^ 2) * ((1 + |x|) ^ (k + 4) * ‖q.eval (x : ℂ)‖ *
          Real.exp (-(α s0).re * x ^ 2 + M * |x|)) * (s - t) ^ 2 := by gcongr
    _ ≤ (2 * M + 4 * M ^ 2) * K * (s - t) ^ 2 := by gcongr

/-- Induction on the number of `x`-derivatives. -/
private lemma all_SD (α α' α'' w w' w'' : ℝ → ℂ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : ∀ s, HasDerivAt α' (α'' s) s)
    (hα'' : Continuous α'') (hw : ∀ s, HasDerivAt w (w' s) s)
    (hw' : ∀ s, HasDerivAt w' (w'' s) s) (hw'' : Continuous w'')
    (hpos : ∀ s, 0 < (α s).re) (t : ℝ) (n : ℕ) : ∀ (q : ℂ[X]) (k : ℕ),
    SD k n (fun s => gpoly q (α s) (w s) (hpos s))
      (gpoly (q * (C (-α' t) * X ^ 2 + C (w' t) * X)) (α t) (w t) (hpos t)) t := by
  induction n with
  | zero => exact base_SD α α' α'' w w' w'' hα hα' hα'' hw hw' hw'' hpos t
  | succ n ih =>
    intro q k
    apply SD.shift
    have hpath : (fun s => derivCLM ℂ ℂ (gpoly q (α s) (w s) (hpos s))) =
        fun s => gpoly (derivative q) (α s) (w s) (hpos s) +
          (w s • gpoly q (α s) (w s) (hpos s) +
            (-2 * α s) • gpoly (X * q) (α s) (w s) (hpos s)) := by
      funext s
      rw [derivCLM_gpoly]
      ext x
      simp only [gpoly_apply, add_apply, smul_apply, smul_eq_mul, gstep, eval_add, eval_mul,
        eval_sub, eval_C, eval_X]
      ring
    rw [hpath]
    have h := (ih (derivative q) k).add (((ih q k).smul w (w' t) (hw t)).add
      ((ih (X * q) k).smul (fun s => -2 * α s) (-2 * α' t) ((hα t).const_mul (-2))))
    convert h using 1
    rw [derivCLM_gpoly]
    ext x
    simp only [gpoly_apply, add_apply, smul_apply, smul_eq_mul, gstep, eval_add, eval_mul,
      eval_sub, eval_C, eval_X, eval_pow, derivative_mul, derivative_add, derivative_C,
      derivative_X_pow, derivative_X, eval_one, zero_mul, zero_add]
    push_cast
    ring

/-- **Gaussian paths are differentiable in the Schwartz topology.** Let `α, w : ℝ → ℂ` be twice
differentiable with continuous second derivatives and `Re α > 0`, and let `λ` be differentiable at
`t`. Then `ψ_s(x) = λ(s) e^{-α(s)x² + w(s)x}` is differentiable at `t` in `𝓢(ℝ, ℂ)`, with
derivative `ψ'(x) = (λ'(t) + λ(t)(-α'(t)x² + w'(t)x)) e^{-α(t)x² + w(t)x}`. -/
theorem gaussian_path_hasDeriv (α α' α'' w w' w'' lam : ℝ → ℂ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : ∀ s, HasDerivAt α' (α'' s) s)
    (hα'' : Continuous α'') (hw : ∀ s, HasDerivAt w (w' s) s)
    (hw' : ∀ s, HasDerivAt w' (w'' s) s) (hw'' : Continuous w'')
    (hpos : ∀ s, 0 < (α s).re) (t : ℝ) (lam' : ℂ) (hlam : HasDerivAt lam lam' t)
    (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ s x, ψ s x = lam s * Complex.exp (-α s * (x : ℂ) ^ 2 + w s * x))
    (ψ' : 𝓢(ℝ, ℂ))
    (hψ' : ∀ x : ℝ, ψ' x = (lam' + lam t * (-α' t * (x : ℂ) ^ 2 + w' t * x)) *
      Complex.exp (-α t * (x : ℂ) ^ 2 + w t * x)) :
    Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') := by
  have hpath : ψ = fun s => lam s • gpoly 1 (α s) (w s) (hpos s) := by
    funext s
    ext x
    rw [hψ, smul_apply, gpoly_apply, smul_eq_mul, eval_one, one_mul]
    rfl
  have hder : ψ' = lam' • gpoly 1 (α t) (w t) (hpos t) +
      lam t • gpoly (1 * (C (-α' t) * X ^ 2 + C (w' t) * X)) (α t) (w t) (hpos t) := by
    ext x
    rw [hψ']
    simp only [add_apply, smul_apply, gpoly_apply, smul_eq_mul, eval_one, one_mul, eval_add,
      eval_mul, eval_C, eval_pow, eval_X, gaussExp]
    ring
  rw [hpath, hder]
  exact tendsto_of_SD fun k n =>
    (all_SD α α' α'' w w' w'' hα hα' hα'' hw hw' hw'' hpos t n 1 k).smul lam lam' hlam

end Coelestis.QuantumDynamics
