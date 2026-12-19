import Coelestis.AdvancedQuantum.CompactSupportRegularSolution

/-!
# QA-07 · Zeros of the Jost function in the upper half-plane are finitely many bound states

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a real potential
supported in `[0, R]`, let `F(k) = W(φ, e^{ikr})(R)` be the Jost function of QA-43
(`jostFunction`). Every zero of `F` in the open upper half-plane lies on the positive imaginary
axis, `k = iκ` with `κ > 0`, its binding energy is bounded by the depth of the potential
(`κ² < M` whenever `-V ≤ M` on `[0, R]`), and there are only finitely many such zeros. These are
the bound states that Levinson's theorem counts.

**Setting and assumptions.** As in `CompactSupportRegularSolution`: `0 ≤ R`, `V : ℝ → ℂ`
continuous on `[0, R]` and real there (`(V r).im = 0`); for the energy bound, a real `M` with
`-(V r).re ≤ M` on `[0, R]`. Values of `V` outside `[0, R]` are not used.

**Proof sketch.** At a zero of `F` the edge data satisfy `φ'(R) = ik φ(R)`. With `G = conj φ · φ'`
one has `G(0) = 0` and `G' = |φ'|² + (V - k²)|φ|²` (computed for the clamped potential on all of
`ℝ`, where `V` is real and bounded below by `-M` everywhere).
* `Re k · Im G` has derivative `-2 (Re k)² Im k |φ|² ≤ 0`, so it is antitone; its value at `R` is
  `(Re k)² |φ(R)|² ≥ 0`. Hence `Re k = 0` or `φ(R) = 0`.
* With `k = iκ`, `Re G` has derivative `|φ'|² + (V + κ²)|φ|²`, which is `≥ 0` if `κ² ≥ M`; then
  `Re G(R) = -κ |φ(R)|² ≥ 0` forces `φ(R) = 0`.
* `φ(R) = 0` together with `φ'(R) = ik φ(R) = 0` contradicts `φ'(0) = 1` by uniqueness for the
  linear first-order system (`ODE_solution_unique_univ`).
* Finiteness: the zeros lie in a closed ball; if infinitely many, they accumulate, and the entire
  function `F` vanishes identically by the identity theorem, contradicting `F(1) ≠ 0`
  (`jostFunction_ne_zero_of_real`). Accumulation at `k = 0` is excluded by the same argument, so
  no assumption on `F(0)` is needed.

**Results.**
* `jostFunction_upper_zero_re_eq_zero`: a zero with `Im k > 0` has `Re k = 0`.
* `jostFunction_upper_zero_im_sq_lt`: such a zero has `(Im k)² < M`.
* `jostFunction_upper_zero_eq`: such a zero is `k = iκ` with `0 < κ` and `κ² < M`.
* `jostFunction_no_upper_zero_of_nonneg`: no such zero when `V ≥ 0` on `[0, R]`.
* `jostFunction_upper_zeros_finite`: the set `{k | 0 < Im k ∧ F k = 0}` is finite.

**Not covered.** The phase shift and the argument-principle / winding-number count that is
Levinson's theorem itself; large-`|k|` asymptotics of `F`; the threshold (half-bound) case
`F(0) = 0`; simplicity of the zeros; potentials that are not compactly supported; higher partial
waves.

Catalogue: partial QA-07, built on QA-43.
-/

set_option autoImplicit false

open Set Complex Filter Topology ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-! ### Helper lemmas -/

private lemma jzf_clamp_mem {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : max 0 (min R s) ∈ Icc 0 R :=
  ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩

private lemma jzf_clampedPotential_bounded {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : ∃ B, ∀ s, ‖clampedPotential R V s‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  exact ⟨B, fun s => hB _ (jzf_clamp_mem hR s)⟩

private lemma jzf_radialSystem_norm_le {W : ℝ → ℂ} {B : ℝ} (hWb : ∀ s, ‖W s‖ ≤ B) (E : ℂ)
    (s : ℝ) (z : ℂ × ℂ) : ‖radialSystem W E s z‖ ≤ (1 + B + ‖E‖) * ‖z‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hWb 0)
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  rw [radialSystem, norm_prod_le_iff]
  refine ⟨?_, ?_⟩
  · dsimp only
    nlinarith [norm_nonneg E]
  · dsimp only
    rw [norm_mul]
    have hWE : ‖W s - E‖ ≤ B + ‖E‖ := (norm_sub_le _ _).trans (by linarith [hWb s])
    calc ‖W s - E‖ * ‖z.1‖ ≤ (B + ‖E‖) * ‖z‖ :=
          mul_le_mul hWE h1 (norm_nonneg _) (by linarith [norm_nonneg E])
      _ ≤ (1 + B + ‖E‖) * ‖z‖ := by nlinarith

private lemma jzf_radialSystem_lipschitz {W : ℝ → ℂ} {B : ℝ} (hWb : ∀ s, ‖W s‖ ≤ B) (E : ℂ)
    (t : ℝ) : LipschitzWith (Real.toNNReal (1 + B + ‖E‖)) (radialSystem W E t) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hWb 0)
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  have hsub : radialSystem W E t z - radialSystem W E t w = radialSystem W E t (z - w) := by
    ext
    · simp [radialSystem]
    · simp [radialSystem]; ring
  rw [dist_eq_norm, dist_eq_norm, hsub, Real.coe_toNNReal _ (by positivity)]
  exact jzf_radialSystem_norm_le hWb E t _

/-- The edge data of the regular solution never vanish together. -/
private lemma jzf_edge_ne_zero {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) (h1 : regularSolution R V k R = 0) (h2 : regularSolutionDeriv R V k R = 0) :
    False := by
  obtain ⟨B, hB⟩ := jzf_clampedPotential_bounded hR hV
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
  have heq := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := R)
    (fun t => (jzf_radialSystem_lipschitz hB (k ^ 2) t).lipschitzOnWith)
    (fun t => ⟨hg t, trivial⟩) (fun t => ⟨hz t, trivial⟩) (by simp [g, h1, h2])
  have h0 := congrArg (fun f => (f 0).2) heq
  simp [g, (regularSolution_zero R V k).2] at h0

/-- At a zero of the Jost function the edge data satisfy `φ'(R) = ik φ(R)`. -/
private lemma jzf_edge_of_zero {R : ℝ} {V : ℝ → ℂ} {k : ℂ} (hF : jostFunction R V k = 0) :
    regularSolutionDeriv R V k R = I * k * regularSolution R V k R := by
  rw [jostFunction_eq_edge, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), sub_eq_zero]
    at hF
  rw [← hF]; ring

/-- Derivative of `conj φ · φ'` along `r`, for the clamped potential. -/
private lemma jzf_hasDerivAt_G {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) (r : ℝ) :
    HasDerivAt (fun r => conj (regularSolution R V k r) * regularSolutionDeriv R V k r)
      (conj (regularSolutionDeriv R V k r) * regularSolutionDeriv R V k r +
        conj (regularSolution R V k r) *
          ((clampedPotential R V r - k ^ 2) * regularSolution R V k r)) r := by
  obtain ⟨h1, h2⟩ := regularSolution_hasDerivAt R V hR hV k r
  exact h1.star.mul h2

/-! ### Location of the zeros -/

/-- A zero of the Jost function in the open upper half-plane lies on the imaginary axis. -/
theorem jostFunction_upper_zero_re_eq_zero (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ)
    (hk : 0 < k.im) (hF : jostFunction R V k = 0) : k.re = 0 := by
  have hWim : ∀ s, (clampedPotential R V s).im = 0 := fun s => hReal _ (jzf_clamp_mem hR s)
  let f : ℝ → ℝ := fun r =>
    k.re * (conj (regularSolution R V k r) * regularSolutionDeriv R V k r).im
  have hf : ∀ r, HasDerivAt f
      (-(2 * k.re ^ 2 * k.im) * Complex.normSq (regularSolution R V k r)) r := by
    intro r
    have h := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
      (jzf_hasDerivAt_G hR hV k r)).const_mul k.re)
    have hw := hWim r
    convert h using 1
    · ext y; simp [f]
    simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, hw, sq, Complex.normSq_apply]
    ring
  have hanti := antitone_of_hasDerivAt_nonpos hf (fun r => by
    have := Complex.normSq_nonneg (regularSolution R V k r)
    have : 0 ≤ 2 * k.re ^ 2 * k.im := by positivity
    simp only [Pi.zero_apply]
    nlinarith)
  have hle := hanti hR
  have hf0 : f 0 = 0 := by
    simp [f, (regularSolution_zero R V k).1]
  have hfR : f R = k.re ^ 2 * Complex.normSq (regularSolution R V k R) := by
    simp only [f, jzf_edge_of_zero hF]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.normSq_apply]
    ring
  rw [hf0, hfR] at hle
  by_contra hre
  have hpos : 0 < k.re ^ 2 := by positivity
  have hn : Complex.normSq (regularSolution R V k R) = 0 :=
    le_antisymm (by nlinarith [Complex.normSq_nonneg (regularSolution R V k R)])
      (Complex.normSq_nonneg _)
  have ha : regularSolution R V k R = 0 := Complex.normSq_eq_zero.mp hn
  exact jzf_edge_ne_zero hR hV k ha (by rw [jzf_edge_of_zero hF, ha, mul_zero])

/-- A zero of the Jost function in the open upper half-plane has `(Im k)² < M` whenever
`-V ≤ M` on `[0, R]`. -/
theorem jostFunction_upper_zero_im_sq_lt (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (M : ℝ)
    (hM : ∀ r ∈ Icc 0 R, -(V r).re ≤ M) (k : ℂ) (hk : 0 < k.im)
    (hF : jostFunction R V k = 0) : k.im ^ 2 < M := by
  have hre := jostFunction_upper_zero_re_eq_zero R V hR hV hReal k hk hF
  have hWim : ∀ s, (clampedPotential R V s).im = 0 := fun s => hReal _ (jzf_clamp_mem hR s)
  have hWre : ∀ s, -(clampedPotential R V s).re ≤ M := fun s => hM _ (jzf_clamp_mem hR s)
  by_contra hlt0
  have hlt : M ≤ k.im ^ 2 := not_lt.mp hlt0
  let g : ℝ → ℝ := fun r => (conj (regularSolution R V k r) * regularSolutionDeriv R V k r).re
  have hg : ∀ r, HasDerivAt g
      (Complex.normSq (regularSolutionDeriv R V k r) +
        ((clampedPotential R V r).re + k.im ^ 2) * Complex.normSq (regularSolution R V k r)) r := by
    intro r
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (jzf_hasDerivAt_G hR hV k r)
    have hw := hWim r
    convert h using 1
    · ext y; simp [g]
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, hw, hre, sq, Complex.normSq_apply]
    ring
  have hmono := monotone_of_hasDerivAt_nonneg hg (fun r => by
    have h1 := Complex.normSq_nonneg (regularSolutionDeriv R V k r)
    have h2 := Complex.normSq_nonneg (regularSolution R V k r)
    have h3 : 0 ≤ (clampedPotential R V r).re + k.im ^ 2 := by linarith [hWre r]
    simp only [Pi.zero_apply]
    nlinarith)
  have hle := hmono hR
  have hg0 : g 0 = 0 := by
    simp [g, (regularSolution_zero R V k).1]
  have hgR : g R = -k.im * Complex.normSq (regularSolution R V k R) := by
    simp only [g, jzf_edge_of_zero hF]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.normSq_apply, hre]
    ring
  rw [hg0, hgR] at hle
  have hn : Complex.normSq (regularSolution R V k R) = 0 :=
    le_antisymm (by nlinarith [Complex.normSq_nonneg (regularSolution R V k R)])
      (Complex.normSq_nonneg _)
  have ha : regularSolution R V k R = 0 := Complex.normSq_eq_zero.mp hn
  exact jzf_edge_ne_zero hR hV k ha (by rw [jzf_edge_of_zero hF, ha, mul_zero])

/-- Every zero of the Jost function in the open upper half-plane is `k = iκ` with `0 < κ` and
`κ² < M`, for any `M` with `-V ≤ M` on `[0, R]`. -/
theorem jostFunction_upper_zero_eq (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (M : ℝ)
    (hM : ∀ r ∈ Icc 0 R, -(V r).re ≤ M) (k : ℂ) (hk : 0 < k.im)
    (hF : jostFunction R V k = 0) : ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 < M ∧ k = I * κ := by
  refine ⟨k.im, hk, jostFunction_upper_zero_im_sq_lt R V hR hV hReal M hM k hk hF, ?_⟩
  have hre := jostFunction_upper_zero_re_eq_zero R V hR hV hReal k hk hF
  apply Complex.ext <;> simp [hre]

/-- A nonnegative potential has no zero of the Jost function in the open upper half-plane. -/
theorem jostFunction_no_upper_zero_of_nonneg (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hpos : ∀ r ∈ Icc 0 R, 0 ≤ (V r).re) (k : ℂ) (hk : 0 < k.im) :
    jostFunction R V k ≠ 0 := by
  intro hF
  have h := jostFunction_upper_zero_im_sq_lt R V hR hV hReal 0
    (fun r hr => by linarith [hpos r hr]) k hk hF
  nlinarith [sq_nonneg k.im]

/-! ### Finiteness -/

/-- The zeros of the Jost function in the open upper half-plane are finitely many. -/
theorem jostFunction_upper_zeros_finite (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    Set.Finite {k : ℂ | 0 < k.im ∧ jostFunction R V k = 0} := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hM : ∀ r ∈ Icc 0 R, -(V r).re ≤ B := fun r hr => by
    have h := Complex.re_le_norm (-V r)
    rw [norm_neg, Complex.neg_re] at h
    exact h.trans (hB r hr)
  set S := {k : ℂ | 0 < k.im ∧ jostFunction R V k = 0}
  have hsub : S ⊆ Metric.closedBall 0 (B + 1) := by
    rintro k ⟨hk, hF⟩
    obtain ⟨κ, hκ, hκM, rfl⟩ := jostFunction_upper_zero_eq R V hR hV hReal B hM k hk hF
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
    nlinarith
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall 0 (B + 1)) hsub
  have hfreq : ∃ᶠ z in 𝓝[≠] x, jostFunction R V z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hx).mono fun z hz => hz.2
  have han : AnalyticOnNhd ℂ (jostFunction R V) univ := fun z _ =>
    (jostFunction_differentiable R V hR hV).analyticAt z
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ x) hfreq
  exact jostFunction_ne_zero_of_real R V hR hV hReal 1 one_pos (hzero (mem_univ _))

end Coelestis.AdvancedQuantum
