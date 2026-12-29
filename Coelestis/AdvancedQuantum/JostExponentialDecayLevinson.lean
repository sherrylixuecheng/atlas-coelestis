import Coelestis.AdvancedQuantum.JostExponentialDecay
import Coelestis.AdvancedQuantum.JostBoundStateSimple
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# QA-07 · Levinson's theorem for exponentially decaying s-wave potentials

**Theory.** For the s-wave radial equation `-φ'' + V φ = k² φ` on `[0, ∞)` with a real potential
that decays exponentially, `|V(r)| ≤ C e^{-μ r}` with `μ > 0`, let `F = jostFunctionInf V` be the
Jost function of `JostExponentialDecay` (the limit of the cut-off Jost functions, normalised so
that the free Jost function is `-1`). Then:
* every zero of `F` with `Im k > 0` is `iκ` with `κ² ≤ M` for any bound `M ≥ -V` (bound states),
  and it is simple;
* the regular solution at a zero `iκ`, `κ ≥ 0`, decays like `e^{-κ r}` (normalisable bound state;
  bounded half-bound state at `κ = 0`);
* a threshold zero `F(0) = 0` is simple (complex `V` allowed);
* `F` has finitely many zeros in the closed upper half-plane;
* **Levinson's theorem**: for any continuous argument `θ` of `F` on `(0, ∞)`, `θ` has limits at
  `0+` and `+∞` and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`, `N` the number of zeros in the open
  upper half-plane. With the phase shift `δ = -θ` this is `δ(0) - δ(∞) = π (N + ½·[F(0) = 0])`.

**Setting and assumptions** (explicit hypotheses): `V : ℝ → ℂ` continuous on `[0, ∞)`,
`‖V r‖ ≤ C e^{-μ r}` for `r ≥ 0`, `0 < μ`, and (except for the threshold result and finiteness)
`Im V = 0` on `[0, ∞)`. s-wave only.

**Proof sketch.**
* Zeros on the imaginary axis (Hurwitz, existence half): the cut-off Jost functions `F_R` converge
  uniformly on a small closed disc around a zero `k₀` of `F` on whose boundary `F ≠ 0` (isolated
  zeros; `F ≢ 0` because `F → -1`). If `F_R` had no zero in the disc, the maximum modulus principle
  for `1/F_R` would give `|F_R(k₀)| ≥ min_{∂D}|F|/2`, contradicting `F_R(k₀) → 0`. The zeros of
  `F_R` in the upper half-plane are `iκ` with `κ² < M` (QA-44); letting the disc shrink gives
  `Re k₀ = 0` and `(Im k₀)² ≤ M`.
* Decay at a zero `iκ`: `F_t(iκ) = F_t - F = ∫_t^∞ e^{-κ s} V φ`, and
  `(e^{κ r} φ)' = -e^{2κ r} F_r(iκ)`. A bound `|φ| ≤ A e^{a r}` with `a < κ + μ` therefore improves
  to `|φ| ≤ A' e^{max(a - μ/2, -κ) r}`; starting from Gronwall's `|φ| ≤ r e^{κ r} K`, finitely many
  steps give `|φ| ≤ A e^{-κ r}`.
* Derivative identity for the cut-off Jost function at any `k` (energy Wronskian):
  `φ(R) e^{-ikR} (F_R'(k) - iR F_R(k)) = e^{-ikR} F_R(k) ∂ₖφ(R) + i φ(R)² + 2k ∫₀ᴿ φ²`.
* Simplicity at `iκ`, `κ > 0`: if `F'(iκ) = 0`, then `F_R'(iκ) → 0` (Weierstrass), and with the
  decay, `|F_R(iκ)| ≤ c e^{-(2κ+μ)R}` and the Cauchy estimate for `∂ₖφ(R)`, the identity forces
  `∫₀ᴿ φ² → 0`; but `∫₀¹ φ² > 0`.
* Threshold: if `F(0) = F'(0) = 0`, the identity at `k = 0` gives `φ(0, R) → 0`; then
  `φ(r) = -∫_r^∞ φ'` with `|φ'(t)| = |F_t(0)| ≤ C sup|φ| e^{-μ t}/μ` forces `φ = 0` on `[r₁, ∞)`,
  contradicting uniqueness for the radial equation.
* Finiteness: the zeros in the closed upper half-plane lie in a compact set inside the strip of
  analyticity; an accumulation point would force `F ≡ 0`.
* Count: the round-2 winding argument (`JostLevinson`), copied here with differentiability required
  only on the closed upper half-plane.

**Not covered.** Higher partial waves for non-compact potentials; potentials with only
`∫ r|V| < ∞` (no exponential decay); the Jost solution `f(k, r)` itself; the phase shift read off
the wave function (the compact-support version is QA-07.5).

Catalogue: QA-07.27–QA-07.31 (drafts). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-! ### Helper lemmas -/

private lemma jlz_C_nonneg {V : ℝ → ℂ} {C μ : ℝ}
    (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) : 0 ≤ C := by
  have h := hC 0 le_rfl
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  exact (norm_nonneg _).trans h

private lemma jlz_phi_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) : Continuous (regularSolution R V k) :=
  continuous_iff_continuousAt.mpr fun r =>
    (regularSolution_hasDerivAt R V hR hV k r).1.continuousAt

private lemma jlz_phid_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) : Continuous (regularSolutionDeriv R V k) :=
  continuous_iff_continuousAt.mpr fun r =>
    (regularSolution_hasDerivAt R V hR hV k r).2.continuousAt

/-- `∫_a^b e^{cs} ds = (e^{cb} - e^{ca})/c`. -/
private lemma jlz_integral_exp {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ s in a..b, Real.exp (c * s) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.exp (c * s) / c) (Real.exp (c * s)) s := by
    intro s
    have h := (((hasDerivAt_id' s).const_mul c).exp).div_const c
    refine h.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (c * s)).intervalIntegrable _ _)]
  ring

/-- `R e^{-bR} → 0` for `b > 0`. -/
private lemma jlz_tendsto_mul_exp {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => R * Real.exp (-(b * R))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Tendsto.const_mul_atTop hb tendsto_id)).const_mul (1 / b)
  rw [mul_zero] at h
  refine h.congr fun R => ?_
  simp only [Function.comp, id, pow_one]
  field_simp

/-- `e^{-bR} → 0` for `b > 0`. -/
private lemma jlz_tendsto_exp {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => Real.exp (-(b * R))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hb tendsto_id)

/-- `F_{R'} - F_R = -∫_R^{R'} e^{iks} V φ_{R'}` for `0 ≤ R ≤ R'`. -/
private lemma jlz_jost_sub_eq {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) (k : ℂ) {R R' : ℝ}
    (hR : 0 ≤ R) (hRR : R ≤ R') :
    jostFunction R' V k - jostFunction R V k =
      -∫ s in R..R', exp (I * k * s) * V s * regularSolution R' V k s := by
  have hR' : 0 ≤ R' := hR.trans hRR
  have hVR' : ContinuousOn V (Icc 0 R') := hV.mono Icc_subset_Ici_self
  have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
  let g : ℝ → ℂ := fun s => exp (I * k * s) * V s * regularSolution R' V k s
  have hgc : ContinuousOn g (Icc 0 R') := by
    have h1 : Continuous (regularSolution R' V k) := jlz_phi_continuous hR' hVR' k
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

private lemma jlz_radialSystem_lipschitz {W : ℝ → ℂ} {B : ℝ} (hWb : ∀ s, ‖W s‖ ≤ B) (E : ℂ)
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
private lemma jlz_pair_ne_zero {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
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
    (fun t => (jlz_radialSystem_lipschitz hBc (k ^ 2) t).lipschitzOnWith)
    (fun t => ⟨hg t, trivial⟩) (fun t => ⟨hz t, trivial⟩) (by simp [g, h1, h2])
  have h0 := congrArg (fun f => (f 0).2) heq
  simp [g, (regularSolution_zero R V k).2] at h0

/-- For a real potential the regular solution at `k = iκ` is real. -/
private lemma jlz_phi_real {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (κ : ℝ) (r : ℝ) :
    regularSolution R V (I * κ) r = ((regularSolution R V (I * κ) r).re : ℂ) := by
  have hc : conj (I * (κ : ℂ)) = -(I * κ) := by simp [map_mul, conj_ofReal]
  have h1 := (regularSolution_conj R V hR hV hReal (I * κ) r).1
  rw [hc, (regularSolution_neg R V (I * κ) r).1] at h1
  exact (Complex.conj_eq_iff_re.mp h1.symm).symm

/-- Cauchy estimate for `∂ₖ φ(k, R)` on a circle of radius `μ/2`. -/
private lemma jlz_dphi_bound (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    {R : ℝ} (hR : 0 ≤ R) (k : ℂ) :
    ‖deriv (fun q => regularSolution R V q R) k‖ ≤
      R * Real.exp ((|k.im| + μ / 2) * R) * Real.exp (C * (1 / μ + 1 / μ ^ 2)) / (μ / 2) := by
  have hd := (regularSolution_differentiable R V hR (hV.mono Icc_subset_Ici_self) R).1
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hμ) hd.diffContOnCl ?_
  intro z hz
  have h1 := regularSolution_norm_le_exp_decay V C μ hμ hV hC R hR z R ⟨hR, le_rfl⟩
  have him : |z.im| ≤ |k.im| + μ / 2 := by
    have h2 := Complex.abs_im_le_norm (z - k)
    rw [mem_sphere, dist_eq_norm] at hz
    rw [hz, Complex.sub_im] at h2
    have := abs_sub_abs_le_abs_sub z.im k.im
    linarith
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right him hR)) hR) (Real.exp_pos _).le

/-! ### Hurwitz's theorem (existence of nearby zeros) -/

/-- If `f_R → g` uniformly on a closed disc, the `f_R` are entire, `g(z₀) = 0` and `g ≠ 0` on
the boundary circle, then eventually `f_R` has a zero in the open disc. -/
private lemma jlz_hurwitz {f : ℝ → ℂ → ℂ} {g : ℂ → ℂ} {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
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

/-! ### The Jost function is not identically zero -/

private lemma jlz_far {F : ℂ → ℂ}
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

/-- The zeros of `F` do not accumulate at any point of the strip `Im k > -μ/2`. -/
private lemma jlz_not_frequently_zero (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    {z : ℂ} (hz : -(μ / 2) < z.im) :
    ¬ ∃ᶠ w in 𝓝[≠] z, jostFunctionInf V w = 0 := by
  intro hfr
  have hEq := (jostFunctionInf_analyticOnNhd V C μ hμ hV hC).2.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt (-(μ / 2))).isPreconnected hz hfr
  obtain ⟨ρ, hρ0, hρ⟩ := jlz_far (jostFunctionInf_tendsto_neg_one V C μ hμ hV hC)
  have hmem : ((ρ : ℝ) : ℂ) ∈ {k : ℂ | -(μ / 2) < k.im} := by
    show -(μ / 2) < ((ρ : ℂ)).im
    simp only [Complex.ofReal_im]
    linarith
  exact hρ ρ (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0])
    (hEq hmem)

/-! ### Zeros in the upper half-plane lie on the imaginary axis -/

/-- **Bound states on the imaginary axis.** For a real potential with `|V(r)| ≤ C e^{-μ r}`, every
zero `k` of the Jost function with `Im k > 0` has `Re k = 0`, and `(Im k)² ≤ M` for every `M` with
`-V ≤ M` on `[0, ∞)`. -/
theorem jostFunctionInf_upper_zero_eq (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (M : ℝ) (hM : ∀ r, 0 ≤ r → -(V r).re ≤ M)
    (k : ℂ) (hk : 0 < k.im) (hZero : jostFunctionInf V k = 0) :
    k.re = 0 ∧ k.im ^ 2 ≤ M := by
  have hkS : -(μ / 2) < k.im := by linarith
  have hev : ∀ᶠ w in 𝓝[≠] k, jostFunctionInf V w ≠ 0 :=
    not_frequently.mp (jlz_not_frequently_zero V C μ hμ hV hC hkS)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hε₀w⟩ := hev
  have hU : IsOpen {k : ℂ | -(μ / 2) < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hTLU := jostFunctionInf_tendstoLocallyUniformlyOn V C μ hμ hV hC
  have hDiff := (jostFunctionInf_analyticOnNhd V C μ hμ hV hC).1
  -- For every small radius, a cut-off Jost function has a zero `iκ` within that radius.
  have hsmall : ∀ ε, 0 < ε → ε < min ε₀ k.im → |k.re| < ε ∧ (k.im - ε) ^ 2 < M := by
    intro ε hε hεlt
    have hε1 : ε < ε₀ := hεlt.trans_le (min_le_left _ _)
    have hε2 : ε < k.im := hεlt.trans_le (min_le_right _ _)
    have hball_im : ∀ w ∈ closedBall k ε, k.im - ε ≤ w.im := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have h := Complex.abs_im_le_norm (w - k)
      rw [Complex.sub_im] at h
      linarith [neg_abs_le (w.im - k.im)]
    have hsub : closedBall k ε ⊆ {k : ℂ | -(μ / 2) < k.im} := fun w hw => by
      show -(μ / 2) < w.im
      linarith [hball_im w hw]
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hTLU _ hsub
      (isCompact_closedBall k ε)
    have hgne : ∀ z ∈ sphere k ε, jostFunctionInf V z ≠ 0 := by
      intro z hz
      have hzk : z ≠ k := by
        intro h; rw [h, mem_sphere, dist_self] at hz; linarith
      exact hε₀w (show dist z k < ε₀ by rw [mem_sphere] at hz; rw [hz]; exact hε1) hzk
    have hH := jlz_hurwitz hε hunif
      (eventually_atTop.mpr ⟨0, fun R hR =>
        jostFunction_differentiable R V hR (hV.mono Icc_subset_Ici_self)⟩)
      (hDiff.continuousOn.mono hsub) hZero hgne
    obtain ⟨R, ⟨z, hz, hFz⟩, hR⟩ := (hH.and (eventually_ge_atTop 0)).exists
    have hzim : 0 < z.im := by linarith [hball_im z (ball_subset_closedBall hz)]
    obtain ⟨κ, hκ, hκM, rfl⟩ := jostFunction_upper_zero_eq R V hR (hV.mono Icc_subset_Ici_self)
      (fun r hr => hReal r hr.1) M (fun r hr => hM r hr.1) z hzim hFz
    have hdist : ‖k - I * κ‖ < ε := by rw [mem_ball, dist_eq_norm] at hz; rwa [norm_sub_rev]
    have hre := Complex.abs_re_le_norm (k - I * κ)
    have him := Complex.abs_im_le_norm (k - I * κ)
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    refine ⟨by simpa using hre.trans_lt hdist, ?_⟩
    have h1 : k.im - ε < κ := by
      have := (le_abs_self _).trans him
      simp at this
      linarith
    have h2 : 0 < k.im - ε := by linarith
    calc (k.im - ε) ^ 2 < κ ^ 2 := by nlinarith
      _ < M := hκM
  have hδ : 0 < min ε₀ k.im := lt_min hε₀ hk
  have hevε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |k.re| < ε ∧ (k.im - ε) ^ 2 < M := by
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
  refine ⟨abs_nonpos_iff.mp hre0, le_of_tendsto hsq (hevε.mono fun ε h => h.2.le)⟩

/-! ### Decay of the regular solution at a zero `iκ` -/

/-- Tail estimate on the imaginary axis: if `|φ(iκ, s)| ≤ A e^{a s}` for `s ≥ r₁` (every cut-off)
with `a < κ + μ`, then `|F(iκ) - F_t(iκ)| ≤ C A e^{(a - κ - μ) t}/(κ + μ - a)` for `t ≥ max 0 r₁`. -/
private lemma jlz_tail_bound (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    {κ : ℝ} (hκ : 0 ≤ κ) {a A r₁ : ℝ} (ha : a < κ + μ)
    (hA : ∀ R s, r₁ ≤ s → s ≤ R → ‖regularSolution R V (I * κ) s‖ ≤ A * Real.exp (a * s))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : r₁ ≤ t) :
    ‖jostFunctionInf V (I * κ) - jostFunction t V (I * κ)‖ ≤
      C * A * Real.exp ((a - κ - μ) * t) / (κ + μ - a) := by
  have hC0 := jlz_C_nonneg hC
  have hA0 : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hA t t ht le_rfl)
    nlinarith [Real.exp_pos (a * t)]
  have hlim := (jostFunctionInf_tendsto V C μ μ hμ hμ hV hC (I * κ)
    (by simp [abs_of_nonneg hκ])).1
  refine le_of_tendsto ((hlim.sub_const _).norm) (eventually_atTop.mpr ⟨t, fun R' hR' => ?_⟩)
  rw [jlz_jost_sub_eq hV (I * κ) ht0 hR', norm_neg]
  have hbound : ∀ s ∈ Ioc t R', ‖exp (I * (I * κ) * s) * V s * regularSolution R' V (I * κ) s‖ ≤
      C * A * Real.exp ((a - κ - μ) * s) := by
    intro s hs
    have hs0 : 0 ≤ s := ht0.trans hs.1.le
    have hφ := hA R' s (ht.trans hs.1.le) hs.2
    have hVs := hC s hs0
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (I * (I * (κ : ℂ)) * (s : ℂ)).re = -(κ * s) := by simp
    rw [hre]
    calc Real.exp (-(κ * s)) * ‖V s‖ * ‖regularSolution R' V (I * κ) s‖
        ≤ Real.exp (-(κ * s)) * (C * Real.exp (-(μ * s))) * (A * Real.exp (a * s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hVs (Real.exp_pos _).le) hφ (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg hC0 (Real.exp_pos _).le))
      _ = C * A * Real.exp ((a - κ - μ) * s) := by
          rw [show (a - κ - μ) * s = -(κ * s) + -(μ * s) + a * s by ring, Real.exp_add,
            Real.exp_add]
          ring
  refine (intervalIntegral.norm_integral_le_of_norm_le hR'
    (Eventually.of_forall fun s hs => hbound s hs)
    ((by fun_prop : Continuous fun s : ℝ => C * A * Real.exp ((a - κ - μ) * s)).intervalIntegrable
      _ _)).trans ?_
  have hc : a - κ - μ ≠ 0 := (by linarith : a - κ - μ < 0).ne
  have hd : 0 < κ + μ - a := by linarith
  rw [intervalIntegral.integral_const_mul, jlz_integral_exp hc]
  have heq : (Real.exp ((a - κ - μ) * R') - Real.exp ((a - κ - μ) * t)) / (a - κ - μ) =
      (Real.exp ((a - κ - μ) * t) - Real.exp ((a - κ - μ) * R')) / (κ + μ - a) := by
    have hd' := hd.ne'
    field_simp
    ring
  rw [heq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by linarith [Real.exp_pos ((a - κ - μ) * R')]) hd.le) (mul_nonneg hC0 hA0)

/-- At a zero `iκ` (`κ ≥ 0`): the edge relation `φ'(t) + κ φ(t) = -e^{κ t} F_t(iκ)`. -/
private lemma jlz_edge_imag (V : ℝ → ℂ) (κ t : ℝ) :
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

/-- One bootstrap step: `|φ| ≤ A e^{a s}` with `a < κ + μ` improves to
`|φ| ≤ A' e^{max(a - μ/2, -κ) s}` at a zero `iκ` of `F`. -/
private lemma jlz_step (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hZero : jostFunctionInf V (I * κ) = 0) {a A : ℝ} (ha : a < κ + μ)
    (hA : ∀ R s, 0 ≤ s → s ≤ R → ‖regularSolution R V (I * κ) s‖ ≤ A * Real.exp (a * s)) :
    ∃ A' : ℝ, ∀ R s, 0 ≤ s → s ≤ R →
      ‖regularSolution R V (I * κ) s‖ ≤ A' * Real.exp (max (a - μ / 2) (-κ) * s) := by
  have hC0 := jlz_C_nonneg hC
  have hA0 : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hA 0 0 le_rfl le_rfl)
    simpa using h
  have hd : 0 < κ + μ - a := by linarith
  have hB0 : 0 ≤ C * A / (κ + μ - a) := div_nonneg (mul_nonneg hC0 hA0) hd.le
  have hF : ∀ t, 0 ≤ t → ‖jostFunction t V (I * κ)‖ ≤
      C * A / (κ + μ - a) * Real.exp ((a - κ - μ) * t) := by
    intro t ht
    have h := jlz_tail_bound V C μ hμ hV hC hκ ha hA ht ht
    rw [hZero, zero_sub, norm_neg] at h
    exact h.trans (le_of_eq (by ring))
  set γ := max (a - μ / 2) (-κ) + κ with hγ
  have hγ0 : 0 ≤ γ := by rw [hγ]; linarith [le_max_right (a - μ / 2) (-κ)]
  have hγa : a + κ - μ ≤ γ - μ / 2 := by rw [hγ]; linarith [le_max_left (a - μ / 2) (-κ)]
  refine ⟨C * A / (κ + μ - a) * (2 / μ), fun R s hs hsR => ?_⟩
  have hR : 0 ≤ R := hs.trans hsR
  have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
  have hφc := jlz_phi_continuous hR hVR (I * κ)
  have hφ'c := jlz_phid_continuous hR hVR (I * κ)
  let u : ℝ → ℂ := fun r => (Real.exp (κ * r) : ℂ) * regularSolution R V (I * κ) r
  let u' : ℝ → ℂ := fun r => (Real.exp (κ * r) : ℂ) *
    (regularSolutionDeriv R V (I * κ) r + κ * regularSolution R V (I * κ) r)
  have hud : ∀ r, HasDerivAt u (u' r) r := by
    intro r
    have he : HasDerivAt (fun r : ℝ => (Real.exp (κ * r) : ℂ))
        ((Real.exp (κ * r) * κ : ℝ) : ℂ) r := by
      have h := (((hasDerivAt_id' r).const_mul κ).exp).ofReal_comp
      refine h.congr_deriv ?_
      simp
    have h := he.mul (regularSolution_hasDerivAt R V hR hVR (I * κ) r).1
    refine h.congr_deriv ?_
    simp only [u']
    push_cast
    ring
  have hu'c : Continuous u' := by simp only [u']; fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun r _ => hud r) (hu'c.intervalIntegrable 0 s)
  have hu0 : u 0 = 0 := by simp [u, (regularSolution_zero R V (I * κ)).1]
  rw [hu0, sub_zero] at hFTC
  have hbound : ∀ t ∈ Ioc (0 : ℝ) s, ‖u' t‖ ≤
      C * A / (κ + μ - a) * Real.exp (γ * s) * Real.exp (-(μ / 2) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have htR : t ≤ R := ht.2.trans hsR
    obtain ⟨e1, e2⟩ := regularSolution_eq_of_le V ht0 htR hVR (I * κ) ⟨ht0, le_rfl⟩
    have hu't : u' t = -((Real.exp (κ * t) : ℂ) * ((Real.exp (κ * t) : ℂ) *
        jostFunction t V (I * κ))) := by
      simp only [u']
      rw [← e1, ← e2, jlz_edge_imag]
      ring
    rw [hu't, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hFt := hF t ht0
    have hexp : (a + κ - μ) * t ≤ γ * s + -(μ / 2) * t := by
      nlinarith [mul_le_mul_of_nonneg_right hγa ht0, mul_le_mul_of_nonneg_left ht.2 hγ0]
    calc Real.exp (κ * t) * (Real.exp (κ * t) * ‖jostFunction t V (I * κ)‖)
        ≤ Real.exp (κ * t) * (Real.exp (κ * t) *
            (C * A / (κ + μ - a) * Real.exp ((a - κ - μ) * t))) := by gcongr
      _ = C * A / (κ + μ - a) * Real.exp ((a + κ - μ) * t) := by
          rw [show (a + κ - μ) * t = κ * t + κ * t + (a - κ - μ) * t by ring, Real.exp_add,
            Real.exp_add]
          ring
      _ ≤ C * A / (κ + μ - a) * Real.exp (γ * s + -(μ / 2) * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hB0
      _ = C * A / (κ + μ - a) * Real.exp (γ * s) * Real.exp (-(μ / 2) * t) := by
          rw [Real.exp_add]; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hs
    (Eventually.of_forall fun t ht => hbound t ht)
    ((by fun_prop : Continuous fun t : ℝ =>
      C * A / (κ + μ - a) * Real.exp (γ * s) * Real.exp (-(μ / 2) * t)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,
    jlz_integral_exp (neg_ne_zero.mpr (half_pos hμ).ne')] at hint
  rw [hFTC] at hint
  have hI2 : (Real.exp (-(μ / 2) * s) - Real.exp (-(μ / 2) * 0)) / -(μ / 2) ≤ 2 / μ := by
    rw [mul_zero, Real.exp_zero, div_le_iff_of_neg (by linarith)]
    have h2 : 2 / μ * -(μ / 2) = -1 := by
      rw [mul_neg, div_mul_div_comm, mul_comm 2 μ, div_self (by positivity)]
    linarith [Real.exp_pos (-(μ / 2) * s)]
  have hus : ‖u s‖ ≤ C * A / (κ + μ - a) * Real.exp (γ * s) * (2 / μ) :=
    hint.trans (mul_le_mul_of_nonneg_left hI2 (mul_nonneg hB0 (Real.exp_pos _).le))
  have hnu : ‖u s‖ = Real.exp (κ * s) * ‖regularSolution R V (I * κ) s‖ := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hγs : Real.exp (γ * s) = Real.exp (κ * s) * Real.exp (max (a - μ / 2) (-κ) * s) := by
    rw [← Real.exp_add, hγ]; congr 1; ring
  rw [hnu, hγs] at hus
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (κ * s))
  calc Real.exp (κ * s) * ‖regularSolution R V (I * κ) s‖
      ≤ C * A / (κ + μ - a) * (Real.exp (κ * s) * Real.exp (max (a - μ / 2) (-κ) * s)) *
          (2 / μ) := hus
    _ = Real.exp (κ * s) * (C * A / (κ + μ - a) * (2 / μ) *
          Real.exp (max (a - μ / 2) (-κ) * s)) := by ring

/-- **Decay at a zero on the imaginary axis.** If `F(iκ) = 0` with `κ ≥ 0`, the regular solution
of every cut-off obeys `|φ(iκ, s)| ≤ A e^{-κ s}` on `[0, R]`, with `A` independent of `R`: the
bound state is normalisable (`κ > 0`), and the threshold solution is bounded (`κ = 0`). -/
theorem regularSolution_bound_state_decay (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hZero : jostFunctionInf V (I * κ) = 0) :
    ∃ A : ℝ, ∀ R s, 0 ≤ s → s ≤ R →
      ‖regularSolution R V (I * κ) s‖ ≤ A * Real.exp (-(κ * s)) := by
  set a₀ := κ + μ / 2 with ha₀
  have hinit : ∃ A : ℝ, ∀ R s, 0 ≤ s → s ≤ R →
      ‖regularSolution R V (I * κ) s‖ ≤
        A * Real.exp (max (a₀ - ((0 : ℕ) : ℝ) * (μ / 2)) (-κ) * s) := by
    refine ⟨Real.exp (C * (1 / μ + 1 / μ ^ 2)) * (2 / μ), fun R s hs hsR => ?_⟩
    have hR : 0 ≤ R := hs.trans hsR
    have h := regularSolution_norm_le_exp_decay V C μ hμ hV hC R hR (I * κ) s ⟨hs, hsR⟩
    have him : |(I * (κ : ℂ)).im| = κ := by simp [abs_of_nonneg hκ]
    rw [him] at h
    have hmax : max (a₀ - ((0 : ℕ) : ℝ) * (μ / 2)) (-κ) = κ + μ / 2 := by
      rw [max_eq_left] <;> push_cast <;> linarith
    rw [hmax]
    have hs2 : s ≤ 2 / μ * Real.exp (μ / 2 * s) := by
      have := Real.add_one_le_exp (μ / 2 * s)
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      nlinarith
    calc ‖regularSolution R V (I * κ) s‖
        ≤ s * Real.exp (κ * s) * Real.exp (C * (1 / μ + 1 / μ ^ 2)) := h
      _ ≤ 2 / μ * Real.exp (μ / 2 * s) * Real.exp (κ * s) *
            Real.exp (C * (1 / μ + 1 / μ ^ 2)) := by gcongr
      _ = Real.exp (C * (1 / μ + 1 / μ ^ 2)) * (2 / μ) * Real.exp ((κ + μ / 2) * s) := by
          rw [show (κ + μ / 2) * s = μ / 2 * s + κ * s by ring, Real.exp_add]; ring
  have hind : ∀ n : ℕ, ∃ A : ℝ, ∀ R s, 0 ≤ s → s ≤ R →
      ‖regularSolution R V (I * κ) s‖ ≤ A * Real.exp (max (a₀ - n * (μ / 2)) (-κ) * s) := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n ih =>
      obtain ⟨A, hA⟩ := ih
      have ha : max (a₀ - n * (μ / 2)) (-κ) < κ + μ := by
        rw [ha₀]
        refine max_lt ?_ (by linarith)
        have : (0 : ℝ) ≤ n * (μ / 2) := by positivity
        linarith
      obtain ⟨A', hA'⟩ := jlz_step V C μ hμ hV hC hκ hZero ha hA
      refine ⟨A', fun R s hs hsR => ?_⟩
      have hmax : max (max (a₀ - n * (μ / 2)) (-κ) - μ / 2) (-κ) =
          max (a₀ - ((n + 1 : ℕ) : ℝ) * (μ / 2)) (-κ) := by
        push_cast
        simp only [max_def]
        split_ifs <;> linarith
      rw [← hmax]
      exact hA' R s hs hsR
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * κ + μ / 2) / (μ / 2))
  obtain ⟨A, hA⟩ := hind n
  have hn' : 2 * κ + μ / 2 ≤ n * (μ / 2) := (div_le_iff₀ (by positivity)).mp hn
  have hmax : max (a₀ - n * (μ / 2)) (-κ) = -κ := max_eq_right (by rw [ha₀]; linarith)
  refine ⟨A, fun R s hs hsR => ?_⟩
  have h := hA R s hs hsR
  rwa [hmax, neg_mul] at h

/-! ### A derivative identity for the cut-off Jost function -/

/-- For every `k` (complex potential):
`φ(k,R) e^{-ikR} (F_R'(k) - iR F_R(k)) = e^{-ikR} F_R(k) ∂ₖφ(k,R) + i φ(k,R)² + 2k ∫₀ᴿ φ(k,r)² dr`.
At a zero of `F_R` this is the derivative formula of `JostBoundStateSimple`. -/
theorem jostFunction_deriv_identity (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    regularSolution R V k R * exp (-(I * k * R)) *
        (deriv (jostFunction R V) k - I * R * jostFunction R V k) =
      exp (-(I * k * R)) * jostFunction R V k * deriv (fun q => regularSolution R V q R) k +
        I * regularSolution R V k R ^ 2 +
          2 * k * ∫ r in (0 : ℝ)..R, regularSolution R V k r ^ 2 := by
  obtain ⟨hu, -⟩ := regularSolution_differentiable R V hR hV R
  have hu0 : HasDerivAt (fun q => regularSolution R V q R)
      (deriv (fun q => regularSolution R V q R) k) k := (hu k).hasDerivAt
  have hFd : HasDerivAt (jostFunction R V) (deriv (jostFunction R V) k) k :=
    (jostFunction_differentiable R V hR hV k).hasDerivAt
  have he : HasDerivAt (fun q : ℂ => exp (-(I * q * R)))
      (exp (-(I * k * R)) * (-(I * R))) k := by
    refine ((((hasDerivAt_id k).const_mul I).mul_const (R : ℂ)).neg).cexp.congr_deriv ?_
    simp only [id, mul_one, Pi.neg_apply]
  let J : ℂ → ℂ := fun q => ∫ r in (0 : ℝ)..R, regularSolution R V k r * regularSolution R V q r
  have hJ : Continuous J := by
    have hc := (regularSolution_continuous R V hR hV).1
    have hf : Continuous (Function.uncurry
        fun (q : ℂ) (r : ℝ) => regularSolution R V k r * regularSolution R V q r) := by
      have h2 := hc.comp (show Continuous fun p : ℂ × ℝ => ((k, p.2) : ℂ × ℝ) from
        continuous_const.prodMk continuous_snd)
      simp only [Function.comp_def] at h2
      show Continuous fun p : ℂ × ℝ => regularSolution R V k p.2 * regularSolution R V p.1 p.2
      exact h2.mul hc
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 R
  let D : ℂ → ℂ := fun q => regularSolution R V k R * exp (-(I * q * R)) * jostFunction R V q -
    exp (-(I * k * R)) * jostFunction R V k * regularSolution R V q R
  have hD1 : HasDerivAt D (regularSolution R V k R * (exp (-(I * k * R)) * (-(I * R))) *
      jostFunction R V k + regularSolution R V k R * exp (-(I * k * R)) *
        deriv (jostFunction R V) k -
      exp (-(I * k * R)) * jostFunction R V k * deriv (fun q => regularSolution R V q R) k) k :=
    ((he.const_mul _).mul hFd).sub (hu0.const_mul _)
  have hedge : ∀ q, exp (-(I * q * R)) * jostFunction R V q =
      regularSolution R V q R * (I * q) - regularSolutionDeriv R V q R := by
    intro q
    rw [jostFunction_eq_edge, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  have hDA : ∀ q, D q = (q - k) * (I * regularSolution R V k R * regularSolution R V q R +
      (k + q) * J q) := by
    intro q
    have hw := regularSolution_energy_wronskian R V hR hV k q
    have hq := hedge q
    have hk := hedge k
    simp only [D, J]
    linear_combination regularSolution R V k R * hq - regularSolution R V q R * hk - hw
  have hHc : Continuous fun q => I * regularSolution R V k R * regularSolution R V q R +
      (k + q) * J q :=
    (continuous_const.mul hu.continuous).add ((continuous_const.add continuous_id).mul hJ)
  have hD2 : HasDerivAt D (I * regularSolution R V k R * regularSolution R V k R +
      (k + k) * J k) k := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim := (hHc.tendsto k).mono_left (nhdsWithin_le_nhds (s := {k}ᶜ))
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun q hq => ?_)
    have hq' : q - k ≠ 0 := sub_ne_zero.mpr hq
    rw [slope_def_field, hDA q, hDA k, sub_self, zero_mul, sub_zero,
      mul_div_cancel_left₀ _ hq']
  have huniq := hD1.unique hD2
  have hJk : J k = ∫ r in (0 : ℝ)..R, regularSolution R V k r ^ 2 := by
    simp only [J, sq]
  linear_combination huniq + 2 * k * hJk

/-! ### Simplicity of the bound-state zeros -/

/-- **Bound states are simple zeros.** For a real potential with `|V(r)| ≤ C e^{-μ r}`, a zero of
the Jost function at `k = iκ`, `κ > 0`, is simple: `F'(iκ) ≠ 0`. -/
theorem jostFunctionInf_bound_state_simple (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (κ : ℝ) (hκ : 0 < κ)
    (hZero : jostFunctionInf V (I * κ) = 0) :
    deriv (jostFunctionInf V) (I * κ) ≠ 0 := by
  intro hD0
  have hC0 := jlz_C_nonneg hC
  obtain ⟨A, hA⟩ := regularSolution_bound_state_decay V C μ hμ hV hC hκ.le hZero
  have hA0 : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hA 0 0 le_rfl le_rfl)
    simpa using h
  set K := Real.exp (C * (1 / μ + 1 / μ ^ 2)) with hK
  set c₁ := C * A / (2 * κ + μ) with hc₁
  have hc₁0 : 0 ≤ c₁ := div_nonneg (mul_nonneg hC0 hA0) (by positivity)
  have hFt : ∀ t, 0 ≤ t → ‖jostFunction t V (I * κ)‖ ≤ c₁ * Real.exp (-((2 * κ + μ) * t)) := by
    intro t ht
    have h := jlz_tail_bound V C μ hμ hV hC hκ.le (a := -κ) (A := A) (r₁ := 0) (by linarith)
      (fun R s hs hsR => by rw [neg_mul]; exact hA R s hs hsR) ht ht
    rw [hZero, zero_sub, norm_neg,
      show (-κ - κ - μ) * t = -((2 * κ + μ) * t) by ring, show κ + μ - -κ = 2 * κ + μ by ring]
      at h
    exact h.trans (le_of_eq (by rw [hc₁]; ring))
  have hU : IsOpen {k : ℂ | -(μ / 2) < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : I * (κ : ℂ) ∈ {k : ℂ | -(μ / 2) < k.im} := by
    show -(μ / 2) < (I * (κ : ℂ)).im
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hderiv : Tendsto (fun R : ℝ => deriv (jostFunction R V) (I * κ)) atTop (𝓝 0) := by
    have h := ((jostFunctionInf_tendstoLocallyUniformlyOn V C μ hμ hV hC).deriv
      (eventually_atTop.mpr ⟨0, fun R hR =>
        (jostFunction_differentiable R V hR (hV.mono Icc_subset_Ici_self)).differentiableOn⟩)
      hU).tendsto_at hmem
    rw [← hD0]
    exact h
  -- `∫₀ᴿ φ²` is real and controlled by quantities tending to zero.
  have hkey : ∀ R, 0 ≤ R → 2 * κ * ∫ r in (0 : ℝ)..R, (regularSolution R V (I * κ) r).re ^ 2 ≤
      A * (‖deriv (jostFunction R V) (I * κ)‖ + R * (c₁ * Real.exp (-((2 * κ + μ) * R)))) +
        c₁ * K / (μ / 2) * (R * Real.exp (-(μ / 2 * R))) +
          A ^ 2 * Real.exp (-(2 * κ * R)) := by
    intro R hR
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
      rw [jlz_phi_real hR hVR hRealR κ r]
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
    have hFb := hFt R hR
    have hdb := jlz_dphi_bound V C μ hμ hV hC hR (I * κ)
    have him : |(I * (κ : ℂ)).im| = κ := by simp [abs_of_pos hκ]
    rw [him] at hdb
    have hen : ‖(Real.exp (κ * R) : ℂ)‖ = Real.exp (κ * R) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : ‖p * (Real.exp (κ * R) : ℂ) * (F' - I * R * F)‖ ≤
        A * (‖F'‖ + R * (c₁ * Real.exp (-((2 * κ + μ) * R)))) := by
      rw [norm_mul, norm_mul, hen]
      have hIRF : ‖F' - I * R * F‖ ≤ ‖F'‖ + R * (c₁ * Real.exp (-((2 * κ + μ) * R))) := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hR, one_mul]
        exact mul_le_mul_of_nonneg_left hFb hR
      exact mul_le_mul hpe hIRF (norm_nonneg _) hA0
    have h2 : ‖(Real.exp (κ * R) : ℂ) * F * d‖ ≤ c₁ * K / (μ / 2) * (R * Real.exp (-(μ / 2 * R))) := by
      rw [norm_mul, norm_mul, hen]
      calc Real.exp (κ * R) * ‖F‖ * ‖d‖
          ≤ Real.exp (κ * R) * (c₁ * Real.exp (-((2 * κ + μ) * R))) *
              (R * Real.exp ((κ + μ / 2) * R) * K / (μ / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hFb (Real.exp_pos _).le) hdb (norm_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (mul_nonneg hc₁0 (Real.exp_pos _).le))
        _ = c₁ * K / (μ / 2) * (R * Real.exp (-(μ / 2 * R))) := by
            rw [show -(μ / 2 * R) = κ * R + -((2 * κ + μ) * R) + (κ + μ / 2) * R by ring,
              Real.exp_add, Real.exp_add]
            ring
    have h3 : ‖I * p ^ 2‖ ≤ A ^ 2 * Real.exp (-(2 * κ * R)) := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_pow]
      calc ‖p‖ ^ 2 ≤ (A * Real.exp (-(κ * R))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpA 2
        _ = A ^ 2 * Real.exp (-(2 * κ * R)) := by
            rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    rw [← hnX, hXeq]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
  -- The right-hand side tends to zero.
  have hG : Tendsto (fun R : ℝ =>
      A * (‖deriv (jostFunction R V) (I * κ)‖ + R * (c₁ * Real.exp (-((2 * κ + μ) * R)))) +
        c₁ * K / (μ / 2) * (R * Real.exp (-(μ / 2 * R))) +
          A ^ 2 * Real.exp (-(2 * κ * R))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun R : ℝ => R * (c₁ * Real.exp (-((2 * κ + μ) * R)))) atTop (𝓝 0) := by
      have := (jlz_tendsto_mul_exp (by positivity : (0 : ℝ) < 2 * κ + μ)).const_mul c₁
      rw [mul_zero] at this
      exact this.congr fun R => by ring
    have t2 := (jlz_tendsto_mul_exp (half_pos hμ)).const_mul (c₁ * K / (μ / 2))
    have t3 := (jlz_tendsto_exp (by positivity : (0 : ℝ) < 2 * κ)).const_mul (A ^ 2)
    have t0 := ((hderiv.norm.add t1).const_mul A)
    have := (t0.add t2).add t3
    have h0 : A * (‖(0 : ℂ)‖ + 0) + c₁ * K / (μ / 2) * 0 + A ^ 2 * 0 = 0 := by simp
    rw [h0] at this
    exact this
  -- But `∫₀¹ φ² > 0`.
  have hV1 : ContinuousOn V (Icc 0 1) := hV.mono Icc_subset_Ici_self
  set f : ℝ → ℝ := fun r => (regularSolution 1 V (I * κ) r).re with hf
  have hfc : Continuous f := Complex.continuous_re.comp (jlz_phi_continuous zero_le_one hV1 _)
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
      rw [jlz_phi_real zero_le_one hV1 (fun r hr => hReal r hr.1) κ x]
      simp only [hf] at hfx
      rw [hfx, Complex.ofReal_zero]
    have hev : regularSolution 1 V (I * κ) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with x hx
      exact hzero x (Ioo_subset_Icc_self hx)
    have hd0 : regularSolutionDeriv 1 V (I * κ) (1 / 2) = 0 :=
      (regularSolution_hasDerivAt 1 V zero_le_one hV1 (I * κ) (1 / 2)).1.unique
        ((hasDerivAt_const (1 / 2 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev)
    exact jlz_pair_ne_zero zero_le_one hV1 (I * κ) (1 / 2)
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
      (Complex.continuous_re.comp (jlz_phi_continuous hR hVR _)).pow 2
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact intervalIntegral.integral_mono_interval le_rfl zero_le_one hR1
      (MeasureTheory.ae_of_all _ fun x => sq_nonneg _) (hcR.intervalIntegrable 0 R)
  have hle : 2 * κ * ∫ r in (0 : ℝ)..1, f r ^ 2 ≤ 0 :=
    ge_of_tendsto hG (eventually_atTop.mpr ⟨1, fun R hR =>
      (hmono R hR).trans (hkey R (zero_le_one.trans hR))⟩)
  have : 0 < 2 * κ * ∫ r in (0 : ℝ)..1, f r ^ 2 := mul_pos (by positivity) hpos
  linarith

/-! ### The threshold zero is simple -/

/-- At `k = 0` the cut-off Jost function is `F_t(0) = -φ'(0, t)`. -/
private lemma jlz_edge_zero (V : ℝ → ℂ) (t : ℝ) :
    jostFunction t V 0 = -regularSolutionDeriv t V 0 t := by
  simp [jostFunction]

/-- **Threshold.** For a (possibly complex) potential with `|V(r)| ≤ C e^{-μ r}`, a zero of the
Jost function at `k = 0` is simple: `F'(0) ≠ 0`. -/
theorem jostFunctionInf_threshold_simple (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hZero : jostFunctionInf V 0 = 0) :
    deriv (jostFunctionInf V) 0 ≠ 0 := by
  intro hD0
  have hC0 := jlz_C_nonneg hC
  have hI0 : I * ((0 : ℝ) : ℂ) = 0 := by simp
  have hZ' : jostFunctionInf V (I * ((0 : ℝ) : ℂ)) = 0 := by rw [hI0]; exact hZero
  obtain ⟨A, hA⟩ := regularSolution_bound_state_decay V C μ hμ hV hC le_rfl hZ'
  have hA' : ∀ R s, 0 ≤ s → s ≤ R → ‖regularSolution R V 0 s‖ ≤ A := by
    intro R s hs hsR
    have h := hA R s hs hsR
    rwa [hI0, zero_mul, neg_zero, Real.exp_zero, mul_one] at h
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA' 0 0 le_rfl le_rfl)
  set K := Real.exp (C * (1 / μ + 1 / μ ^ 2)) with hK
  -- Tail bound at `k = 0` from a bound on `[r₁, ∞)`.
  have htail : ∀ B r₁ : ℝ, (∀ R s, r₁ ≤ s → s ≤ R → ‖regularSolution R V 0 s‖ ≤ B) →
      ∀ t, 0 ≤ t → r₁ ≤ t → ‖jostFunction t V 0‖ ≤ C * B * Real.exp (-(μ * t)) / μ := by
    intro B r₁ hB t ht0 ht
    have h := jlz_tail_bound V C μ hμ hV hC (κ := 0) le_rfl (a := 0) (A := B) (r₁ := r₁)
      (by linarith)
      (fun R s hs hsR => by rw [hI0, zero_mul, Real.exp_zero, mul_one]; exact hB R s hs hsR)
      ht0 ht
    rw [hI0, hZero, zero_sub, norm_neg,
      show (0 - (0 : ℝ) - μ) * t = -(μ * t) by ring, show (0 : ℝ) + μ - 0 = μ by ring] at h
    exact h
  have hU : IsOpen {k : ℂ | -(μ / 2) < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : (0 : ℂ) ∈ {k : ℂ | -(μ / 2) < k.im} := by
    show -(μ / 2) < (0 : ℂ).im
    simp only [Complex.zero_im]
    linarith
  have hderiv : Tendsto (fun R : ℝ => deriv (jostFunction R V) 0) atTop (𝓝 0) := by
    have h := ((jostFunctionInf_tendstoLocallyUniformlyOn V C μ hμ hV hC).deriv
      (eventually_atTop.mpr ⟨0, fun R hR =>
        (jostFunction_differentiable R V hR (hV.mono Icc_subset_Ici_self)).differentiableOn⟩)
      hU).tendsto_at hmem
    rw [hD0] at h
    exact h
  -- Step 1: `φ(0, R) → 0`.
  have hsq : ∀ R, 0 ≤ R → ‖regularSolution R V 0 R‖ ^ 2 ≤
      A * (‖deriv (jostFunction R V) 0‖ + R * (C * A / μ * Real.exp (-(μ * R)))) +
        C * A / μ * K / (μ / 2) * (R * Real.exp (-(μ / 2 * R))) := by
    intro R hR
    have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
    have hid := jostFunction_deriv_identity R V hR hVR 0
    simp only [mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, one_mul, add_zero]
      at hid
    set p := regularSolution R V 0 R with hp
    set F := jostFunction R V 0 with hF
    set F' := deriv (jostFunction R V) 0 with hF'
    set d := deriv (fun q => regularSolution R V q R) 0 with hd
    have hFb : ‖F‖ ≤ C * A / μ * Real.exp (-(μ * R)) := by
      have := htail A 0 hA' R hR hR
      exact this.trans (le_of_eq (by ring))
    have hdb := jlz_dphi_bound V C μ hμ hV hC hR 0
    simp only [Complex.zero_im, abs_zero, zero_add] at hdb
    have hpA : ‖p‖ ≤ A := hA' R R hR le_rfl
    have hpeq : I * p ^ 2 = p * (F' - I * R * F) - F * d := by linear_combination -hid
    have hnp : ‖p‖ ^ 2 = ‖I * p ^ 2‖ := by rw [norm_mul, Complex.norm_I, one_mul, norm_pow]
    rw [hnp, hpeq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      have hIRF : ‖F' - I * R * F‖ ≤ ‖F'‖ + R * (C * A / μ * Real.exp (-(μ * R))) := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hR, one_mul]
        exact mul_le_mul_of_nonneg_left hFb hR
      exact mul_le_mul hpA hIRF (norm_nonneg _) hA0
    · rw [norm_mul]
      calc ‖F‖ * ‖d‖ ≤ C * A / μ * Real.exp (-(μ * R)) *
            (R * Real.exp (μ / 2 * R) * K / (μ / 2)) :=
          mul_le_mul hFb hdb (norm_nonneg _)
            (mul_nonneg (div_nonneg (mul_nonneg hC0 hA0) hμ.le) (Real.exp_pos _).le)
        _ = C * A / μ * K / (μ / 2) * (R * Real.exp (-(μ / 2 * R))) := by
          rw [show -(μ / 2 * R) = -(μ * R) + μ / 2 * R by ring, Real.exp_add]
          ring
  have hφlim : Tendsto (fun R : ℝ => ‖regularSolution R V 0 R‖) atTop (𝓝 0) := by
    have hG : Tendsto (fun R : ℝ =>
        A * (‖deriv (jostFunction R V) 0‖ + R * (C * A / μ * Real.exp (-(μ * R)))) +
          C * A / μ * K / (μ / 2) * (R * Real.exp (-(μ / 2 * R)))) atTop (𝓝 0) := by
      have t1 : Tendsto (fun R : ℝ => R * (C * A / μ * Real.exp (-(μ * R)))) atTop (𝓝 0) := by
        have := (jlz_tendsto_mul_exp hμ).const_mul (C * A / μ)
        rw [mul_zero] at this
        exact this.congr fun R => by ring
      have t2 := (jlz_tendsto_mul_exp (half_pos hμ)).const_mul (C * A / μ * K / (μ / 2))
      have := ((hderiv.norm.add t1).const_mul A).add t2
      have h0 : A * (‖(0 : ℂ)‖ + 0) + C * A / μ * K / (μ / 2) * 0 = 0 := by simp
      rw [h0] at this
      exact this
    have hsq0 : Tendsto (fun R : ℝ => ‖regularSolution R V 0 R‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
        (Eventually.of_forall fun R => sq_nonneg _)
        (eventually_atTop.mpr ⟨0, fun R hR => hsq R hR⟩)
    have h := hsq0.sqrt
    rw [Real.sqrt_zero] at h
    exact h.congr fun R => Real.sqrt_sq (norm_nonneg _)
  -- Step 2: choose `r₁` with `C e^{-μ r₁}/μ² ≤ 1/2`.
  have hsmall : Tendsto (fun R : ℝ => C / μ ^ 2 * Real.exp (-(μ * R))) atTop (𝓝 0) := by
    have := (jlz_tendsto_exp hμ).const_mul (C / μ ^ 2)
    rwa [mul_zero] at this
  obtain ⟨r₁, hr₁, hr₁0⟩ := ((hsmall.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop 0)).exists
  -- Step 3: `φ(0, ·) = 0` on `[r₁, ∞)`, by halving the bound repeatedly.
  have hhalf : ∀ B : ℝ, 0 ≤ B → (∀ R s, r₁ ≤ s → s ≤ R → ‖regularSolution R V 0 s‖ ≤ B) →
      ∀ R s, r₁ ≤ s → s ≤ R → ‖regularSolution R V 0 s‖ ≤ B / 2 := by
    intro B hB0 hB R s hs hsR
    have hs0 : 0 ≤ s := hr₁0.trans hs
    have hR : 0 ≤ R := hs0.trans hsR
    have hFt := htail B r₁ hB
    have hlim := hφlim.add_const (C * B / μ * (Real.exp (-μ * s) / μ))
    rw [zero_add] at hlim
    have hbd : ‖regularSolution R V 0 s‖ ≤ C * B / μ * (Real.exp (-μ * s) / μ) := by
      refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨R, fun R' hR' => ?_⟩)
      have hR'0 : 0 ≤ R' := hR.trans hR'
      have hVR' : ContinuousOn V (Icc 0 R') := hV.mono Icc_subset_Ici_self
      have heq := (regularSolution_eq_of_le V hR hR' hVR' 0 ⟨hs0, hsR⟩).1
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := R')
        (fun t _ => (regularSolution_hasDerivAt R' V hR'0 hVR' 0 t).1)
        ((jlz_phid_continuous hR'0 hVR' 0).intervalIntegrable s R')
      have hint : ‖∫ t in s..R', regularSolutionDeriv R' V 0 t‖ ≤
          C * B / μ * (Real.exp (-μ * s) / μ) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le (hsR.trans hR')
          (Eventually.of_forall fun t ht => ?_)
          ((by fun_prop : Continuous fun t : ℝ => C * B / μ * Real.exp (-μ * t)).intervalIntegrable
            _ _)).trans ?_
        · have ht0 : 0 ≤ t := hs0.trans ht.1.le
          have e2 := (regularSolution_eq_of_le V ht0 ht.2 hVR' 0 ⟨ht0, le_rfl⟩).2
          rw [← e2, ← neg_neg (regularSolutionDeriv t V 0 t), ← jlz_edge_zero, norm_neg]
          refine (hFt t ht0 (hs.trans ht.1.le)).trans (le_of_eq ?_)
          rw [neg_mul]; ring
        · rw [intervalIntegral.integral_const_mul, jlz_integral_exp (neg_ne_zero.mpr hμ.ne')]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hC0 hB0) hμ.le)
          rw [div_neg, ← neg_div, neg_sub]
          exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-μ * R')]) hμ.le
      calc ‖regularSolution R V 0 s‖ = ‖regularSolution R' V 0 R' -
            ∫ t in s..R', regularSolutionDeriv R' V 0 t‖ := by rw [hFTC, heq, sub_sub_cancel]
        _ ≤ ‖regularSolution R' V 0 R'‖ + ‖∫ t in s..R', regularSolutionDeriv R' V 0 t‖ :=
          norm_sub_le _ _
        _ ≤ ‖regularSolution R' V 0 R'‖ + C * B / μ * (Real.exp (-μ * s) / μ) :=
          add_le_add le_rfl hint
    refine hbd.trans ?_
    have he : Real.exp (-μ * s) ≤ Real.exp (-(μ * r₁)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : C / μ ^ 2 * Real.exp (-(μ * r₁)) ≤ 1 / 2 := hr₁
    calc C * B / μ * (Real.exp (-μ * s) / μ) = B * (C / μ ^ 2 * Real.exp (-μ * s)) := by
          ring
      _ ≤ B * (C / μ ^ 2 * Real.exp (-(μ * r₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) hB0
      _ ≤ B * (1 / 2) := mul_le_mul_of_nonneg_left h1 hB0
      _ = B / 2 := by ring
  have hpow : ∀ n : ℕ, ∀ R s, r₁ ≤ s → s ≤ R → ‖regularSolution R V 0 s‖ ≤ A * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => intro R s hs hsR; simpa using hA' R s (hr₁0.trans hs) hsR
    | succ n ih =>
      intro R s hs hsR
      have h := hhalf _ (by positivity) ih R s hs hsR
      rw [pow_succ]
      linarith
  have hvanish : ∀ R s, r₁ ≤ s → s ≤ R → regularSolution R V 0 s = 0 := by
    intro R s hs hsR
    have hT : Tendsto (fun n : ℕ => A * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul A
      rwa [mul_zero] at this
    exact norm_le_zero_iff.mp (ge_of_tendsto' hT fun n => hpow n R s hs hsR)
  -- Step 4: contradiction with uniqueness at `r₁`.
  have hVr : ContinuousOn V (Icc 0 r₁) := hV.mono Icc_subset_Ici_self
  have hF0 : ‖jostFunction r₁ V 0‖ ≤ 0 := by
    have := htail 0 r₁ (fun R s hs hsR => by rw [hvanish R s hs hsR, norm_zero]) r₁ hr₁0 le_rfl
    simpa using this
  have hd0 : regularSolutionDeriv r₁ V 0 r₁ = 0 := by
    have h := norm_le_zero_iff.mp hF0
    rw [jlz_edge_zero, neg_eq_zero] at h
    exact h
  exact jlz_pair_ne_zero hr₁0 hVr 0 r₁ (hvanish r₁ r₁ le_rfl le_rfl) hd0

/-! ### Finitely many zeros in the closed upper half-plane -/

/-- **Finiteness.** For a (possibly complex) potential with `|V(r)| ≤ C e^{-μ r}`, the Jost
function has finitely many zeros in the closed upper half-plane. -/
theorem jostFunctionInf_zeros_finite (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    Set.Finite {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} := by
  obtain ⟨ρ, -, hρ⟩ := jlz_far (jostFunctionInf_tendsto_neg_one V C μ hμ hV hC)
  have hK : IsCompact ({k : ℂ | 0 ≤ k.im} ∩ closedBall 0 ρ) :=
    (isCompact_closedBall 0 ρ).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hsub : {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} ⊆
      {k : ℂ | 0 ≤ k.im} ∩ closedBall 0 ρ := by
    rintro k ⟨hk, hF⟩
    refine ⟨hk, mem_closedBall_zero_iff.mpr ?_⟩
    by_contra hlt
    exact hρ k hk (not_le.mp hlt).le hF
  by_contra hinf
  obtain ⟨z, hzK, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ w in 𝓝[≠] z, jostFunctionInf V w = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun w hw => hw.2
  have hz0 : 0 ≤ z.im := hzK.1
  exact jlz_not_frequently_zero V C μ hμ hV hC (by linarith) hfr


/-! ### A continuous logarithm on a convex set -/

/-- A continuous nonvanishing function on a nonempty convex set has a continuous logarithm. -/
private lemma jlv_exists_continuous_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma exists_continuous_log_uhp (H : ℂ → ℂ) (hH : ContinuousOn H {k : ℂ | 0 ≤ k.im})
    (hne : ∀ k ∈ {k : ℂ | 0 ≤ k.im}, H k ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L {k : ℂ | 0 ≤ k.im} ∧
      ∀ k ∈ {k : ℂ | 0 ≤ k.im}, exp (L k) = H k :=
  jlv_exists_continuous_log (convex_halfSpace_im_ge 0) (x₀ := 0) (by simp) H hH hne

/-! ### Generic lemmas -/

/-- A continuous function with values in `2πℤ` on a preconnected set is constant. -/
private lemma two_pi_valued_const {α : Type*} [TopologicalSpace α] {S : Set α}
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
private lemma exp_eq_one_const {S : Set ℂ} (hS : IsPreconnected S) {g : ℂ → ℂ}
    (hg : ContinuousOn g S) (h1 : ∀ z ∈ S, exp (g z) = 1) {x y : ℂ} (hx : x ∈ S)
    (hy : y ∈ S) : g x = g y := by
  have hre : ∀ z ∈ S, (g z).re = 0 ∧ ∃ n : ℤ, (g z).im = 2 * π * n := by
    intro z hz
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp (h1 z hz)
    rw [hn]
    exact ⟨by simp, n, by simp; ring⟩
  have him := two_pi_valued_const hS (Complex.continuous_im.comp_continuousOn hg)
    (fun z hz => (hre z hz).2) hx hy
  exact Complex.ext ((hre x hx).1.trans (hre y hy).1.symm) him

/-- The part of the closed upper half-plane outside a disc is preconnected. -/
private lemma far_uhp_preconnected (ρ : ℝ) (hρ : 0 ≤ ρ) :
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

private lemma arg_exp_angle (z : ℂ) : (arg (exp z) : Real.Angle) = z.im := by
  rw [arg_exp, toIocMod, Real.Angle.coe_sub, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi,
    smul_zero, sub_zero]

private lemma arg_prod_angle {ι : Type*} (t : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ t, f i ≠ 0) :
    (arg (∏ i ∈ t, f i) : Real.Angle) = ∑ i ∈ t, (arg (f i) : Real.Angle) := by
  classical
  revert hf
  refine Finset.induction_on t (fun _ => by simp) ?_
  intro a t ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    arg_mul_coe_angle (hf a (by simp))
      (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (by simp [hi])),
    ih fun i hi => hf i (by simp [hi])]

private lemma angle_coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : Real.Angle) = ∑ i ∈ t, (f i : Real.Angle) := by
  classical
  refine Finset.induction_on t (by simp) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Real.Angle.coe_add, ih]

/-! ### Limits of arguments along the real axis -/

private lemma tendsto_arg_add_nhds (c : ℂ) (hc : c ∈ slitPlane) :
    Tendsto (fun k : ℝ => arg ((k : ℂ) + c)) (𝓝 0) (𝓝 (arg c)) := by
  have h : Tendsto (fun k : ℝ => (k : ℂ) + c) (𝓝 0) (𝓝 c) := by
    simpa using Continuous.tendsto (f := fun k : ℝ => (k : ℂ) + c) (by fun_prop) 0
  exact (continuousAt_arg hc).tendsto.comp h

private lemma tendsto_arg_neg_add_nhds (c : ℂ) (hc : c ∈ slitPlane) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) (𝓝 0) (𝓝 (arg c)) := by
  have h : Tendsto (fun k : ℝ => -(k : ℂ) + c) (𝓝 0) (𝓝 c) := by
    simpa using Continuous.tendsto (f := fun k : ℝ => -(k : ℂ) + c) (by fun_prop) 0
  exact (continuousAt_arg hc).tendsto.comp h

private lemma tendsto_ofReal_inv_atTop :
    Tendsto (fun k : ℝ => ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℝ => ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rwa [ofReal_zero] at h

private lemma tendsto_arg_add_atTop (c : ℂ) :
    Tendsto (fun k : ℝ => arg ((k : ℂ) + c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℝ => 1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (tendsto_ofReal_inv_atTop.const_mul c).const_add 1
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

private lemma tendsto_arg_neg_add_atTop_of_im_pos (c : ℂ) (hc : 0 < c.im) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) atTop (𝓝 π) := by
  have h1 : Tendsto (fun k : ℝ => -1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop
      (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_ofReal_inv_atTop.const_mul c).const_add (-1), ?_⟩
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

private lemma tendsto_arg_neg_add_atTop_of_im_neg (c : ℂ) (hc : c.im < 0) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) atTop (𝓝 (-π)) := by
  have h1 : Tendsto (fun k : ℝ => -1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop
      (𝓝[{z : ℂ | z.im < 0}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_ofReal_inv_atTop.const_mul c).const_add (-1), ?_⟩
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
private lemma arg_pair_limits (w : ℂ) (hw : w = 0 ∨ 0 < w.im) :
    ∃ A B C : ℝ,
      Tendsto (fun k : ℝ => arg ((k : ℂ) + I) - arg ((k : ℂ) - w)) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun k : ℝ => arg (-(k : ℂ) + I) - arg (-(k : ℂ) - w)) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun k : ℝ => arg ((k : ℂ) + I) - arg ((k : ℂ) - w)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℝ => arg (-(k : ℂ) + I) - arg (-(k : ℂ) - w)) atTop (𝓝 C) ∧
      A + C - B = if w = 0 then π else 2 * π := by
  have hIs : I ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hI0 := (tendsto_arg_add_nhds I hIs).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hI0' := (tendsto_arg_neg_add_nhds I hIs).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hIinf := tendsto_arg_add_atTop I
  have hIinf' := tendsto_arg_neg_add_atTop_of_im_pos I (by simp)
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
        simpa using tendsto_arg_add_atTop 0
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
        ((tendsto_arg_add_nhds (-w) hws).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    · rw [← arg_I]
      simpa [sub_eq_add_neg] using hI0'.sub
        ((tendsto_arg_neg_add_nhds (-w) hws).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    · simpa [sub_eq_add_neg] using hIinf.sub (tendsto_arg_add_atTop (-w))
    · simpa [sub_eq_add_neg] using hIinf'.sub
        (tendsto_arg_neg_add_atTop_of_im_neg (-w) (by simp [hw]))

/-- **Winding count** (copied from `JostLevinson`, where it is private, with differentiability
required only on the closed upper half-plane). An `F` complex-differentiable at every point of the
closed upper half-plane, with the reflection symmetry `F(-k) = conj F(k)` on the real
axis, the limit `-1` at infinity in the closed upper half-plane, finitely many zeros there, all
simple, and no zero on the positive real axis: any continuous argument `θ` of `F` on `(0, ∞)` has
limits at `0+` and at `∞`, and `θ(∞) - θ(0+) = π (N + ε/2)`, where `N` counts the zeros in the
open upper half-plane and `ε = 1` when `F(0) = 0`. -/
private lemma winding_count (F : ℂ → ℂ) (hF : ∀ k : ℂ, 0 ≤ k.im → DifferentiableAt ℂ F k)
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
  have hHcont : ∀ k, 0 ≤ k.im → ContinuousAt H k := by
    intro k hk0
    by_cases hk : k ∈ s
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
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
      have hd := hasDerivAt_iff_tendsto_slope.mp (hF k hk0).hasDerivAt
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
      exact ContinuousAt.congr
        (((hF k hk0).continuousAt.neg.mul hPc.continuousAt).div hQc.continuousAt (hQne k hk)) hEq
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
  obtain ⟨L, hLc, hLexp⟩ := exists_continuous_log_uhp H
    (fun k hk => (hHcont k hk).continuousWithinAt) hHne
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
      (hHcont k hk.1).continuousWithinAt
  have hg1 : ∀ k ∈ D, exp (g k) = 1 := fun k hk => by
    simp only [g]
    rw [exp_sub, hLexp k hk.1, exp_log (hHne k hk.1), div_self (hHne k hk.1)]
  have hρD : ((ρ : ℝ) : ℂ) ∈ D :=
    ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]⟩
  have hgconst : ∀ k ∈ D, g k = g ρ := fun k hk =>
    exp_eq_one_const (far_uhp_preconnected ρ (by linarith)) hgc hg1 hk hρD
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
      rw [← hLexp x (by simp), arg_exp_angle]
    rw [h1, hHform x hxs, arg_mul_coe_angle (neg_ne_zero.mpr hFx) hprod_ne,
      arg_neg_coe_angle hFx,
      arg_prod_angle _ _ fun w hw => div_ne_zero hxI (hxw w hw), Real.Angle.coe_add,
      Real.Angle.coe_add, angle_coe_sum]
    rw [Finset.sum_congr rfl fun w hw => arg_div_coe_angle hxI (hxw w hw)]
    simp only [Real.Angle.coe_sub]
    abel
  -- The argument of `F` in terms of `θ` on both half-axes.
  have hargpos : ∀ k : ℝ, 0 < k → (arg (F k) : Real.Angle) = θ k := by
    intro k hk
    have hn : 0 < ‖F k‖ := norm_pos_iff.mpr (hreal k hk)
    rw [hθ k hk, arg_ofReal_mul hn, arg_exp_angle]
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
    refine two_pi_valued_const (S := Ioi 0) isPreconnected_Ioi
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
    refine two_pi_valued_const (S := Ioi 0) (u := fun k => Λ (-k) - (π - θ k + En k))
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
  choose! A B C hA hB hC hD hsum using fun w (hw : w ∈ s) => arg_pair_limits w (hdich w hw)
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

/-! ### Levinson's theorem -/

private lemma jlz_zero_cases (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℂ) (hk : 0 ≤ k.im)
    (hF : jostFunctionInf V k = 0) : k = 0 ∨ 0 < k.im := by
  rcases hk.lt_or_eq with h | h
  · exact Or.inr h
  · left
    have hk' : k = (k.re : ℂ) := Complex.ext (by simp) (by simp [← h])
    by_contra hne
    have hre : k.re ≠ 0 := fun h0 => hne (by rw [hk', h0]; simp)
    rw [hk'] at hF
    exact (jostFunctionInf_ne_zero_of_real V C μ hμ hV hC hReal k.re hre).2 hF

/-- A continuous argument of the Jost function on `(0, ∞)` exists (real potential with
`|V(r)| ≤ C e^{-μ r}`). -/
theorem jostFunctionInf_continuous_arg_exists (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
      ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I) := by
  have hc : ContinuousOn (fun k : ℝ => jostFunctionInf V k) (Ioi 0) :=
    (jostFunctionInf_continuousOn V C μ hμ hV hC).comp continuous_ofReal.continuousOn
      (fun k _ => by show (0 : ℝ) ≤ ((k : ℂ)).im; simp)
  obtain ⟨L, hLc, hL⟩ := jlv_exists_continuous_log (convex_Ioi (0 : ℝ)) (x₀ := 1)
    (mem_Ioi.mpr one_pos) _ hc
    fun k hk => (jostFunctionInf_ne_zero_of_real V C μ hμ hV hC hReal k (ne_of_gt hk)).2
  refine ⟨fun k => (L k).im, Complex.continuous_im.comp_continuousOn hLc, fun k hk => ?_⟩
  rw [← hL k hk, Complex.norm_exp, ofReal_exp, ← exp_add, re_add_im]

/-- **Levinson's theorem** for a real potential continuous on `[0, ∞)` with
`|V(r)| ≤ C e^{-μ r}`, `μ > 0` (s-wave). For any continuous argument `θ` of the Jost function on
`(0, ∞)`, `θ` has limits at `0+` and `+∞` and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`, with `N` the
number of zeros of `F` in the open upper half-plane (bound states). -/
theorem jostFunctionInf_levinson (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf V k = 0} : ℝ) +
        (if jostFunctionInf V 0 = 0 then 1 / 2 else 0)) := by
  have hC0 := jlz_C_nonneg hC
  have hD := (jostFunctionInf_analyticOnNhd V C μ hμ hV hC).1
  have hU : IsOpen {k : ℂ | -(μ / 2) < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hM : ∀ r, 0 ≤ r → -(V r).re ≤ C := by
    intro r hr
    have h1 := Complex.abs_re_le_norm (V r)
    have h2 := hC r hr
    have h3 : Real.exp (-(μ * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [neg_abs_le (V r).re, mul_le_mul_of_nonneg_left h3 hC0]
  refine winding_count (jostFunctionInf V)
    (fun k hk => hD.differentiableAt (hU.mem_nhds (show -(μ / 2) < k.im by linarith)))
    (fun k => by
      have h := jostFunctionInf_conj V C μ hμ hV hC hReal (k : ℂ)
        (by simp only [Complex.ofReal_im]; linarith)
      simpa [Complex.conj_ofReal] using h)
    (jostFunctionInf_tendsto_neg_one V C μ hμ hV hC)
    (jostFunctionInf_zeros_finite V C μ hμ hV hC) ?_
    (fun k hk => (jostFunctionInf_ne_zero_of_real V C μ hμ hV hC hReal k hk.ne').2) θ hθc hθ
  intro k hk hF
  rcases jlz_zero_cases V C μ hμ hV hC hReal k hk hF with rfl | h
  · exact jostFunctionInf_threshold_simple V C μ hμ hV hC hF
  · obtain ⟨hre, -⟩ := jostFunctionInf_upper_zero_eq V C μ hμ hV hC hReal C hM k h hF
    have hk' : k = I * (k.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
    rw [hk'] at hF ⊢
    exact jostFunctionInf_bound_state_simple V C μ hμ hV hC hReal k.im h hF

end Coelestis.AdvancedQuantum
