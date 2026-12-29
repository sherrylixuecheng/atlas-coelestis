import Coelestis.AdvancedQuantum.JostShortRangeLevinson

/-!
# QA-07 · Levinson's theorem for short-range s-wave potentials: the exceptional case

**Theory.** For the s-wave radial equation `-φ'' + V φ = k² φ` on `[0, ∞)` with a real potential,
continuous on `[0, ∞)`, with `∫₀^∞ r |V(r)| dr < ∞` and `∫₀^∞ r² |V(r)| dr < ∞`, let
`F = jostFunctionInf V` (normalised so that the free Jost function is `-1`). Then:
* (complex `V` allowed) `(F(k) - F(0))/k → -i ∫₀^∞ s V(s) φ(0, s) ds` as `k → 0` within the
  closed upper half-plane, where `φ(0, ·)` is the zero-energy regular solution;
* if `F(0) = 0` (zero-energy resonance, half-bound state), that moment is nonzero, so
  `F(k) ~ c k` with `c ≠ 0`;
* the zeros of `F` in the closed upper half-plane are finite (exceptional case included);
* **Levinson's theorem**: for any continuous argument `θ` of `F` on `(0, ∞)`, `θ` has limits at
  `0+` and `+∞` and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`; in the exceptional case
  `θ(∞) - θ(0+) = π (N + 1/2)`. With the phase shift `δ = -θ` this is
  `δ(0) - δ(∞) = π (N + 1/2)`, matching Aktosun–Weder, arXiv:1206.2986, Theorem 9.3,
  eq. (9.16) `δ_S(0+) = π(𝒩 + μ/2)` with `δ_S(+∞) = 0` and, in the scalar case, `μ = 1` in the
  exceptional case (read in the ar5iv HTML version on 2026-12-28).

**Setting and assumptions** (explicit hypotheses): `V : ℝ → ℂ` continuous on `[0, ∞)`,
`IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)`, and the **extra second-moment hypothesis**
`IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0)`; `Im V = 0` for finiteness and the count.
s-wave only. The source (Aktosun–Weder, Corollary 6.2, `det J(k) = c₁ k^μ [1 + o(1)]` under
`∫ (1 + x)|V| < ∞`) needs only the first moment; the second moment is added here because it
makes `k ↦ e^{iks} φ(k, s)` uniformly Lipschitz with constant `O(s²)`, which gives the
threshold slope by dominated convergence. The first-moment-only exceptional case is not covered.

**Proof sketch.**
* `F(k) = -1 - ∫₀^∞ e^{iks} V(s) φ(k, s) ds` on `Im k ≥ 0` (limit of the cut-off identity).
* Cauchy estimate on the circle of radius `1/s` with the Gronwall bound
  `|φ(z, s)| ≤ s e^{|Im z| s} e^P` gives `|∂ₖ(e^{iks} φ(k, s))| ≤ e^{2+P} s²` on `Im k ≥ 0`, hence
  `|h_s(k) - h_s(0)| ≤ e^{2+P} s² |k|`; dominated convergence (dominant `s²|V|`) and the evenness
  of `φ` in `k` give the threshold slope `-i ∫ s V φ(0, s)`.
* If `F(0) = 0` and the moment vanished: `∫ V φ₀ = -1` and `R φ₀'(R) - φ₀(R) = ∫₀ᴿ s V φ₀`
  give `φ₀(R) = ∫_R^∞ (s - R) V φ₀`, so `|φ₀(R)| ≤ ∫_R^∞ s|V||φ₀|`. This bounds `φ₀` by
  `e^P ∫ s²|V|`, then halves the bound on `[r₁, ∞)` with `∫_{r₁}^∞ s|V| ≤ 1/2`, so `φ₀ = 0`
  there, contradicting uniqueness for the radial equation.
* Finiteness: an accumulation point of zeros is a zero; not in the open half-plane (identity
  theorem), not real nonzero (QA-07.36), and not `0`, where `F(k)/k → c ≠ 0`.
* Count: the round-11 winding argument, with the factor of `H` at a threshold zero defined by the
  limit `c` of `F(k)/k` instead of `F'(0)` (no differentiability at `0` is needed).

**Not covered.** The exceptional case under the first moment alone; Bargmann's bound; higher
partial waves; the Jost solution `f(k, r)` itself.

Catalogue: QA-07.41–QA-07.43 (drafts). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-! ### Helper lemmas -/

private lemma jx_ii {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (fun s => s * ‖V s‖) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ((continuousOn_id.mul hV.norm).mono ?_)
  intro x hx
  rw [Set.mem_uIcc] at hx
  show 0 ≤ x
  rcases hx with h | h <;> linarith [h.1]

/-- `∫₀ᵇ s|V| ≤ ∫₀^∞ s|V|`. -/
private lemma jx_int_le_P {V : ℝ → ℂ}
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {b : ℝ} (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, s * ‖V s‖ ≤ ∫ s in Ioi (0 : ℝ), s * ‖V s‖ := by
  rw [intervalIntegral.integral_of_le hb]
  refine MeasureTheory.setIntegral_mono_set hInt ?_
    (MeasureTheory.ae_of_all _ fun x (hx : x ∈ Ioc (0 : ℝ) b) =>
      (Ioc_subset_Ioi_self hx : x ∈ Ioi (0 : ℝ)))
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
    (MeasureTheory.ae_of_all _ fun s (hs : 0 < s) => ?_)
  exact mul_nonneg hs.le (norm_nonneg _)

/-- Uniform a priori bound `|φ_R(k, s)| ≤ s e^{|Im k| s} e^P` for `0 ≤ s ≤ R`. -/
private lemma jx_phi_bound {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {R s : ℝ} (hs : 0 ≤ s)
    (hsR : s ≤ R) (k : ℂ) :
    ‖regularSolution R V k s‖ ≤
      s * Real.exp (|k.im| * s) * Real.exp (∫ t in Ioi (0 : ℝ), t * ‖V t‖) := by
  have h := regularSolution_norm_le_gronwall R V (hs.trans hsR) (hV.mono Icc_subset_Ici_self) k s
    ⟨hs, hsR⟩
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (jx_int_le_P hInt hs))
    (mul_nonneg hs (Real.exp_pos _).le))

/-- For `0 ≤ s ≤ R`, the regular solution of the cut-off `R` at `s` is that of the cut-off `s`. -/
private lemma jx_phi_eq {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) {R s : ℝ} (hs : 0 ≤ s)
    (hsR : s ≤ R) (k : ℂ) : regularSolution R V k s = regularSolution s V k s :=
  (regularSolution_eq_of_le V hs hsR (hV.mono Icc_subset_Ici_self) k ⟨hs, le_rfl⟩).1.symm

/-- `s ↦ φ(k, s)` (no cut-off) is continuous on `[0, ∞)`. -/
private lemma jx_phi_contOn {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) (k : ℂ) :
    ContinuousOn (fun s => regularSolution s V k s) (Ici 0) := by
  intro s₀ hs₀
  have hs₀ : (0 : ℝ) ≤ s₀ := hs₀
  have hR : (0 : ℝ) ≤ s₀ + 1 := by linarith
  have hc : ContinuousAt (regularSolution (s₀ + 1) V k) s₀ :=
    (regularSolution_hasDerivAt (s₀ + 1) V hR (hV.mono Icc_subset_Ici_self) k s₀).1.continuousAt
  have hev : regularSolution (s₀ + 1) V k =ᶠ[𝓝[Ici 0] s₀] fun s => regularSolution s V k s := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show s₀ < s₀ + 1 by linarith))] with s hs1 hs2
    exact jx_phi_eq hV hs1 (le_of_lt hs2) k
  exact hc.continuousWithinAt.congr_of_eventuallyEq hev.symm
    (jx_phi_eq hV hs₀ (by linarith) k).symm

/-- `‖e^{iks}‖ = e^{-Im k · s}`. -/
private lemma jx_norm_exp (k : ℂ) (s : ℝ) : ‖exp (I * k * s)‖ = Real.exp (-(k.im * s)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- The integrand `e^{iks} V φ` of the Jost function is integrable on `(0, ∞)`. -/
private lemma jx_integrable {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) (k : ℂ) (hk : 0 ≤ k.im) :
    MeasureTheory.IntegrableOn (fun s : ℝ => exp (I * k * s) * V s * regularSolution s V k s)
      (Ioi 0) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, (∫ t in Ioi (0 : ℝ), t * ‖V t‖) = P := ⟨_, rfl⟩
  have hc : ContinuousOn (fun s : ℝ => exp (I * k * s) * V s * regularSolution s V k s) (Ioi 0) := by
    have h1 : Continuous fun s : ℝ => exp (I * k * s) := by fun_prop
    exact ((h1.continuousOn.mul (hV.mono Ioi_subset_Ici_self)).mul
      ((jx_phi_contOn hV k).mono Ioi_subset_Ici_self))
  refine MeasureTheory.Integrable.mono' (hInt.const_mul (Real.exp P))
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
    (MeasureTheory.ae_of_all _ fun s (hs : 0 < s) => ?_)
  have hb := jx_phi_bound hV hInt hs.le le_rfl k
  rw [abs_of_nonneg hk, hP] at hb
  rw [norm_mul, norm_mul, jx_norm_exp]
  calc Real.exp (-(k.im * s)) * ‖V s‖ * ‖regularSolution s V k s‖
      ≤ Real.exp (-(k.im * s)) * ‖V s‖ * (s * Real.exp (k.im * s) * Real.exp P) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    _ = Real.exp P * (s * ‖V s‖) * (Real.exp (-(k.im * s)) * Real.exp (k.im * s)) := by ring
    _ = Real.exp P * (s * ‖V s‖) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Integral representation** `F(k) = -1 - ∫₀^∞ e^{iks} V(s) φ(k, s) ds` on `Im k ≥ 0`. -/
private lemma jx_rep {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) (k : ℂ) (hk : 0 ≤ k.im) :
    jostFunctionInf V k =
      -1 - ∫ s in Ioi (0 : ℝ), exp (I * k * s) * V s * regularSolution s V k s := by
  have h1 := (jostFunctionInf_tendsto_shortRange V hV hInt k hk).1
  have h2 : Tendsto (fun R : ℝ => jostFunction R V k) atTop
      (𝓝 (-1 - ∫ s in Ioi (0 : ℝ), exp (I * k * s) * V s * regularSolution s V k s)) := by
    have := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (jx_integrable hV hInt k hk)
      tendsto_id).const_sub (-1)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    rw [jostFunction_eq_neg_one_sub_integral R V hR (hV.mono Icc_subset_Ici_self) k]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [id] at hs
    rw [uIcc_of_le hR] at hs
    simp only [jx_phi_eq hV hs.1 hs.2 k]
  exact tendsto_nhds_unique h1 h2

/-- `h_s(q) = e^{iqs} φ(q, s)` satisfies `|h_s'(q)| ≤ e² e^P s²` on `Im q ≥ 0`, `s > 0`
(Cauchy estimate on the circle of radius `1/s`). -/
private lemma jx_dh_bound {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {s : ℝ} (hs : 0 < s)
    (q : ℂ) (hq : 0 ≤ q.im) :
    ‖deriv (fun z => exp (I * z * s) * regularSolution s V z s) q‖ ≤
      Real.exp 2 * Real.exp (∫ t in Ioi (0 : ℝ), t * ‖V t‖) * s ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, (∫ t in Ioi (0 : ℝ), t * ‖V t‖) = P := ⟨_, rfl⟩
  rw [hP]
  have hd : Differentiable ℂ (fun z => exp (I * z * s) * regularSolution s V z s) := by
    have h1 : Differentiable ℂ fun z : ℂ => exp (I * z * s) := by fun_prop
    exact h1.mul (regularSolution_differentiable s V hs.le (hV.mono Icc_subset_Ici_self) s).1
  have hρ : 0 < 1 / s := by positivity
  have hsph : ∀ z ∈ sphere q (1 / s),
      ‖exp (I * z * s) * regularSolution s V z s‖ ≤ Real.exp 2 * Real.exp P * s := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 := Complex.abs_im_le_norm (z - q)
    have hsub : (z - q).im = z.im - q.im := by simp
    rw [hsub, hz] at h1
    have hlow : q.im - 1 / s ≤ z.im := by linarith [neg_abs_le (z.im - q.im)]
    have hkey : -(z.im * s) + |z.im| * s ≤ 2 := by
      rcases le_total 0 z.im with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]
        have : -(1 / s) ≤ z.im := by linarith
        have e : (1 / s) * s = 1 := by field_simp
        nlinarith
    have hb := jx_phi_bound hV hInt hs.le le_rfl z
    rw [hP] at hb
    rw [norm_mul, jx_norm_exp]
    calc Real.exp (-(z.im * s)) * ‖regularSolution s V z s‖
        ≤ Real.exp (-(z.im * s)) * (s * Real.exp (|z.im| * s) * Real.exp P) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = Real.exp (-(z.im * s) + |z.im| * s) * Real.exp P * s := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp 2 * Real.exp P * s := by
          gcongr
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd.diffContOnCl hsph).trans
    (le_of_eq ?_)
  rw [div_div_eq_mul_div, div_one]
  ring

/-- Mean-value bound `|h_s(k) - h_s(0)| ≤ e² e^P s² |k|` on `Im k ≥ 0`. -/
private lemma jx_h_sub {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {s : ℝ} (hs : 0 < s)
    (k : ℂ) (hk : 0 ≤ k.im) :
    ‖exp (I * k * s) * regularSolution s V k s - exp (I * 0 * s) * regularSolution s V 0 s‖ ≤
      Real.exp 2 * Real.exp (∫ t in Ioi (0 : ℝ), t * ‖V t‖) * s ^ 2 * ‖k‖ := by
  have hd : Differentiable ℂ (fun z => exp (I * z * s) * regularSolution s V z s) := by
    have h1 : Differentiable ℂ fun z : ℂ => exp (I * z * s) := by fun_prop
    exact h1.mul (regularSolution_differentiable s V hs.le (hV.mono Icc_subset_Ici_self) s).1
  have h := (convex_halfSpace_im_ge (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun z => exp (I * z * s) * regularSolution s V z s)
    (fun z _ => hd z) (fun z hz => jx_dh_bound hV hInt hs z hz)
    (show (0 : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp) (show k ∈ {z : ℂ | 0 ≤ z.im} from hk)
  simpa using h

/-- The `k`-derivative of `h_s(k) = e^{iks} φ(k, s)` at `k = 0` is `i s φ(0, s)`: `φ` is even
in `k`. -/
private lemma jx_h_hasDerivAt {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun z => exp (I * z * s) * regularSolution s V z s)
      (I * s * regularSolution s V 0 s) 0 := by
  set f : ℂ → ℂ := fun z => regularSolution s V z s
  have hdf : Differentiable ℂ f :=
    (regularSolution_differentiable s V hs (hV.mono Icc_subset_Ici_self) s).1
  have heven : (fun z => f (-z)) = f := funext fun z => (regularSolution_neg s V z s).1
  have hd0 : deriv f 0 = 0 := by
    have h := deriv_comp_neg (f := f) (x := (0 : ℂ))
    rw [heven, neg_zero] at h
    linear_combination (1 / 2 : ℂ) * h
  have hf : HasDerivAt f 0 0 := by
    have := (hdf 0).hasDerivAt
    rwa [hd0] at this
  have he : HasDerivAt (fun z : ℂ => exp (I * z * s)) (exp (I * 0 * s) * (I * 1 * s)) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_mul I).mul_const (s : ℂ)).cexp
  have := he.mul hf
  convert this using 1
  simp [f]

/-! ### Threshold behaviour under a second moment -/

/-- **Threshold slope** for `∫ r|V| < ∞` and `∫ r²|V| < ∞`: as `k → 0` in the closed upper
half-plane, `(F(k) - F(0))/k → -i ∫₀^∞ s V(s) φ(0, s) ds`, where `φ(0, s)` is the zero-energy
regular solution (`regularSolution s V 0 s` needs no cut-off beyond `s`). Complex `V` allowed. -/
theorem jostFunctionInf_threshold_slope_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0)) :
    Tendsto (fun k => (jostFunctionInf V k - jostFunctionInf V 0) / k)
      (𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0)
      (𝓝 (-I * ∫ s in Ioi (0 : ℝ), (s : ℂ) * V s * regularSolution s V 0 s)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, (∫ t in Ioi (0 : ℝ), t * ‖V t‖) = P := ⟨_, rfl⟩
  set h : ℝ → ℂ → ℂ := fun s z => exp (I * z * s) * regularSolution s V z s with hh
  set l := 𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] (0 : ℂ)
  have hhc : ∀ z, ContinuousOn (fun s => h s z) (Ioi 0) := fun z => by
    have h1 : Continuous fun s : ℝ => exp (I * z * s) := by fun_prop
    exact h1.continuousOn.mul ((jx_phi_contOn hV z).mono Ioi_subset_Ici_self)
  -- the difference quotient as an integral
  have hq : ∀ k : ℂ, 0 ≤ k.im → (jostFunctionInf V k - jostFunctionInf V 0) / k =
      ∫ s in Ioi (0 : ℝ), -(V s * ((h s k - h s 0) / k)) := by
    intro k hk
    have e : (∫ s in Ioi (0 : ℝ), -(V s * ((h s k - h s 0) / k))) =
        ((∫ s in Ioi (0 : ℝ), exp (I * 0 * s) * V s * regularSolution s V 0 s) -
          ∫ s in Ioi (0 : ℝ), exp (I * k * s) * V s * regularSolution s V k s) / k := by
      rw [← MeasureTheory.integral_sub (jx_integrable hV hInt 0 le_rfl)
        (jx_integrable hV hInt k hk), ← MeasureTheory.integral_div]
      congr 1
      funext s
      simp only [hh]
      ring
    rw [e, jx_rep hV hInt k hk, jx_rep hV hInt 0 le_rfl]
    ring_nf
  have hlim : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), -(V s * ((h s k - h s 0) / k))) l
      (𝓝 (∫ s in Ioi (0 : ℝ), -(V s * (I * s * regularSolution s V 0 s)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s => Real.exp 2 * Real.exp P * (s ^ 2 * ‖V s‖)) ?_ ?_ (hInt2.const_mul _) ?_
    · refine Eventually.of_forall fun k => ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (((hV.mono Ioi_subset_Ici_self).mul (((hhc k).sub (hhc 0)).div_const k))).neg
    · filter_upwards [self_mem_nhdsWithin] with k hk
      obtain ⟨hk0, hkne⟩ := hk
      have hkne : k ≠ 0 := hkne
      have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hkne
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (MeasureTheory.ae_of_all _ fun s (hs : 0 < s) => ?_)
      have hb := jx_h_sub hV hInt hs k hk0
      rw [hP] at hb
      rw [norm_neg, norm_mul, norm_div]
      calc ‖V s‖ * (‖h s k - h s 0‖ / ‖k‖)
          ≤ ‖V s‖ * (Real.exp 2 * Real.exp P * s ^ 2 * ‖k‖ / ‖k‖) := by
            gcongr
        _ = Real.exp 2 * Real.exp P * (s ^ 2 * ‖V s‖) := by
            field_simp
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (MeasureTheory.ae_of_all _ fun s (hs : 0 < s) => ?_)
      have hd := hasDerivAt_iff_tendsto_slope.mp (jx_h_hasDerivAt hV hs.le)
      have hd' := hd.mono_left (nhdsWithin_mono _ (fun x (hx : x ∈ {k : ℂ | 0 ≤ k.im} \ {0}) =>
        (hx.2 : x ∈ ({0}ᶜ : Set ℂ))))
      refine (hd'.const_mul (V s)).neg.congr' ?_
      refine Eventually.of_forall fun k => ?_
      simp only [slope_def_field, sub_zero, hh]
  have hval : (∫ s in Ioi (0 : ℝ), -(V s * (I * s * regularSolution s V 0 s))) =
      -I * ∫ s in Ioi (0 : ℝ), (s : ℂ) * V s * regularSolution s V 0 s := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext s
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (hq k hk.1).symm

/-- Splitting `∫₀^∞ = ∫₀ᴿ + ∫_R^∞`. -/
private lemma jx_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : MeasureTheory.IntegrableOn f (Ioi 0)) {R : ℝ} (hR : 0 ≤ R) :
    ∫ s in Ioi (0 : ℝ), f s = (∫ s in (0 : ℝ)..R, f s) + ∫ s in Ioi R, f s := by
  rw [intervalIntegral.integral_of_le hR, ← MeasureTheory.setIntegral_union
    (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self)
    (hf.mono_set (Ioi_subset_Ioi hR)), Ioc_union_Ioi_eq_Ioi hR]

private lemma jx_radialSystem_lipschitz {W : ℝ → ℂ} {B : ℝ} (hWb : ∀ s, ‖W s‖ ≤ B) (E : ℂ)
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

/-- The regular solution and its derivative never vanish together. -/
private lemma jx_pair_ne_zero {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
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
    (fun t => (jx_radialSystem_lipschitz hBc (k ^ 2) t).lipschitzOnWith)
    (fun t => ⟨hg t, trivial⟩) (fun t => ⟨hz t, trivial⟩) (by simp [g, h1, h2])
  have h0 := congrArg (fun f => (f 0).2) heq
  simp [g, (regularSolution_zero R V k).2] at h0

/-- `R φ'(0, R) - φ(0, R) = ∫₀ᴿ s V φ(0, s)` (derivative of `t φ' - φ` is `t V φ`). -/
private lemma jx_moment_identity {V : ℝ → ℂ} (hV : ContinuousOn V (Ici 0)) {R : ℝ} (hR : 0 ≤ R) :
    (R : ℂ) * regularSolutionDeriv R V 0 R - regularSolution R V 0 R =
      ∫ s in (0 : ℝ)..R, (s : ℂ) * V s * regularSolution s V 0 s := by
  have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
  have hderiv : ∀ t ∈ uIcc 0 R, HasDerivAt
      (fun t : ℝ => (t : ℂ) * regularSolutionDeriv R V 0 t - regularSolution R V 0 t)
      ((t : ℂ) * ((V t - (0 : ℂ) ^ 2) * regularSolution R V 0 t)) t := by
    intro t ht
    rw [uIcc_of_le hR] at ht
    have hode := regularSolution_ode R V hR hVR 0 t ht
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) ((1 : ℝ) : ℂ) t :=
      (hasDerivAt_id t).ofReal_comp
    have := (hid.mul hode.2).sub hode.1
    convert this using 1
    push_cast
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) * ((V t - (0 : ℂ) ^ 2) * regularSolution R V 0 t))
      MeasureTheory.volume 0 R := by
    refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
    have hc : Continuous (regularSolution R V 0) := continuous_iff_continuousAt.mpr fun r =>
      (regularSolution_hasDerivAt R V hR hVR 0 r).1.continuousAt
    exact (continuous_ofReal.continuousOn).mul ((hVR.sub continuousOn_const).mul hc.continuousOn)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [(regularSolution_zero R V 0).1] at hF
  simp only [ofReal_zero, zero_mul, sub_zero] at hF
  rw [← hF]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hR] at ht
  simp only [jx_phi_eq hV ht.1 ht.2]
  ring

/-- **Threshold slope is nonzero at a zero-energy resonance.** If `F(0) = 0` (with
`∫ r|V| < ∞`, `∫ r²|V| < ∞`, complex `V` allowed), then `∫₀^∞ s V(s) φ(0, s) ds ≠ 0`. -/
theorem jostFunctionInf_threshold_moment_ne_zero_shortRange (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hZero : jostFunctionInf V 0 = 0) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) * V s * regularSolution s V 0 s) ≠ 0 := by
  intro hc0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, (∫ t in Ioi (0 : ℝ), t * ‖V t‖) = P := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, ∀ s, regularSolution s V 0 s = φ s := ⟨_, fun _ => rfl⟩
  have hφfun : (fun s => regularSolution s V 0 s) = φ := funext hφ
  simp only [hφ] at hc0
  have hφc : ContinuousOn φ (Ioi 0) := hφfun ▸ (jx_phi_contOn hV 0).mono Ioi_subset_Ici_self
  have hφb : ∀ s, 0 < s → ‖φ s‖ ≤ s * Real.exp P := fun s hs => by
    have := jx_phi_bound hV hInt hs.le le_rfl 0
    simpa [hφ, hP] using this
  -- integrability of `V φ` and `s V φ`
  have hI0 : MeasureTheory.IntegrableOn (fun s : ℝ => V s * φ s) (Ioi 0) := by
    have := jx_integrable hV hInt 0 le_rfl
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp [hφ]
  have hI1 : MeasureTheory.IntegrableOn (fun s : ℝ => (s : ℂ) * V s * φ s) (Ioi 0) := by
    refine MeasureTheory.Integrable.mono' (hInt2.const_mul (Real.exp P))
      ((((continuous_ofReal.continuousOn).mul (hV.mono Ioi_subset_Ici_self)).mul
        hφc).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (MeasureTheory.ae_of_all _ fun s (hs : 0 < s) => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc s * ‖V s‖ * ‖φ s‖ ≤ s * ‖V s‖ * (s * Real.exp P) :=
          mul_le_mul_of_nonneg_left (hφb s hs) (mul_nonneg hs.le (norm_nonneg _))
      _ = Real.exp P * (s ^ 2 * ‖V s‖) := by ring
  -- `∫ V φ = -1` from `F(0) = 0`
  have hA : ∫ s in Ioi (0 : ℝ), V s * φ s = -1 := by
    have h := jx_rep hV hInt 0 le_rfl
    rw [hZero] at h
    have e : (∫ s in Ioi (0 : ℝ), exp (I * 0 * s) * V s * regularSolution s V 0 s) =
        ∫ s in Ioi (0 : ℝ), V s * φ s := by
      congr 1; funext s; simp [hφ]
    rw [e] at h
    linear_combination h
  -- `φ'(0, R) = 1 + ∫₀ᴿ V φ`
  have hD : ∀ R, 0 ≤ R → regularSolutionDeriv R V 0 R = 1 + ∫ s in (0 : ℝ)..R, V s * φ s := by
    intro R hR
    have h1 := jostFunction_eq_neg_one_sub_integral R V hR (hV.mono Icc_subset_Ici_self) 0
    have h2 : jostFunction R V 0 = -regularSolutionDeriv R V 0 R := by
      simp [jostFunction]
    have e : (∫ s in (0 : ℝ)..R, exp (I * 0 * s) * V s * regularSolution R V 0 s) =
        ∫ s in (0 : ℝ)..R, V s * φ s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hR] at hs
      simp [hφ, jx_phi_eq hV hs.1 hs.2]
    rw [h2, e] at h1
    linear_combination -h1
  -- `φ(0, R) = ∫_R^∞ (s - R) V φ` when the moment vanishes
  have hrep : ∀ R, 0 < R → φ R = ∫ s in Ioi R, ((s : ℂ) - R) * (V s * φ s) := by
    intro R hR
    have hm := jx_moment_identity hV hR.le
    simp only [hφ] at hm
    have hs0 := jx_split hI0 hR.le
    have hs1 := jx_split hI1 hR.le
    rw [hA] at hs0
    rw [hc0] at hs1
    have hDR := hD R hR.le
    have hsub : (∫ s in Ioi R, ((s : ℂ) - R) * (V s * φ s)) =
        (∫ s in Ioi R, (s : ℂ) * V s * φ s) - (R : ℂ) * ∫ s in Ioi R, V s * φ s := by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub
        (hI1.mono_set (Ioi_subset_Ioi hR.le)) ((hI0.mono_set (Ioi_subset_Ioi hR.le)).const_mul _)]
      congr 1; funext s; ring
    rw [hsub]
    rw [hDR] at hm
    linear_combination -hm - (R : ℂ) * hs0 + hs1
  -- `|φ(0, R)| ≤ ∫_R^∞ s |V| |φ|`
  set G : ℝ → ℝ := fun s => ‖(s : ℂ) * V s * φ s‖ with hG
  have hGi : MeasureTheory.IntegrableOn G (Ioi 0) := hI1.norm
  have hbound : ∀ R, 0 < R → ‖φ R‖ ≤ ∫ s in Ioi R, G s := by
    intro R hR
    rw [hrep R hR]
    refine MeasureTheory.norm_integral_le_of_norm_le (hGi.mono_set (Ioi_subset_Ioi hR.le)) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (MeasureTheory.ae_of_all _ fun s (hs : R < s) => ?_)
    have hs0 : 0 < s := hR.trans hs
    simp only [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have : ‖(s : ℂ) - R‖ ≤ s := by
      rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    calc ‖(s : ℂ) - R‖ * (‖V s‖ * ‖φ s‖) ≤ s * (‖V s‖ * ‖φ s‖) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = s * ‖V s‖ * ‖φ s‖ := by ring
  -- a uniform bound
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, (∫ s in Ioi (0 : ℝ), s ^ 2 * ‖V s‖) = Q := ⟨_, rfl⟩
  have hGle : ∀ s, 0 < s → G s ≤ Real.exp P * (s ^ 2 * ‖V s‖) := fun s hs => by
    simp only [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc s * ‖V s‖ * ‖φ s‖ ≤ s * ‖V s‖ * (s * Real.exp P) :=
          mul_le_mul_of_nonneg_left (hφb s hs) (mul_nonneg hs.le (norm_nonneg _))
      _ = Real.exp P * (s ^ 2 * ‖V s‖) := by ring
  have hb0 : ∀ R, 0 < R → ‖φ R‖ ≤ Real.exp P * Q := by
    intro R hR
    refine (hbound R hR).trans ?_
    have h1 : ∫ s in Ioi R, G s ≤ ∫ s in Ioi R, Real.exp P * (s ^ 2 * ‖V s‖) :=
      MeasureTheory.setIntegral_mono_on (hGi.mono_set (Ioi_subset_Ioi hR.le))
        ((show MeasureTheory.IntegrableOn (fun s => Real.exp P * (s ^ 2 * ‖V s‖)) (Ioi 0) MeasureTheory.volume from
          hInt2.const_mul (Real.exp P)).mono_set (Ioi_subset_Ioi hR.le)) measurableSet_Ioi
        fun s (hs : R < s) => hGle s (hR.trans hs)
    have h2 : ∫ s in Ioi R, Real.exp P * (s ^ 2 * ‖V s‖) ≤
        ∫ s in Ioi (0 : ℝ), Real.exp P * (s ^ 2 * ‖V s‖) := by
      refine MeasureTheory.setIntegral_mono_set (hInt2.const_mul _) ?_
        (MeasureTheory.ae_of_all _ (Ioi_subset_Ioi hR.le))
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (MeasureTheory.ae_of_all _ fun s (_ : 0 < s) => by positivity)
    have h3 : (∫ s in Ioi (0 : ℝ), Real.exp P * (s ^ 2 * ‖V s‖)) = Real.exp P * Q := by
      rw [MeasureTheory.integral_const_mul, hQ]
    linarith
  -- choose `r₁` with `∫_{r₁}^∞ s|V| ≤ 1/2`
  have htail : Tendsto (fun R : ℝ => ∫ s in Ioi R, s * ‖V s‖) atTop (𝓝 0) := by
    have h := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := MeasureTheory.volume)
      0 hInt tendsto_id).const_sub (∫ s in Ioi (0 : ℝ), s * ‖V s‖)
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    rw [jx_split hInt hR]
    simp
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp
    (htail.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  set r := max r₁ 1 with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hhalf : ∀ b : ℝ, (∀ s, r ≤ s → ‖φ s‖ ≤ b) → ∀ s, r ≤ s → ‖φ s‖ ≤ b / 2 := by
    intro b hb R hR
    have hR0 : 0 < R := hr0.trans_le hR
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb R hR)
    refine (hbound R hR0).trans ?_
    have h1 : ∫ s in Ioi R, G s ≤ ∫ s in Ioi R, b * (s * ‖V s‖) := by
      refine MeasureTheory.setIntegral_mono_on (hGi.mono_set (Ioi_subset_Ioi hR0.le))
        ((show MeasureTheory.IntegrableOn (fun s => b * (s * ‖V s‖)) (Ioi 0) MeasureTheory.volume from
          hInt.const_mul b).mono_set (Ioi_subset_Ioi hR0.le)) measurableSet_Ioi
        fun s (hs : R < s) => ?_
      have hs0 : 0 < s := hR0.trans hs
      simp only [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      calc s * ‖V s‖ * ‖φ s‖ ≤ s * ‖V s‖ * b :=
            mul_le_mul_of_nonneg_left (hb s (hR.trans hs.le)) (mul_nonneg hs0.le (norm_nonneg _))
        _ = b * (s * ‖V s‖) := by ring
    rw [MeasureTheory.integral_const_mul] at h1
    have h2 : ∫ s in Ioi R, s * ‖V s‖ ≤ 1 / 2 :=
      hr₁ R ((le_max_left _ _).trans hR)
    nlinarith
  have hall : ∀ n : ℕ, ∀ s, r ≤ s → ‖φ s‖ ≤ Real.exp P * Q * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => intro s hs; simpa using hb0 s (hr0.trans_le hs)
    | succ n ih =>
      intro s hs
      have := hhalf _ ih s hs
      rw [pow_succ]
      linarith
  have hzero : ∀ s, r ≤ s → φ s = 0 := by
    intro s hs
    have hT : Tendsto (fun n : ℕ => Real.exp P * Q * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (Real.exp P * Q)
      simpa using this
    have := ge_of_tendsto' hT fun n => hall n s hs
    exact norm_le_zero_iff.mp this
  -- contradiction with uniqueness
  set R := r + 1
  have hR0 : 0 ≤ R := by linarith
  have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
  have hz : ∀ s ∈ Icc r R, regularSolution R V 0 s = 0 := fun s hs => by
    rw [jx_phi_eq hV (hr0.le.trans hs.1) hs.2 0, hφ]
    exact hzero s hs.1
  have hev : regularSolution R V 0 =ᶠ[𝓝 (r + 1 / 2)] fun _ => (0 : ℂ) := by
    filter_upwards [Ioo_mem_nhds (show r < r + 1 / 2 by linarith)
      (show r + 1 / 2 < R by simp only [R]; linarith)] with x hx
    exact hz x (Ioo_subset_Icc_self hx)
  have hd0 : regularSolutionDeriv R V 0 (r + 1 / 2) = 0 :=
    (regularSolution_hasDerivAt R V hR0 hVR 0 (r + 1 / 2)).1.unique
      ((hasDerivAt_const (r + 1 / 2 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev)
  exact jx_pair_ne_zero hR0 hVR 0 (r + 1 / 2)
    (hz _ ⟨by linarith, by simp only [R]; linarith⟩) hd0

/-- **Threshold behaviour at a zero-energy resonance.** For `∫ r|V| < ∞`, `∫ r²|V| < ∞` and
`F(0) = 0` (complex `V` allowed), `F(k) ~ c k` as `k → 0` in the closed upper half-plane, with
`c = -i ∫₀^∞ s V(s) φ(0, s) ds ≠ 0`. -/
theorem jostFunctionInf_threshold_asymptotics_shortRange (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hZero : jostFunctionInf V 0 = 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun k => jostFunctionInf V k / k) (𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0) (𝓝 c) := by
  refine ⟨_, mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (jostFunctionInf_threshold_moment_ne_zero_shortRange V hV hInt hInt2 hZero),
    (jostFunctionInf_threshold_slope_shortRange V hV hInt hInt2).congr fun k => ?_⟩
  rw [hZero, sub_zero]

/-! ### Copied helpers (from `JostShortRangeLevinson`, where they are private) -/

private lemma jx_far {F : ℂ → ℂ}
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


private lemma jx_not_frequently_zero (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)) {z : ℂ} (hz : 0 < z.im) :
    ¬ ∃ᶠ w in 𝓝[≠] z, jostFunctionInf V w = 0 := by
  intro hfr
  have hEq := (jostFunctionInf_continuousOn_shortRange V hV hInt).2.2.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz hfr
  obtain ⟨ρ, hρ0, hρ⟩ := jx_far (jostFunctionInf_tendsto_neg_one_shortRange V hV hInt)
  have him : (I * ((ρ + 1 : ℝ) : ℂ)).im = ρ + 1 := by simp
  have hmem : I * ((ρ + 1 : ℝ) : ℂ) ∈ {k : ℂ | 0 < k.im} := by
    show 0 < (I * ((ρ + 1 : ℝ) : ℂ)).im
    rw [him]; linarith
  refine hρ (I * ((ρ + 1 : ℝ) : ℂ)) (by rw [him]; linarith) ?_ (hEq hmem)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  linarith

/-! ### A continuous logarithm on a convex set -/

/-- A continuous nonvanishing function on a nonempty convex set has a continuous logarithm. -/
private lemma jx_w_jlv_exists_continuous_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma jx_w_exists_continuous_log_uhp (H : ℂ → ℂ) (hH : ContinuousOn H {k : ℂ | 0 ≤ k.im})
    (hne : ∀ k ∈ {k : ℂ | 0 ≤ k.im}, H k ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L {k : ℂ | 0 ≤ k.im} ∧
      ∀ k ∈ {k : ℂ | 0 ≤ k.im}, exp (L k) = H k :=
  jx_w_jlv_exists_continuous_log (convex_halfSpace_im_ge 0) (x₀ := 0) (by simp) H hH hne

/-! ### Generic lemmas -/

/-- A continuous function with values in `2πℤ` on a preconnected set is constant. -/
private lemma jx_w_two_pi_valued_const {α : Type*} [TopologicalSpace α] {S : Set α}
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
private lemma jx_w_exp_eq_one_const {S : Set ℂ} (hS : IsPreconnected S) {g : ℂ → ℂ}
    (hg : ContinuousOn g S) (h1 : ∀ z ∈ S, exp (g z) = 1) {x y : ℂ} (hx : x ∈ S)
    (hy : y ∈ S) : g x = g y := by
  have hre : ∀ z ∈ S, (g z).re = 0 ∧ ∃ n : ℤ, (g z).im = 2 * π * n := by
    intro z hz
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp (h1 z hz)
    rw [hn]
    exact ⟨by simp, n, by simp; ring⟩
  have him := jx_w_two_pi_valued_const hS (Complex.continuous_im.comp_continuousOn hg)
    (fun z hz => (hre z hz).2) hx hy
  exact Complex.ext ((hre x hx).1.trans (hre y hy).1.symm) him

/-- The part of the closed upper half-plane outside a disc is preconnected. -/
private lemma jx_w_far_uhp_preconnected (ρ : ℝ) (hρ : 0 ≤ ρ) :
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

private lemma jx_w_arg_exp_angle (z : ℂ) : (arg (exp z) : Real.Angle) = z.im := by
  rw [arg_exp, toIocMod, Real.Angle.coe_sub, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi,
    smul_zero, sub_zero]

private lemma jx_w_arg_prod_angle {ι : Type*} (t : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ t, f i ≠ 0) :
    (arg (∏ i ∈ t, f i) : Real.Angle) = ∑ i ∈ t, (arg (f i) : Real.Angle) := by
  classical
  revert hf
  refine Finset.induction_on t (fun _ => by simp) ?_
  intro a t ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    arg_mul_coe_angle (hf a (by simp))
      (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (by simp [hi])),
    ih fun i hi => hf i (by simp [hi])]

private lemma jx_w_angle_coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : Real.Angle) = ∑ i ∈ t, (f i : Real.Angle) := by
  classical
  refine Finset.induction_on t (by simp) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Real.Angle.coe_add, ih]

/-! ### Limits of arguments along the real axis -/

private lemma jx_w_tendsto_arg_add_nhds (c : ℂ) (hc : c ∈ slitPlane) :
    Tendsto (fun k : ℝ => arg ((k : ℂ) + c)) (𝓝 0) (𝓝 (arg c)) := by
  have h : Tendsto (fun k : ℝ => (k : ℂ) + c) (𝓝 0) (𝓝 c) := by
    simpa using Continuous.tendsto (f := fun k : ℝ => (k : ℂ) + c) (by fun_prop) 0
  exact (continuousAt_arg hc).tendsto.comp h

private lemma jx_w_tendsto_arg_neg_add_nhds (c : ℂ) (hc : c ∈ slitPlane) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) (𝓝 0) (𝓝 (arg c)) := by
  have h : Tendsto (fun k : ℝ => -(k : ℂ) + c) (𝓝 0) (𝓝 c) := by
    simpa using Continuous.tendsto (f := fun k : ℝ => -(k : ℂ) + c) (by fun_prop) 0
  exact (continuousAt_arg hc).tendsto.comp h

private lemma jx_w_tendsto_ofReal_inv_atTop :
    Tendsto (fun k : ℝ => ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℝ => ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rwa [ofReal_zero] at h

private lemma jx_w_tendsto_arg_add_atTop (c : ℂ) :
    Tendsto (fun k : ℝ => arg ((k : ℂ) + c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℝ => 1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (jx_w_tendsto_ofReal_inv_atTop.const_mul c).const_add 1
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

private lemma jx_w_tendsto_arg_neg_add_atTop_of_im_pos (c : ℂ) (hc : 0 < c.im) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) atTop (𝓝 π) := by
  have h1 : Tendsto (fun k : ℝ => -1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop
      (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (jx_w_tendsto_ofReal_inv_atTop.const_mul c).const_add (-1), ?_⟩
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

private lemma jx_w_tendsto_arg_neg_add_atTop_of_im_neg (c : ℂ) (hc : c.im < 0) :
    Tendsto (fun k : ℝ => arg (-(k : ℂ) + c)) atTop (𝓝 (-π)) := by
  have h1 : Tendsto (fun k : ℝ => -1 + c * ((k⁻¹ : ℝ) : ℂ)) atTop
      (𝓝[{z : ℂ | z.im < 0}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (jx_w_tendsto_ofReal_inv_atTop.const_mul c).const_add (-1), ?_⟩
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
private lemma jx_w_arg_pair_limits (w : ℂ) (hw : w = 0 ∨ 0 < w.im) :
    ∃ A B C : ℝ,
      Tendsto (fun k : ℝ => arg ((k : ℂ) + I) - arg ((k : ℂ) - w)) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun k : ℝ => arg (-(k : ℂ) + I) - arg (-(k : ℂ) - w)) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun k : ℝ => arg ((k : ℂ) + I) - arg ((k : ℂ) - w)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℝ => arg (-(k : ℂ) + I) - arg (-(k : ℂ) - w)) atTop (𝓝 C) ∧
      A + C - B = if w = 0 then π else 2 * π := by
  have hIs : I ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hI0 := (jx_w_tendsto_arg_add_nhds I hIs).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hI0' := (jx_w_tendsto_arg_neg_add_nhds I hIs).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hIinf := jx_w_tendsto_arg_add_atTop I
  have hIinf' := jx_w_tendsto_arg_neg_add_atTop_of_im_pos I (by simp)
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
        simpa using jx_w_tendsto_arg_add_atTop 0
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
        ((jx_w_tendsto_arg_add_nhds (-w) hws).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    · rw [← arg_I]
      simpa [sub_eq_add_neg] using hI0'.sub
        ((jx_w_tendsto_arg_neg_add_nhds (-w) hws).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    · simpa [sub_eq_add_neg] using hIinf.sub (jx_w_tendsto_arg_add_atTop (-w))
    · simpa [sub_eq_add_neg] using hIinf'.sub
        (jx_w_tendsto_arg_neg_add_atTop_of_im_neg (-w) (by simp [hw]))

/-- **Winding count with a threshold zero** (adapted from `JostShortRangeLevinson`, where the
version with `F(0) ≠ 0` is private). An `F` continuous on the closed upper half-plane and
complex-differentiable in the open one, with simple zeros there, with the reflection symmetry
`F(-k) = conj F(k)` on the real axis, the limit `-1` at infinity, finitely many zeros in the
closed upper half-plane, no zero on the positive real axis, and, if `F(0) = 0`, a nonzero limit
`c` of `F(k)/k` as `k → 0` within the closed upper half-plane (no differentiability at `0`):
any continuous argument `θ` of `F` on `(0, ∞)` has limits at `0+` and `∞`, and
`θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`. -/
private lemma jx_w_winding_count (F : ℂ → ℂ) (hF : ∀ k : ℂ, 0 < k.im → DifferentiableAt ℂ F k)
    (hFc : ContinuousOn F {k : ℂ | 0 ≤ k.im}) (c : ℂ)
    (hthr : F 0 = 0 → c ≠ 0 ∧
      Tendsto (fun k => F k / k) (𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0) (𝓝 c))
    (hsym : ∀ k : ℝ, F (-(k : ℂ)) = conj (F k))
    (hlim : Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 ≤ k.im ∧ F k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → F k = 0 → deriv F k ≠ 0)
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
    if k ∈ s then -(if k = 0 then c else deriv F k) * (k + I) ^ m / Qe k k
    else -F k * (k + I) ^ m / Q k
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
    · by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨hc, hT⟩ := hthr ((hmem 0).mp hk).2
        rw [← continuousWithinAt_diff_self, ContinuousWithinAt]
        have hev : ∀ᶠ x in 𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0,
            -(F x / x) * (x + I) ^ m / Qe 0 x = H x := by
          have : (↑(s.erase 0) : Set ℂ)ᶜ ∈ 𝓝 (0 : ℂ) :=
            (s.erase 0).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
          filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with x hx hxk
          have hx0 : x ≠ 0 := hxk.2
          have hxs : x ∉ s := fun hxs => hx (Finset.mem_erase.mpr ⟨hx0, hxs⟩)
          simp only [H, Q, if_neg hxs, hQsplit 0 hk x, sub_zero, div_eq_mul_inv, mul_inv]
          ring
        have hq : Tendsto (Qe 0) (𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0) (𝓝 (Qe 0 0)) :=
          (hQec 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hp : Tendsto (fun x : ℂ => (x + I) ^ m) (𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0)
            (𝓝 ((0 + I) ^ m)) := hPc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hne : Qe 0 0 ≠ 0 := hQene 0 0 (by simp)
        have hlim' := (hT.neg.mul hp).div hq hne
        simp only [H, if_pos hk, if_pos (rfl : (0 : ℂ) = 0)]
        exact hlim'.congr' hev
      have hkpos : 0 < k.im := (hdich k hk).resolve_left hk0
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
      simp only [H, if_pos hk, if_neg hk0]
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
      have hD : (if k = 0 then c else deriv F k) ≠ 0 := by
        by_cases hk0 : k = 0
        · rw [if_pos hk0]
          subst hk0
          exact (hthr ((hmem 0).mp hks).2).1
        · rw [if_neg hk0]
          exact hsimple k ((hdich k hks).resolve_left hk0) ((hmem k).mp hks).2
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD)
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
  obtain ⟨L, hLc, hLexp⟩ := jx_w_exists_continuous_log_uhp H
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
    jx_w_exp_eq_one_const (jx_w_far_uhp_preconnected ρ (by linarith)) hgc hg1 hk hρD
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
      rw [← hLexp x (by simp), jx_w_arg_exp_angle]
    rw [h1, hHform x hxs, arg_mul_coe_angle (neg_ne_zero.mpr hFx) hprod_ne,
      arg_neg_coe_angle hFx,
      jx_w_arg_prod_angle _ _ fun w hw => div_ne_zero hxI (hxw w hw), Real.Angle.coe_add,
      Real.Angle.coe_add, jx_w_angle_coe_sum]
    rw [Finset.sum_congr rfl fun w hw => arg_div_coe_angle hxI (hxw w hw)]
    simp only [Real.Angle.coe_sub]
    abel
  -- The argument of `F` in terms of `θ` on both half-axes.
  have hargpos : ∀ k : ℝ, 0 < k → (arg (F k) : Real.Angle) = θ k := by
    intro k hk
    have hn : 0 < ‖F k‖ := norm_pos_iff.mpr (hreal k hk)
    rw [hθ k hk, arg_ofReal_mul hn, jx_w_arg_exp_angle]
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
    refine jx_w_two_pi_valued_const (S := Ioi 0) isPreconnected_Ioi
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
    refine jx_w_two_pi_valued_const (S := Ioi 0) (u := fun k => Λ (-k) - (π - θ k + En k))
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
  choose! A B C hA hB hC hD hsum using fun w (hw : w ∈ s) => jx_w_arg_pair_limits w (hdich w hw)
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



/-! ### Finiteness and Levinson's theorem with a possible threshold zero -/

/-- **Finitely many zeros** for a real potential with `∫ r|V| < ∞` and `∫ r²|V| < ∞`, including
the exceptional case `F(0) = 0`: the Jost function has finitely many zeros in the closed upper
half-plane. -/
theorem jostFunctionInf_zeros_finite_moment2 (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) :
    Set.Finite {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} := by
  by_cases h0 : jostFunctionInf V 0 ≠ 0
  · exact jostFunctionInf_zeros_finite_shortRange V hV hInt hReal h0
  push_neg at h0
  obtain ⟨c, hc, hT⟩ := jostFunctionInf_threshold_asymptotics_shortRange V hV hInt hInt2 h0
  have hev : ∀ᶠ k in 𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0, jostFunctionInf V k ≠ 0 :=
    (hT.eventually (eventually_ne_nhds hc)).mono fun k hk h => hk (by rw [h, zero_div])
  obtain ⟨hcont, -, -⟩ := jostFunctionInf_continuousOn_shortRange V hV hInt
  obtain ⟨ρ, -, hρ⟩ := jx_far (jostFunctionInf_tendsto_neg_one_shortRange V hV hInt)
  have hK : IsCompact ({k : ℂ | 0 ≤ k.im} ∩ closedBall 0 ρ) :=
    (isCompact_closedBall 0 ρ).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hsub : {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} ⊆
      {k : ℂ | 0 ≤ k.im} ∩ closedBall 0 ρ := by
    rintro k ⟨hk, hF⟩
    refine ⟨hk, mem_closedBall_zero_iff.mpr ?_⟩
    by_contra hlt
    exact hρ k hk (not_le.mp hlt).le hF
  have hclosed : IsClosed {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} :=
    hcont.preimage_isClosed_of_isClosed (isClosed_le continuous_const Complex.continuous_im)
      (isClosed_singleton (x := (0 : ℂ)))
  by_contra hinf
  obtain ⟨z, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hzmem : z ∈ {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} :=
    hclosed.closure_subset (mem_closure_iff_clusterPt.mpr hacc.clusterPt)
  obtain ⟨hz0, hFz⟩ := hzmem
  rcases hz0.lt_or_eq with hpos | heq
  · have hfr : ∃ᶠ w in 𝓝[≠] z, jostFunctionInf V w = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hacc).mono fun w hw => hw.2
    exact jx_not_frequently_zero V hV hInt hpos hfr
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← heq])
    by_cases hre : z.re = 0
    · have hz00 : z = 0 := by rw [hz', hre]; simp
      subst hz00
      obtain ⟨U, hUo, h0U, hUsub⟩ := mem_nhdsWithin.mp hev
      obtain ⟨y, ⟨hyU, hy0, hyF⟩, hyne⟩ := accPt_iff_nhds.mp hacc U (hUo.mem_nhds h0U)
      exact hUsub ⟨hyU, hy0, hyne⟩ hyF
    · rw [hz'] at hFz
      exact (jostFunctionInf_ne_zero_of_real_shortRange V hV hInt hReal z.re hre).2 hFz

/-- **Levinson's theorem for short-range potentials with a second moment, including the
exceptional case.** For a real potential continuous on `[0, ∞)` with `∫₀^∞ r|V| < ∞` and
`∫₀^∞ r²|V| < ∞` (s-wave), any continuous argument `θ` of the Jost function on `(0, ∞)` has
limits at `0+` and `+∞`, and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`, with `N` the number of zeros
of `F` in the open upper half-plane (bound states). With the phase shift `δ = -θ` this is
`δ(0) - δ(∞) = π (N + ½·[F(0) = 0])`. -/
theorem jostFunctionInf_levinson_moment2 (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf V k = 0} : ℝ) +
        (if jostFunctionInf V 0 = 0 then 1 / 2 else 0)) := by
  obtain ⟨hc, hD, -⟩ := jostFunctionInf_continuousOn_shortRange V hV hInt
  have hU : IsOpen {k : ℂ | 0 < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsimple : ∀ k : ℂ, 0 < k.im → jostFunctionInf V k = 0 →
      deriv (jostFunctionInf V) k ≠ 0 := by
    intro k h hF
    obtain ⟨hre, -⟩ := jostFunctionInf_upper_zero_eq_shortRange V hV hInt hReal k h hF
    have hk' : k = I * (k.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
    rw [hk'] at hF ⊢
    exact jostFunctionInf_bound_state_simple_shortRange V hV hInt hReal k.im h hF
  exact jx_w_winding_count (jostFunctionInf V)
    (fun k hk => hD.differentiableAt (hU.mem_nhds hk)) hc
    (-I * ∫ s in Ioi (0 : ℝ), (s : ℂ) * V s * regularSolution s V 0 s)
    (fun h0 => ⟨mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
        (jostFunctionInf_threshold_moment_ne_zero_shortRange V hV hInt hInt2 h0),
      (jostFunctionInf_threshold_slope_shortRange V hV hInt hInt2).congr fun k => by
        rw [h0, sub_zero]⟩)
    (fun k => by
      have h := jostFunctionInf_conj_shortRange V hV hInt hReal (k : ℂ) (by simp)
      simpa [Complex.conj_ofReal] using h)
    (jostFunctionInf_tendsto_neg_one_shortRange V hV hInt)
    (jostFunctionInf_zeros_finite_moment2 V hV hInt hInt2 hReal) hsimple
    (fun k hk => (jostFunctionInf_ne_zero_of_real_shortRange V hV hInt hReal k hk.ne').2) θ hθc hθ

/-- **Levinson's theorem in the exceptional case** (zero-energy resonance, `F(0) = 0`), for a
real potential continuous on `[0, ∞)` with `∫₀^∞ r|V| < ∞` and `∫₀^∞ r²|V| < ∞` (s-wave): any
continuous argument `θ` of the Jost function on `(0, ∞)` has limits at `0+` and `+∞`, and
`θ(∞) - θ(0+) = π (N + 1/2)`, `N` the number of bound states. -/
theorem jostFunctionInf_levinson_exceptional_moment2 (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (h0 : jostFunctionInf V 0 = 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf V k = 0} : ℝ) + 1 / 2) := by
  obtain ⟨θ₀, θ₁, h1, h2, h3⟩ := jostFunctionInf_levinson_moment2 V hV hInt hInt2 hReal θ hθc hθ
  exact ⟨θ₀, θ₁, h1, h2, by rw [h3, if_pos h0]⟩

end Coelestis.AdvancedQuantum
