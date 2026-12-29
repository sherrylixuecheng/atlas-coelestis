import Coelestis.AdvancedQuantum.JostHighEnergy

/-!
# QA-07 · The s-wave Jost function of an exponentially decaying potential

**Theory.** For the s-wave radial equation `-φ'' + V φ = k² φ` on `[0, ∞)` with a potential that
decays exponentially, `|V(r)| ≤ C e^{-μ r}` with `μ > 0`, the Jost function `F(k)` is analytic in
the strip `Im k > -μ/2`, continuous up to the real axis, tends to its free value at high energy in
the closed upper half-plane, and (for real `V`) has no real zero `k ≠ 0`. These are the analytic
inputs of Levinson's theorem beyond compact support. The strip `Im k > -μ/2` matches
Correia–Gopalka–Isabella–Wolz, *Analyticity of the black hole S-matrix*, arXiv:2511.11794,
App. A, Eq. (130) (Jost solutions analytic for `Im ω > -μ/2` when `V ∼ e^{-μ|x|}`), read in the
arXiv HTML version on 2026-12-28.

**Construction (truncation route).** `jostFunction R V` (QA-43) is the Jost function of the
cut-off potential `V·1_[0,R]`: `F_R(k) = W(φ, e^{ikr})(R) = -1 - ∫₀ᴿ e^{iks} V φ`. We define
`jostFunctionInf V k = lim_{R → ∞} F_R(k)` and prove that the limit exists, with a rate, on the
strip. In the free convention of QA-43 the free Jost function is `-1`.

**Setting and assumptions** (explicit hypotheses): `V : ℝ → ℂ` continuous on `[0, ∞)`,
`‖V r‖ ≤ C e^{-μ r}` for `r ≥ 0`, `0 < μ`. Complex values are allowed except in the reflection
symmetry and the real-axis bound, which assume `Im V = 0`.

**Proof sketch.**
* Cut-offs agree: `φ_R = φ_{R'}` on `[0, R]` (uniqueness of QA-43).
* Gronwall: from the Volterra equation and `|sin(kx)/k| ≤ x e^{|Im k| x}`,
  `ψ = e^{-|Im k| r}|φ|` obeys `ψ(t) ≤ t(1 + ∫₀ᵗ |V|ψ)`; then `(1 + ∫₀ᵗ|V|ψ) e^{-∫₀ᵗ s|V|}` is
  antitone, so `|φ(k, r)| ≤ r e^{|Im k| r} e^{∫₀ʳ s|V|} ≤ r e^{|Im k| r} e^{C(1/μ + 1/μ²)}`.
* Tail: `F_{R'} - F_R = -∫_R^{R'} e^{iks} V φ`, and the integrand is at most
  `C e^{C(1/μ+1/μ²)} (1 + s) e^{-νs}` when `|Im k| - Im k + ν ≤ μ`. Hence the cut-off Jost
  functions are Cauchy, uniformly on `{|Im k| - Im k + ν < μ}`; these open sets cover the strip.
* Locally uniform limits of entire functions are holomorphic (Mathlib).
* High energy: `|F - F_R| ≤ ε/2` uniformly on `Im k ≥ 0` for one large `R`, then QA-07's
  compact-support high-energy limit for that `R`.
* Real axis: for real `V` and real `k ≠ 0`, `φ` is real and `E = k²φ² + φ'²` obeys
  `|E'| = |2Vφφ'| ≤ (|V|/|k|) E`, so `|F_R(k)|² = E(R) ≥ exp(-∫₀ᴿ|V|/|k|)`, uniformly in `R`.

**Not covered.** The Jost solution `f(k, r)` on `[r, ∞)` itself and the identity
`F = W(φ, f)` (the truncation route avoids it); zeros in the upper half-plane (bound states,
simplicity, finiteness), the threshold behaviour, and the Levinson count for these potentials;
higher partial waves; the integral representation `F = -1 - ∫₀^∞ e^{iks} V φ`.

Catalogue: QA-07.21–QA-07.26 (drafts; `regularSolution_eq_of_le` is an unnumbered helper). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- The Jost function of a potential on `[0, ∞)`: the limit as `R → ∞` of the Jost functions
`jostFunction R V k = W(φ, e^{ikr})(R)` of the cut-off potentials `V·1_[0,R]`. -/
noncomputable def jostFunctionInf (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  limUnder atTop (fun R : ℝ => jostFunction R V k)

private noncomputable def jedTail (ν s : ℝ) : ℝ := Real.exp (-(ν * s)) * ((1 + s) / ν + 1 / ν ^ 2)

private lemma jed_tail_hasDerivAt {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    HasDerivAt (jedTail ν) (-((1 + s) * Real.exp (-(ν * s)))) s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(ν * s))) (Real.exp (-(ν * s)) * (-ν)) s := by
    have := ((hasDerivAt_id s).const_mul ν).neg.exp
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => (1 + s) / ν + 1 / ν ^ 2) (1 / ν) s := by
    have := (((hasDerivAt_id s).const_add 1).div_const ν).add_const (1 / ν ^ 2)
    simpa using this
  have hf : jedTail ν = fun s => Real.exp (-(ν * s)) * ((1 + s) / ν + 1 / ν ^ 2) := rfl
  rw [hf]
  convert h1.mul h2 using 1
  field_simp
  ring

private lemma jed_tail_nonneg {ν : ℝ} (hν : 0 < ν) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ jedTail ν s := by
  unfold jedTail; positivity

private lemma jed_tail_zero (ν : ℝ) : jedTail ν 0 = 1 / ν + 1 / ν ^ 2 := by
  simp [jedTail]

private lemma jed_tail_tendsto {ν : ℝ} (hν : 0 < ν) : Tendsto (jedTail ν) atTop (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ => ν * s) atTop atTop :=
    Tendsto.const_mul_atTop hν tendsto_id
  have he : Tendsto (fun s : ℝ => Real.exp (-(ν * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hse : Tendsto (fun s : ℝ => (ν * s) ^ 1 * Real.exp (-(ν * s))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
  have hsum : Tendsto (fun s : ℝ => Real.exp (-(ν * s)) * (1 / ν + 1 / ν ^ 2) +
      (ν * s) ^ 1 * Real.exp (-(ν * s)) * (1 / ν ^ 2)) atTop (𝓝 (0 * (1 / ν + 1 / ν ^ 2) + 0 * (1 / ν ^ 2))) :=
    (he.mul_const _).add (hse.mul_const _)
  rw [zero_mul, zero_mul, add_zero] at hsum
  refine hsum.congr fun s => ?_
  simp only [jedTail, pow_one]
  field_simp
  ring

private lemma jed_norm_cos_le (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| := by
  have h : ‖(2 : ℂ) * cos z‖ ≤ Real.exp (-z.im) + Real.exp z.im := by
    rw [two_cos]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.norm_exp]
    have e1 : (z * I).re = -z.im := by simp
    have e2 : (-z * I).re = z.im := by simp
    rw [e1, e2]
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  have h1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have h3 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

private lemma jed_norm_sin_div_le (k : ℂ) (hk : k ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    ‖sin (k * x) / k‖ ≤ x * Real.exp (|k.im| * x) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => sin (k * t) / k) (cos (k * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => k * (t : ℂ)) k t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul k
    have h2 : HasDerivAt (fun t : ℝ => sin (k * t)) (cos (k * t) * k) t :=
      (Complex.hasDerivAt_sin _).comp t h1
    have h := h2.div_const k
    refine h.congr_deriv ?_
    field_simp
  have hc : Continuous fun t : ℝ => cos (k * t) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun t _ => hd t) (hc.intervalIntegrable 0 x)
  simp only [Complex.ofReal_zero, mul_zero, Complex.sin_zero, zero_div, sub_zero] at hint
  rw [← hint]
  have hb : ∀ t ∈ Ι (0 : ℝ) x, ‖cos (k * t)‖ ≤ Real.exp (|k.im| * x) := by
    intro t ht
    rw [Set.uIoc_of_le hx] at ht
    refine (jed_norm_cos_le _).trans (Real.exp_le_exp.mpr ?_)
    have : (k * (t : ℂ)).im = k.im * t := by simp
    rw [this, abs_mul, abs_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_nonneg hx]; ring

private lemma jed_clamped_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : Continuous (clampedPotential R V) :=
  hV.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun s => clampedPotential_arg_mem hR s)

private lemma jed_clamped_eq {R : ℝ} {V : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc 0 R) :
    clampedPotential R V s = V s := by
  simp only [clampedPotential, min_eq_right hs.2, max_eq_right hs.1]

private lemma jed_phi_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) : Continuous (regularSolution R V k) :=
  continuous_iff_continuousAt.mpr fun r =>
    (regularSolution_hasDerivAt R V hR hV k r).1.continuousAt

private lemma jed_integral_tail {ν : ℝ} (hν : 0 < ν) (a b : ℝ) :
    ∫ s in a..b, (1 + s) * Real.exp (-(ν * s)) = jedTail ν a - jedTail ν b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun s _ => jed_tail_hasDerivAt hν s)
    ((by fun_prop : Continuous fun s : ℝ => -((1 + s) * Real.exp (-(ν * s)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- The regular solutions built from two cut-offs `R ≤ R'` agree on `[0, R]`. -/
theorem regularSolution_eq_of_le {R R' : ℝ} (V : ℝ → ℂ) (hR : 0 ≤ R) (hRR : R ≤ R')
    (hV : ContinuousOn V (Icc 0 R')) (k : ℂ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    regularSolution R V k r = regularSolution R' V k r ∧
      regularSolutionDeriv R V k r = regularSolutionDeriv R' V k r := by
  have hV' : ContinuousOn V (Icc 0 R) := hV.mono (Icc_subset_Icc_right hRR)
  have h := regularSolution_unique R V hR hV' k (regularSolution R' V k)
    (regularSolutionDeriv R' V k) (regularSolution_zero R' V k).1 (regularSolution_zero R' V k).2
    (fun t ht => (regularSolution_ode R' V (hR.trans hRR) hV k t
      ⟨ht.1, ht.2.trans hRR⟩).1.hasDerivWithinAt)
    (fun t ht => (regularSolution_ode R' V (hR.trans hRR) hV k t
      ⟨ht.1, ht.2.trans hRR⟩).2.hasDerivWithinAt) r hr
  exact ⟨h.1.symm, h.2.symm⟩

private lemma jed_gronwall_ne (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) (hk : k ≠ 0) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤
      r * Real.exp (|k.im| * r) * Real.exp (∫ s in (0 : ℝ)..r, s * ‖V s‖) := by
  set a := |k.im| with ha
  have hP : Continuous (clampedPotential R V) := jed_clamped_continuous hR hV
  have hφc : Continuous (regularSolution R V k) := jed_phi_continuous hR hV k
  let ψ : ℝ → ℝ := fun t => ‖regularSolution R V k t‖ * Real.exp (-(a * t))
  have hψc : Continuous ψ := by fun_prop
  let w : ℝ → ℝ := fun t => ‖clampedPotential R V t‖
  have hwc : Continuous w := by fun_prop
  let J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s * ψ s
  let Wf : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, s * w s
  have hφeq : ∀ t, ‖regularSolution R V k t‖ = ψ t * Real.exp (a * t) := by
    intro t
    simp only [ψ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hA : ∀ t ∈ Icc 0 R, ψ t ≤ t * (1 + J t) := by
    intro t ht
    have hvol := regularSolution_volterra R V hR hV k hk t ht
    have h1 : ‖sin (k * t) / k‖ ≤ t * Real.exp (a * t) := jed_norm_sin_div_le k hk ht.1
    have h2 : ‖∫ s in (0 : ℝ)..t, sin (k * ((t : ℂ) - (s : ℂ))) / k * V s *
        regularSolution R V k s‖ ≤ ∫ s in (0 : ℝ)..t, t * Real.exp (a * t) * (w s * ψ s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs => ?_) ?_
      · have hsI : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hsin := jed_norm_sin_div_le k hk (x := t - s) (by linarith [hs.2])
        push_cast at hsin
        rw [norm_mul, norm_mul]
        have hVs : ‖V s‖ = w s := by simp only [w, jed_clamped_eq hsI]
        rw [hVs, hφeq s]
        have hw0 : 0 ≤ w s := norm_nonneg _
        have hψ0 : 0 ≤ ψ s := by positivity
        calc ‖sin (k * ((t : ℂ) - (s : ℂ))) / k‖ * w s * (ψ s * Real.exp (a * s))
            ≤ ((t - s) * Real.exp (a * (t - s))) * w s * (ψ s * Real.exp (a * s)) := by
              gcongr
          _ ≤ (t * Real.exp (a * (t - s))) * w s * (ψ s * Real.exp (a * s)) := by
              gcongr; linarith [hs.1]
          _ = t * Real.exp (a * t) * (w s * ψ s) := by
              rw [show a * t = a * (t - s) + a * s by ring, Real.exp_add]; ring
      · exact (by fun_prop : Continuous fun s => t * Real.exp (a * t) * (w s * ψ s)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 : ‖regularSolution R V k t‖ ≤ t * Real.exp (a * t) + t * Real.exp (a * t) * J t := by
      rw [hvol]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [hφeq t] at h3
    have hpos := Real.exp_pos (a * t)
    have h4 : ψ t * Real.exp (a * t) ≤ t * (1 + J t) * Real.exp (a * t) := by linarith
    exact le_of_mul_le_mul_right h4 hpos
  have hJd : ∀ t, HasDerivAt J (w t * ψ t) t := fun t =>
    ((hwc.mul hψc).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hWd : ∀ t, HasDerivAt Wf (t * w t) t := fun t =>
    ((continuous_id.mul hwc).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hhd : ∀ t, HasDerivAt (fun t => (1 + J t) * Real.exp (-Wf t))
      ((w t * ψ t) * Real.exp (-Wf t) + (1 + J t) * (Real.exp (-Wf t) * (-(t * w t)))) t :=
    fun t => ((hJd t).const_add 1).mul ((hWd t).neg.exp)
  have hanti : AntitoneOn (fun t => (1 + J t) * Real.exp (-Wf t)) (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
      (fun t _ => (hhd t).continuousAt.continuousWithinAt) (fun t _ => (hhd t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hAt := hA t (Ioo_subset_Icc_self ht)
    have hw0 : 0 ≤ w t := norm_nonneg _
    have he := Real.exp_pos (-Wf t)
    have h5 : w t * ψ t ≤ w t * (t * (1 + J t)) := mul_le_mul_of_nonneg_left hAt hw0
    have h6 := mul_le_mul_of_nonneg_right h5 he.le
    nlinarith
  have hle := hanti ⟨le_rfl, hR⟩ hr hr.1
  simp only [J, Wf, intervalIntegral.integral_same, add_zero, neg_zero, Real.exp_zero,
    mul_one] at hle
  have hJle : 1 + J r ≤ Real.exp (Wf r) := by
    have h7 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (Wf r)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h7
  have hWeq : Wf r = ∫ s in (0 : ℝ)..r, s * ‖V s‖ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.1] at hs
    simp only [w, jed_clamped_eq (⟨hs.1, hs.2.trans hr.2⟩ : s ∈ Icc 0 R)]
  rw [← hWeq, hφeq r]
  have hψr : ψ r ≤ r * Real.exp (Wf r) :=
    (hA r hr).trans (mul_le_mul_of_nonneg_left hJle hr.1)
  calc ψ r * Real.exp (a * r) ≤ r * Real.exp (Wf r) * Real.exp (a * r) :=
        mul_le_mul_of_nonneg_right hψr (Real.exp_pos _).le
    _ = r * Real.exp (a * r) * Real.exp (Wf r) := by ring

/-- Gronwall bound for the regular solution:
`|φ(k, r)| ≤ r e^{|Im k| r} exp(∫₀ʳ s |V(s)| ds)` on `[0, R]`, for every complex `k`. -/
theorem regularSolution_norm_le_gronwall (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤
      r * Real.exp (|k.im| * r) * Real.exp (∫ s in (0 : ℝ)..r, s * ‖V s‖) := by
  by_cases hk : k = 0
  · subst hk
    have hcont : Continuous fun q : ℂ => regularSolution R V q r :=
      (regularSolution_differentiable R V hR hV r).1.continuous
    have hT1 : Tendsto (fun q : ℂ => ‖regularSolution R V q r‖) (𝓝[≠] 0)
        (𝓝 ‖regularSolution R V 0 r‖) :=
      (hcont.norm.tendsto 0).mono_left nhdsWithin_le_nhds
    have hc2 : Continuous fun q : ℂ =>
        r * Real.exp (|q.im| * r) * Real.exp (∫ s in (0 : ℝ)..r, s * ‖V s‖) := by fun_prop
    have hT2 := (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    exact le_of_tendsto_of_tendsto hT1 hT2
      (eventually_nhdsWithin_of_forall fun q hq => jed_gronwall_ne R V hR hV q hq r hr)
  · exact jed_gronwall_ne R V hR hV k hk r hr

private lemma jed_weight_le {V : ℝ → ℂ} {C μ : ℝ} (hμ : 0 < μ) (hV : ContinuousOn V (Ici 0))
    (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..r, s * ‖V s‖ ≤ C * (1 / μ + 1 / μ ^ 2) := by
  have hC0 : 0 ≤ C := by
    have h := hC 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have h1 : ∫ s in (0 : ℝ)..r, s * ‖V s‖ ≤
      ∫ s in (0 : ℝ)..r, C * ((1 + s) * Real.exp (-(μ * s))) := by
    refine intervalIntegral.integral_mono_on hr ?_ ?_ ?_
    · exact ContinuousOn.intervalIntegrable_of_Icc hr
        ((continuousOn_id.mul hV.norm).mono Icc_subset_Ici_self)
    · exact (by fun_prop : Continuous fun s : ℝ => C * ((1 + s) * Real.exp (-(μ * s)))).intervalIntegrable _ _
    · intro s hs
      have h := hC s hs.1
      calc s * ‖V s‖ ≤ (1 + s) * (C * Real.exp (-(μ * s))) :=
            mul_le_mul (by linarith) h (norm_nonneg _) (by linarith [hs.1])
        _ = C * ((1 + s) * Real.exp (-(μ * s))) := by ring
  rw [intervalIntegral.integral_const_mul, jed_integral_tail hμ, jed_tail_zero] at h1
  have h2 := jed_tail_nonneg hμ hr
  nlinarith

/-- For a potential with `|V(r)| ≤ C e^{-μ r}` on `[0, ∞)`, the regular solution of every
cut-off obeys `|φ(k, r)| ≤ r e^{|Im k| r} e^{C(1/μ + 1/μ²)}`, uniformly in the cut-off. -/
theorem regularSolution_norm_le_exp_decay (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (R : ℝ) (hR : 0 ≤ R) (k : ℂ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤
      r * Real.exp (|k.im| * r) * Real.exp (C * (1 / μ + 1 / μ ^ 2)) := by
  refine (regularSolution_norm_le_gronwall R V hR (hV.mono Icc_subset_Ici_self) k r hr).trans ?_
  have := jed_weight_le hμ hV hC hr.1
  have h0 : 0 ≤ r * Real.exp (|k.im| * r) := mul_nonneg hr.1 (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) h0

/-- Cauchy estimate for the cut-off Jost functions of a potential with `|V(r)| ≤ C e^{-μ r}`:
for `|Im k| - Im k + ν ≤ μ` (that is `ν ≤ μ` and `Im k ≥ -(μ - ν)/2`) and `0 ≤ R ≤ R'`,
`|F_{R'}(k) - F_R(k)| ≤ C e^{C(1/μ + 1/μ²)} e^{-νR}((1 + R)/ν + 1/ν²)`. -/
theorem jostFunction_sub_norm_le_exp_decay (V : ℝ → ℂ) (C μ ν : ℝ) (hμ : 0 < μ) (hν : 0 < ν)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (k : ℂ) (hk : |k.im| - k.im + ν ≤ μ) {R R' : ℝ} (hR : 0 ≤ R) (hRR : R ≤ R') :
    ‖jostFunction R' V k - jostFunction R V k‖ ≤
      C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) *
        (Real.exp (-(ν * R)) * ((1 + R) / ν + 1 / ν ^ 2)) := by
  have hC0 : 0 ≤ C := by
    have h := hC 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hK0 : 0 ≤ C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) := mul_nonneg hC0 (Real.exp_pos _).le
  have hR' : 0 ≤ R' := hR.trans hRR
  have hVR' : ContinuousOn V (Icc 0 R') := hV.mono Icc_subset_Ici_self
  have hVR : ContinuousOn V (Icc 0 R) := hV.mono Icc_subset_Ici_self
  let g : ℝ → ℂ := fun s => exp (I * k * s) * V s * regularSolution R' V k s
  have hgc : ContinuousOn g (Icc 0 R') := by
    have h1 : Continuous (regularSolution R' V k) := jed_phi_continuous hR' hVR' k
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
  have hdiff : jostFunction R' V k - jostFunction R V k = -∫ s in R..R', g s := by
    rw [hF', hF, hcongr]
    change -1 - (∫ s in (0 : ℝ)..R', g s) - (-1 - ∫ s in (0 : ℝ)..R, g s) = _
    rw [← hsplit]; ring
  rw [hdiff, norm_neg]
  have hbound : ∀ s ∈ Ioc R R', ‖g s‖ ≤
      C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) * ((1 + s) * Real.exp (-(ν * s))) := by
    intro s hs
    have hs0 : 0 ≤ s := hR.trans hs.1.le
    have hφ := regularSolution_norm_le_exp_decay V C μ hμ hV hC R' hR' k s ⟨hs0, hs.2⟩
    have hVs := hC s hs0
    simp only [g, norm_mul, Complex.norm_exp]
    have hre : (I * k * (s : ℂ)).re = -(k.im * s) := by simp
    rw [hre]
    have hexp : Real.exp ((|k.im| - k.im - μ) * s) ≤ Real.exp (-(ν * s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-(k.im * s)) * ‖V s‖ * ‖regularSolution R' V k s‖
        ≤ Real.exp (-(k.im * s)) * (C * Real.exp (-(μ * s))) *
            (s * Real.exp (|k.im| * s) * Real.exp (C * (1 / μ + 1 / μ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hVs (Real.exp_pos _).le) hφ (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg hC0 (Real.exp_pos _).le))
      _ = C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) * (s * Real.exp ((|k.im| - k.im - μ) * s)) := by
          rw [show (|k.im| - k.im - μ) * s = -(k.im * s) + -(μ * s) + |k.im| * s by ring,
            Real.exp_add, Real.exp_add]; ring
      _ ≤ C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) * ((1 + s) * Real.exp (-(ν * s))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith)) hK0
  refine (intervalIntegral.norm_integral_le_of_norm_le hRR
    (Eventually.of_forall fun s hs => hbound s hs)
    ((by fun_prop : Continuous fun s : ℝ => C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) *
      ((1 + s) * Real.exp (-(ν * s)))).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul, jed_integral_tail hν]
  have h1 := jed_tail_nonneg hν hR'
  have h2 : jedTail ν R - jedTail ν R' ≤ jedTail ν R := by linarith
  exact mul_le_mul_of_nonneg_left h2 hK0

/-- Convergence of the cut-off Jost functions, with an explicit rate: for `|Im k| - Im k + ν ≤ μ`,
`F_R(k) → F(k)` as `R → ∞`, and `|F(k) - F_R(k)| ≤ C e^{C(1/μ+1/μ²)} e^{-νR}((1+R)/ν + 1/ν²)`. -/
theorem jostFunctionInf_tendsto (V : ℝ → ℂ) (C μ ν : ℝ) (hμ : 0 < μ) (hν : 0 < ν)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (k : ℂ) (hk : |k.im| - k.im + ν ≤ μ) :
    Tendsto (fun R : ℝ => jostFunction R V k) atTop (𝓝 (jostFunctionInf V k)) ∧
      ∀ R, 0 ≤ R → ‖jostFunctionInf V k - jostFunction R V k‖ ≤
        C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) *
          (Real.exp (-(ν * R)) * ((1 + R) / ν + 1 / ν ^ 2)) := by
  set K := C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) with hK
  have htail : ∀ R R' : ℝ, 0 ≤ R → R ≤ R' →
      ‖jostFunction R' V k - jostFunction R V k‖ ≤ K * jedTail ν R := fun R R' hR hRR =>
    jostFunction_sub_norm_le_exp_decay V C μ ν hμ hν hV hC k hk hR hRR
  have htend : Tendsto (fun R => K * jedTail ν R) atTop (𝓝 0) := by
    have h := (jed_tail_tendsto hν).const_mul K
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

private lemma jed_strip_mem {μ : ℝ} (hμ : 0 < μ) {k : ℂ} (hk : -(μ / 2) < k.im) :
    |k.im| - k.im < μ := by
  rcases abs_cases k.im with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> linarith

/-- The cut-off Jost functions converge locally uniformly on the strip `Im k > -μ/2`. -/
theorem jostFunctionInf_tendstoLocallyUniformlyOn (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    TendstoLocallyUniformlyOn (fun R : ℝ => jostFunction R V) (jostFunctionInf V) atTop
      {k : ℂ | -(μ / 2) < k.im} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  have hx' := jed_strip_mem hμ (show -(μ / 2) < x.im from hx)
  set ν := (μ - (|x.im| - x.im)) / 2 with hνdef
  have hν : 0 < ν := by rw [hνdef]; linarith
  have hcont : Continuous fun k : ℂ => |k.im| - k.im + ν := by fun_prop
  refine ⟨{k : ℂ | |k.im| - k.im + ν < μ}, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt hcont continuous_const).mem_nhds (by show |x.im| - x.im + ν < μ; linarith)), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun R => C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) * jedTail ν R) atTop
      (𝓝 0) := by
    have h := (jed_tail_tendsto hν).const_mul (C * Real.exp (C * (1 / μ + 1 / μ ^ 2)))
    rwa [mul_zero] at h
  filter_upwards [htend.eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with R hR hR0 k hk
  have hk' : |k.im| - k.im + ν < μ := hk
  have hR' : C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) * jedTail ν R < ε := hR
  rw [dist_eq_norm]
  have hb : ‖jostFunctionInf V k - jostFunction R V k‖ ≤
      C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) * jedTail ν R :=
    (jostFunctionInf_tendsto V C μ ν hμ hν hV hC k hk'.le).2 R hR0
  exact hb.trans_lt hR'

/-- **Analyticity strip.** For a potential continuous on `[0, ∞)` with `|V(r)| ≤ C e^{-μ r}`, the
Jost function is holomorphic (hence analytic) on the strip `Im k > -μ/2`. -/
theorem jostFunctionInf_analyticOnNhd (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    DifferentiableOn ℂ (jostFunctionInf V) {k : ℂ | -(μ / 2) < k.im} ∧
      AnalyticOnNhd ℂ (jostFunctionInf V) {k : ℂ | -(μ / 2) < k.im} := by
  have hU : IsOpen {k : ℂ | -(μ / 2) < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (jostFunctionInf V) {k : ℂ | -(μ / 2) < k.im} :=
    (jostFunctionInf_tendstoLocallyUniformlyOn V C μ hμ hV hC).differentiableOn
      (eventually_atTop.mpr ⟨0, fun R hR =>
        (jostFunction_differentiable R V hR (hV.mono Icc_subset_Ici_self)).differentiableOn⟩) hU
  exact ⟨hd, hd.analyticOnNhd hU⟩

/-- The Jost function is continuous on the closed upper half-plane, real axis included. -/
theorem jostFunctionInf_continuousOn (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    ContinuousOn (jostFunctionInf V) {k : ℂ | 0 ≤ k.im} :=
  (jostFunctionInf_analyticOnNhd V C μ hμ hV hC).1.continuousOn.mono fun k hk => by
    show -(μ / 2) < k.im
    have : (0 : ℝ) ≤ k.im := hk
    linarith

/-- High-energy limit: `F(k) → -1` as `|k| → ∞` in the closed upper half-plane. -/
theorem jostFunctionInf_tendsto_neg_one (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    Tendsto (jostFunctionInf V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto (fun R => C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) * jedTail μ R) atTop
      (𝓝 0) := by
    have h := (jed_tail_tendsto hμ).const_mul (C * Real.exp (C * (1 / μ + 1 / μ ^ 2)))
    rwa [mul_zero] at h
  obtain ⟨R, hRb, hR0⟩ := ((htend.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 0)).exists
  have hEv := (jostFunction_tendsto_neg_one R V hR0 (hV.mono Icc_subset_Ici_self))
    (Metric.ball_mem_nhds (-1) (half_pos hε))
  filter_upwards [hEv, mem_inf_of_right (mem_principal_self _)] with k hk hkim
  have hkim' : (0 : ℝ) ≤ k.im := hkim
  have hb : ‖jostFunctionInf V k - jostFunction R V k‖ ≤
      C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) * jedTail μ R :=
    (jostFunctionInf_tendsto V C μ μ hμ hμ hV hC k
      (by rw [abs_of_nonneg hkim']; linarith)).2 R hR0
  have hk' : dist (jostFunction R V k) (-1) < ε / 2 := hk
  rw [dist_eq_norm] at hk' ⊢
  calc ‖jostFunctionInf V k - -1‖
      ≤ ‖jostFunctionInf V k - jostFunction R V k‖ + ‖jostFunction R V k - -1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hb.trans hRb.le) hk'
    _ = ε := add_halves ε

/-- Reflection symmetry for a real potential: `F(-k̄) = conj F(k)` on the strip `Im k > -μ/2`. -/
theorem jostFunctionInf_conj (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℂ) (hk : -(μ / 2) < k.im) :
    jostFunctionInf V (-conj k) = conj (jostFunctionInf V k) := by
  have hk' := jed_strip_mem hμ hk
  set ν := (μ - (|k.im| - k.im)) / 2 with hνdef
  have hν : 0 < ν := by rw [hνdef]; linarith
  have hkν : |k.im| - k.im + ν ≤ μ := by rw [hνdef]; linarith
  have him : (-conj k).im = k.im := by simp
  have h1 := (jostFunctionInf_tendsto V C μ ν hμ hν hV hC (-conj k) (by rw [him]; exact hkν)).1
  have h2 := ((jostFunctionInf_tendsto V C μ ν hμ hν hV hC k hkν).1).conj
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact (jostFunction_conj R V hR (hV.mono Icc_subset_Ici_self)
    (fun r hr => hReal r hr.1) k).symm

/-- Energy lower bound on the real axis for a real potential on `[0, R]`: for real `k ≠ 0`,
`|F_R(k)|² = k² φ(R)² + φ'(R)² ≥ exp(-(∫₀ᴿ |V|)/|k|)`. -/
theorem jostFunction_norm_sq_ge (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℝ) (hk : k ≠ 0) :
    Real.exp (-((∫ s in (0 : ℝ)..R, ‖V s‖) / |k|)) ≤ ‖jostFunction R V k‖ ^ 2 := by
  have hm : 0 < |k| := abs_pos.mpr hk
  have hP : Continuous (clampedPotential R V) := jed_clamped_continuous hR hV
  have hPim : ∀ s, (clampedPotential R V s).im = 0 := fun s =>
    hReal _ (clampedPotential_arg_mem hR s)
  have hconjk : conj (k : ℂ) = k := Complex.conj_ofReal k
  have hφim : ∀ r, (regularSolution R V k r).im = 0 ∧ (regularSolutionDeriv R V k r).im = 0 := by
    intro r
    obtain ⟨h1, h2⟩ := regularSolution_conj R V hR hV hReal k r
    rw [hconjk] at h1 h2
    exact ⟨Complex.conj_eq_iff_im.mp h1.symm, Complex.conj_eq_iff_im.mp h2.symm⟩
  let u : ℝ → ℝ := fun r => (regularSolution R V k r).re
  let u' : ℝ → ℝ := fun r => (regularSolutionDeriv R V k r).re
  let p : ℝ → ℝ := fun r => (clampedPotential R V r).re
  have hu : ∀ r, HasDerivAt u (u' r) r := fun r =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (regularSolution_hasDerivAt R V hR hV k r).1
  have hu' : ∀ r, HasDerivAt u' ((p r - k ^ 2) * u r) r := by
    intro r
    have h2 : HasDerivAt u'
        ((clampedPotential R V r - (k : ℂ) ^ 2) * regularSolution R V k r).re r :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (regularSolution_hasDerivAt R V hR hV k r).2
    refine h2.congr_deriv ?_
    simp only [ Complex.mul_re, Complex.sub_re, Complex.sub_im,
      (hφim r).1, hPim r, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, p, u]
    ring
  let E : ℝ → ℝ := fun r => k ^ 2 * u r ^ 2 + u' r ^ 2
  let A : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, ‖clampedPotential R V s‖ / |k|
  have hAd : ∀ r, HasDerivAt A (‖clampedPotential R V r‖ / |k|) r := fun r =>
    ((hP.norm.div_const _).integral_hasStrictDerivAt 0 r).hasDerivAt
  have hEd : ∀ r, HasDerivAt E
      (k ^ 2 * (2 * u r * u' r) + 2 * u' r * ((p r - k ^ 2) * u r)) r := by
    intro r
    have h := (((hu r).pow 2).const_mul (k ^ 2)).add ((hu' r).pow 2)
    refine h.congr_deriv ?_
    norm_num
  have hhd : ∀ r, HasDerivAt (fun r => E r * Real.exp (A r))
      ((k ^ 2 * (2 * u r * u' r) + 2 * u' r * ((p r - k ^ 2) * u r)) * Real.exp (A r) +
        E r * (Real.exp (A r) * (‖clampedPotential R V r‖ / |k|))) r :=
    fun r => (hEd r).mul (hAd r).exp
  have hmono : MonotoneOn (fun r => E r * Real.exp (A r)) (Icc 0 R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
      (fun t _ => (hhd t).continuousAt.continuousWithinAt)
      (fun t _ => (hhd t).hasDerivWithinAt) ?_
    intro t _
    have he := Real.exp_pos (A t)
    have hpq : |p t| ≤ ‖clampedPotential R V t‖ := Complex.abs_re_le_norm _
    set q := ‖clampedPotential R V t‖ with hq
    have key : 0 ≤ 2 * p t * (|k| * u t) * u' t + q * ((|k| * u t) ^ 2 + u' t ^ 2) := by
      have h1 : 0 ≤ (q + p t) * (|k| * u t + u' t) ^ 2 :=
        mul_nonneg (by linarith [neg_abs_le (p t)]) (sq_nonneg _)
      have h2 : 0 ≤ (q - p t) * (|k| * u t - u' t) ^ 2 :=
        mul_nonneg (by linarith [le_abs_self (p t)]) (sq_nonneg _)
      nlinarith
    have hk2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
    have hm' : |k| ≠ 0 := hm.ne'
    have hD : (k ^ 2 * (2 * u t * u' t) + 2 * u' t * ((p t - k ^ 2) * u t)) * Real.exp (A t) +
        E t * (Real.exp (A t) * (q / |k|)) = Real.exp (A t) / |k| *
          (2 * p t * (|k| * u t) * u' t + q * ((|k| * u t) ^ 2 + u' t ^ 2)) := by
      simp only [E]
      rw [hk2]
      field_simp
      ring
    rw [hD]
    exact mul_nonneg (div_nonneg he.le hm.le) key
  have h0 := regularSolution_zero R V (k : ℂ)
  have hu0 : u 0 = 0 := by simp [u, h0.1]
  have hu'0 : u' 0 = 1 := by simp [u', h0.2]
  have hE0 : E 0 = 1 := by simp only [E, hu0, hu'0]; norm_num
  have hA0 : A 0 = 0 := by simp only [A, intervalIntegral.integral_same]
  have hle : E 0 * Real.exp (A 0) ≤ E R * Real.exp (A R) := hmono ⟨le_rfl, hR⟩ ⟨hR, le_rfl⟩ hR
  rw [hE0, hA0, Real.exp_zero, mul_one] at hle
  have hlow : Real.exp (-A R) ≤ E R := by
    have h := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-A R)).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
  have hAR : A R = (∫ s in (0 : ℝ)..R, ‖V s‖) / |k| := by
    simp only [A]
    rw [intervalIntegral.integral_div]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hR] at hs
    simp only [jed_clamped_eq hs]
  have hFsq : ‖jostFunction R V k‖ ^ 2 = E R := by
    rw [jostFunction_eq_edge, norm_mul, Complex.norm_exp]
    have hre : (I * (k : ℂ) * (R : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
    have e1 : regularSolution R V k R = (u R : ℂ) :=
      Complex.ext (by simp [u]) (by simp [(hφim R).1])
    have e2 : regularSolutionDeriv R V k R = (u' R : ℂ) :=
      Complex.ext (by simp [u']) (by simp [(hφim R).2])
    rw [e1, e2, Complex.sq_norm, Complex.normSq_apply]
    simp only [E, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hFsq, ← hAR]
  exact hlow

private lemma jed_mass_le {V : ℝ → ℂ} {C μ : ℝ} (hμ : 0 < μ) (hV : ContinuousOn V (Ici 0))
    (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..r, ‖V s‖ ≤ C * (1 / μ + 1 / μ ^ 2) := by
  have hC0 : 0 ≤ C := by
    have h := hC 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have h1 : ∫ s in (0 : ℝ)..r, ‖V s‖ ≤
      ∫ s in (0 : ℝ)..r, C * ((1 + s) * Real.exp (-(μ * s))) := by
    refine intervalIntegral.integral_mono_on hr ?_ ?_ ?_
    · exact ContinuousOn.intervalIntegrable_of_Icc hr (hV.norm.mono Icc_subset_Ici_self)
    · exact (by fun_prop : Continuous fun s : ℝ => C * ((1 + s) * Real.exp (-(μ * s)))).intervalIntegrable _ _
    · intro s hs
      have h := hC s hs.1
      have he := (Real.exp_pos (-(μ * s))).le
      have : C * Real.exp (-(μ * s)) ≤ C * ((1 + s) * Real.exp (-(μ * s))) := by
        nlinarith [mul_nonneg hC0 he, hs.1]
      linarith
  rw [intervalIntegral.integral_const_mul, jed_integral_tail hμ, jed_tail_zero] at h1
  have h2 := jed_tail_nonneg hμ hr
  nlinarith

/-- **No real zeros.** For a real potential continuous on `[0, ∞)` with `|V(r)| ≤ C e^{-μ r}`,
`|F(k)|² ≥ exp(-C(1/μ + 1/μ²)/|k|)` for every real `k ≠ 0`; in particular `F(k) ≠ 0`. -/
theorem jostFunctionInf_ne_zero_of_real (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℝ) (hk : k ≠ 0) :
    Real.exp (-(C * (1 / μ + 1 / μ ^ 2) / |k|)) ≤ ‖jostFunctionInf V k‖ ^ 2 ∧
      jostFunctionInf V k ≠ 0 := by
  have hm : 0 < |k| := abs_pos.mpr hk
  have hlim := (jostFunctionInf_tendsto V C μ μ hμ hμ hV hC k (by simp)).1
  have hb : Real.exp (-(C * (1 / μ + 1 / μ ^ 2) / |k|)) ≤ ‖jostFunctionInf V k‖ ^ 2 := by
    refine ge_of_tendsto ((hlim.norm).pow 2) (eventually_atTop.mpr ⟨0, fun R hR => ?_⟩)
    refine le_trans ?_ (jostFunction_norm_sq_ge R V hR (hV.mono Icc_subset_Ici_self)
      (fun r hr => hReal r hr.1) k hk)
    exact Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_right (jed_mass_le hμ hV hC hR) hm.le))
  refine ⟨hb, fun h0 => ?_⟩
  rw [h0, norm_zero] at hb
  have := Real.exp_pos (-(C * (1 / μ + 1 / μ ^ 2) / |k|))
  have h2 : (0 : ℝ) ^ 2 = 0 := by norm_num
  linarith

end Coelestis.AdvancedQuantum
