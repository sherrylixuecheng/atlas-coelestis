import Mathlib

/-!
# QA-07 · Levinson count with a threshold zero of any order (partial waves `ℓ ≥ 1`)

**Theory.** Levinson's theorem for the `ℓ`-th partial wave of a real short-range potential reads
`δ_ℓ(0) - δ_ℓ(∞) = π (N_ℓ + ½·[zero-energy half-bound state])`, where the half-bound-state term
can occur only for `ℓ = 0`; for `ℓ ≥ 1` a zero-energy solution is normalisable and counts as a
bound state (Poliatzky, arXiv:hep-th/9304008, §4.1, Eqs. (69)–(72)). In terms of the Jost
function `F_ℓ(k)`, the whole difference is a winding count of `F_ℓ` along the real axis, and the
threshold enters only through the **order of the zero of `F_ℓ` at `k = 0`**: order `1` for an
s-wave half-bound state, order `2` for a zero-energy bound state with `ℓ ≥ 1`, order `0` without a
zero-energy solution. This module proves the counting step for an arbitrary threshold order.

**Setting and assumptions** (all explicit hypotheses of `levinson_count_threshold_order`).
`F = k^m G` with `G` entire and `G(0) ≠ 0` (zero of exact order `m` at threshold);
reflection symmetry `F(-k) = conj F(k)` on the real axis (real potential);
`F → -1` as `|k| → ∞` in the closed upper half-plane (the normalisation of the free Jost
function used in QA-43/QA-07); finitely many zeros in the open upper half-plane, all simple;
no zero on the positive real axis.

**Conclusion.** For every continuous argument `θ` of `F` on `(0, ∞)`, `θ` has limits at `0+` and
`+∞`, and `θ(∞) - θ(0+) = π (N + m/2)` with `N` the number of zeros in the open upper half-plane.
With the phase shift `δ = -θ` (up to an additive constant), `δ(0) - δ(∞) = π (N + m/2)`.
`levinson_count_even_threshold` specialises to `m ∈ {0, 2}`, the `ℓ ≥ 1` case: then
`θ(∞) - θ(0+) = π · #{zeros in the closed upper half-plane}`, i.e. a zero-energy state counts
as one bound state and there is no half-integer term.

**Proof sketch.** `P(k) = G(k) (k + i)^m` is entire, satisfies the same symmetry (the identity
extends to `k = 0` by continuity), tends to `-1`, has the same zeros as `F` in the open upper
half-plane, all simple, and `P(0) ≠ 0`. The winding count without threshold zero (the argument of
`JostLevinson`, reproduced here because its lemmas are private there) applies to `P` with the
continuous argument `θ + m · arg(k + i)`. Since `arg(k + i)` runs from `π/2` to `0`, this adds
`m π/2`.

**Not covered.** The construction of the `ℓ ≥ 1` Jost function itself for a compactly supported
potential and the proof that it has the listed properties (entire, high-energy limit, simple
bound-state zeros, threshold zero of order `0` or `2`). These are the remaining QA-07 work for
higher partial waves. Potentials without compact support; complex potentials.

Catalogue: partial QA-07 (proposed QA-07.6, QA-07.7). Written by Claude Opus 5.5 medium; the
private winding-count lemmas are copied from `AdvancedQuantum.JostLevinson` (same writer).
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum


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

/-- **Winding count.** An entire `F` with the reflection symmetry `F(-k) = conj F(k)` on the real
axis, the limit `-1` at infinity in the closed upper half-plane, finitely many zeros there, all
simple, and no zero on the positive real axis: any continuous argument `θ` of `F` on `(0, ∞)` has
limits at `0+` and at `∞`, and `θ(∞) - θ(0+) = π (N + ε/2)`, where `N` counts the zeros in the
open upper half-plane and `ε = 1` when `F(0) = 0`. -/
private lemma winding_count (F : ℂ → ℂ) (hF : Differentiable ℂ F)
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
  have hFc : Continuous F := hF.continuous
  have hQec : ∀ z, Continuous (Qe z) := fun z =>
    continuous_finsetProd _ fun w _ => continuous_id.sub continuous_const
  have hQc : Continuous Q := continuous_finsetProd _ fun w _ => continuous_id.sub continuous_const
  have hPc : Continuous fun x : ℂ => (x + I) ^ m := (continuous_id.add continuous_const).pow m
  -- `H` is continuous everywhere.
  have hHcont : ∀ k, ContinuousAt H k := by
    intro k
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
      have hd := hasDerivAt_iff_tendsto_slope.mp (hF k).hasDerivAt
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
        ((hFc.continuousAt.neg.mul hPc.continuousAt).div hQc.continuousAt (hQne k hk)) hEq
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
    (fun k _ => (hHcont k).continuousWithinAt) hHne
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
      (hHcont k).continuousWithinAt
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



/-! ### Threshold zero of arbitrary order -/

/-- Zeros in the closed upper half-plane are `0` or lie in the open upper half-plane. -/
private lemma pwl_zero_cases (F : ℂ → ℂ) (hsym : ∀ k : ℝ, F (-(k : ℂ)) = conj (F k))
    (hreal : ∀ k : ℝ, 0 < k → F k ≠ 0) (k : ℂ) (hk : 0 ≤ k.im) (hF : F k = 0) :
    k = 0 ∨ 0 < k.im := by
  rcases hk.lt_or_eq with h | h
  · exact Or.inr h
  · left
    have hw' : k = (k.re : ℂ) := Complex.ext (by simp) (by simp [← h])
    rcases lt_trichotomy k.re 0 with hr | hr | hr
    · exfalso
      have h1 := hsym (-k.re)
      have h2 : -(((-k.re : ℝ)) : ℂ) = k := Complex.ext (by simp) (by simp [← h])
      rw [h2, hF] at h1
      exact hreal (-k.re) (by linarith) (by simpa using h1.symm)
    · rw [hw', hr]; simp
    · rw [hw'] at hF
      exact absurd hF (hreal _ hr)

/-- **Levinson count with a threshold zero of order `m`.** Let `F = k^m G` with `G` entire and
`G(0) ≠ 0`, `F(-k) = conj F(k)` on the real axis, `F → -1` at infinity in the closed upper
half-plane, finitely many zeros in the open upper half-plane, all simple, and no zero on the
positive real axis. Then any continuous argument `θ` of `F` on `(0, ∞)` has limits at `0+` and
`+∞`, and `θ(∞) - θ(0+) = π (N + m/2)`, `N` the number of zeros in the open upper half-plane. -/
theorem levinson_count_threshold_order (F G : ℂ → ℂ) (m : ℕ) (hG : Differentiable ℂ G)
    (hFG : ∀ k, F k = k ^ m * G k) (hG0 : G 0 ≠ 0)
    (hsym : ∀ k : ℝ, F (-(k : ℂ)) = conj (F k))
    (hlim : Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 < k.im ∧ F k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → F k = 0 → deriv F k ≠ 0)
    (hreal : ∀ k : ℝ, 0 < k → F k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → F k = ‖F k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ F k = 0} : ℝ) + m / 2) := by
  classical
  let P : ℂ → ℂ := fun k => G k * (k + I) ^ m
  have hIne : ∀ k : ℂ, 0 ≤ k.im → k + I ≠ 0 := fun k hk h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hPd : Differentiable ℂ P := hG.mul ((differentiable_id.add (differentiable_const I)).pow m)
  have hFeq : F = fun k => k ^ m * G k := funext hFG
  -- Zeros of `P` in the closed upper half-plane.
  have hPzero : ∀ k : ℂ, 0 ≤ k.im → P k = 0 → 0 < k.im ∧ F k = 0 ∧ G k = 0 := by
    intro k hk hPk
    have hGk : G k = 0 := by
      rcases mul_eq_zero.mp hPk with h | h
      · exact h
      · exact absurd ((pow_eq_zero_iff' ).mp h).1 (hIne k hk)
    have hFk : F k = 0 := by rw [hFG, hGk, mul_zero]
    refine ⟨?_, hFk, hGk⟩
    rcases pwl_zero_cases F hsym hreal k hk hFk with h | h
    · exact absurd (h ▸ hGk) hG0
    · exact h
  -- Reflection symmetry of `P`.
  have hPsym0 : ∀ x : ℝ, x ≠ 0 → P (-(x : ℂ)) = conj (P x) := by
    intro x hx
    have hx' : (x : ℂ) ^ m ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hx)
    have h1 := hsym x
    rw [hFG, hFG, map_mul, map_pow, conj_ofReal] at h1
    have h3 : (x : ℂ) ^ m * ((-1) ^ m * G (-(x : ℂ))) = (x : ℂ) ^ m * conj (G x) := by
      rw [← h1, neg_pow]
      ring
    have h4 := mul_left_cancel₀ hx' h3
    have hsq : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    have h2 : G (-(x : ℂ)) = (-1) ^ m * conj (G x) := by
      rw [← h4]
      linear_combination (-(G (-(x : ℂ)))) * hsq
    have e : (-(x : ℂ) + I) ^ m = (-1) ^ m * (conj ((x : ℂ) + I)) ^ m := by
      rw [← mul_pow]
      congr 1
      rw [map_add, conj_ofReal, conj_I]
      ring
    show G (-(x : ℂ)) * (-(x : ℂ) + I) ^ m = conj (G x * ((x : ℂ) + I) ^ m)
    rw [h2, e, map_mul, map_pow]
    linear_combination (conj (G x) * conj ((x : ℂ) + I) ^ m) * hsq
  have hPsym : ∀ x : ℝ, P (-(x : ℂ)) = conj (P x) := by
    have hc1 : Continuous fun x : ℝ => P (-(x : ℂ)) :=
      hPd.continuous.comp continuous_ofReal.neg
    have hc2 : Continuous fun x : ℝ => conj (P x) :=
      Complex.continuous_conj.comp (hPd.continuous.comp continuous_ofReal)
    have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc1 hc2
      (fun x hx => hPsym0 x hx)
    exact fun x => congrFun this x
  -- Limit at infinity.
  set l := Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im} with hl
  have hne0 : ∀ᶠ k in l, k ≠ 0 :=
    mem_inf_of_left ((tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono
      fun k hk => norm_pos_iff.mp hk)
  have hratio : Tendsto (fun k : ℂ => ((k + I) / k) ^ m) l (𝓝 1) := by
    have hinv : Tendsto (fun k : ℂ => k⁻¹) l (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have h1 : Tendsto (fun k : ℂ => (1 + I * k⁻¹) ^ m) l (𝓝 1) := by
      have := ((hinv.const_mul I).const_add 1).pow m
      simpa using this
    refine h1.congr' ?_
    filter_upwards [hne0] with k hk
    rw [add_div, div_self hk, div_eq_mul_inv]
  have hPlim : Tendsto P l (𝓝 (-1)) := by
    have := hlim.mul hratio
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hne0] with k hk
    have hkm : k ^ m ≠ 0 := pow_ne_zero _ hk
    show F k * ((k + I) / k) ^ m = G k * (k + I) ^ m
    rw [hFG k, div_pow, div_eq_mul_inv]
    linear_combination (G k * (k + I) ^ m) * mul_inv_cancel₀ hkm
  -- Finiteness and simplicity of the zeros of `P`.
  have hPfin : Set.Finite {k : ℂ | 0 ≤ k.im ∧ P k = 0} :=
    hfin.subset fun k hk => by
      obtain ⟨h1, h2, -⟩ := hPzero k hk.1 hk.2
      exact ⟨h1, h2⟩
  have hPsimple : ∀ k : ℂ, 0 ≤ k.im → P k = 0 → deriv P k ≠ 0 := by
    intro k hk hPk
    obtain ⟨hpos, hFk, hGk⟩ := hPzero k hk hPk
    have hdpow : HasDerivAt (fun x : ℂ => (x + I) ^ m) (↑m * (k + I) ^ (m - 1) * 1) k :=
      ((hasDerivAt_id' k).add_const I).fun_pow m
    have hdP : HasDerivAt P (deriv G k * (k + I) ^ m + G k * (↑m * (k + I) ^ (m - 1) * 1)) k :=
      (hG k).hasDerivAt.mul hdpow
    have hdF : HasDerivAt F (↑m * k ^ (m - 1) * G k + k ^ m * deriv G k) k := by
      rw [hFeq]
      exact (hasDerivAt_pow m k).mul (hG k).hasDerivAt
    rw [hdP.deriv, hGk, zero_mul, add_zero]
    have hF' := hsimple k hpos hFk
    rw [hdF.deriv, hGk, mul_zero, zero_add] at hF'
    exact mul_ne_zero (right_ne_zero_of_mul hF') (pow_ne_zero _ (hIne k hk))
  have hPreal : ∀ x : ℝ, 0 < x → P x ≠ 0 := fun x _ h => by
    have := (hPzero x (by simp) h).1
    simp at this
  -- The continuous argument of `P`.
  have hIs : ∀ x : ℝ, (x : ℂ) + I ∈ slitPlane := fun x => by simp [mem_slitPlane_iff]
  have hargc : Continuous fun x : ℝ => arg ((x : ℂ) + I) :=
    continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_arg (hIs x)).comp (f := fun x : ℝ => (x : ℂ) + I) (by fun_prop)
  let ϑ : ℝ → ℝ := fun x => θ x + m * arg ((x : ℂ) + I)
  have hϑc : ContinuousOn ϑ (Ioi 0) := hθc.add (continuous_const.mul hargc).continuousOn
  have hϑ : ∀ x : ℝ, 0 < x → P x = ‖P x‖ * exp (ϑ x * I) := by
    intro x hx
    have hxm : (x : ℂ) ^ m ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hx.ne')
    have hxpos : (0 : ℝ) < x ^ m := pow_pos hx m
    have hPx : P x = ((‖F x‖ * ‖(x : ℂ) + I‖ ^ m / x ^ m : ℝ) : ℂ) * exp (ϑ x * I) := by
      apply mul_right_cancel₀ hxm
      have h1 : P x * (x : ℂ) ^ m = F x * ((x : ℂ) + I) ^ m := by
        show G x * ((x : ℂ) + I) ^ m * (x : ℂ) ^ m = F x * ((x : ℂ) + I) ^ m
        rw [hFG]
        ring
      have h3 : exp ((ϑ x : ℂ) * I) = exp (θ x * I) * exp (arg ((x : ℂ) + I) * I) ^ m := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 1
        simp only [ϑ]
        push_cast
        ring
      rw [h1, h3]
      conv_lhs => rw [hθ x hx, ← norm_mul_exp_arg_mul_I ((x : ℂ) + I)]
      push_cast
      field_simp
      ring
    have hρ : (0 : ℝ) ≤ ‖F x‖ * ‖(x : ℂ) + I‖ ^ m / x ^ m := by positivity
    have hnorm : ‖P x‖ = ‖F x‖ * ‖(x : ℂ) + I‖ ^ m / x ^ m := by
      rw [hPx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hρ]
    rw [hnorm]
    exact hPx
  obtain ⟨t₀, t₁, ht₀, ht₁, hdiff⟩ :=
    winding_count P hPd hPsym hPlim hPfin hPsimple hPreal ϑ hϑc hϑ
  have hP0 : P 0 ≠ 0 := mul_ne_zero hG0 (pow_ne_zero _ (by simp))
  have hset : {k : ℂ | 0 < k.im ∧ P k = 0} = {k : ℂ | 0 < k.im ∧ F k = 0} := by
    ext k
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h, hPk⟩
      exact ⟨h, (hPzero k h.le hPk).2.1⟩
    · rintro ⟨h, hFk⟩
      refine ⟨h, ?_⟩
      have hk0 : k ^ m ≠ 0 := pow_ne_zero _ fun h0 => by rw [h0] at h; simp at h
      rw [hFG] at hFk
      show G k * (k + I) ^ m = 0
      rw [(mul_eq_zero.mp hFk).resolve_left hk0, zero_mul]
  rw [if_neg hP0, hset] at hdiff
  have ha0 : Tendsto (fun x : ℝ => arg ((x : ℂ) + I)) (𝓝[>] 0) (𝓝 (π / 2)) := by
    rw [← arg_I]
    exact (tendsto_arg_add_nhds I (by simp [mem_slitPlane_iff])).mono_left
      nhdsWithin_le_nhds
  have hainf := tendsto_arg_add_atTop I
  refine ⟨t₀ - m * (π / 2), t₁ - m * 0, ?_, ?_, ?_⟩
  · refine (ht₀.sub (ha0.const_mul (m : ℝ))).congr fun x => ?_
    simp only [ϑ]
    ring
  · refine (ht₁.sub (hainf.const_mul (m : ℝ))).congr fun x => ?_
    simp only [ϑ]
    ring
  · linear_combination hdiff

/-- **Levinson count for an even threshold (partial waves `ℓ ≥ 1`).** Under the hypotheses of
`levinson_count_threshold_order` with threshold order `m = 0` (no zero-energy solution) or `m = 2`
(a zero-energy bound state, the `ℓ ≥ 1` threshold behaviour), any continuous argument `θ` of `F`
on `(0, ∞)` satisfies `θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F k = 0}`: a zero-energy state counts
as a bound state and there is no half-integer term. -/
theorem levinson_count_even_threshold (F G : ℂ → ℂ) (m : ℕ) (hm : m = 0 ∨ m = 2)
    (hG : Differentiable ℂ G) (hFG : ∀ k, F k = k ^ m * G k) (hG0 : G 0 ≠ 0)
    (hsym : ∀ k : ℝ, F (-(k : ℂ)) = conj (F k))
    (hlim : Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 < k.im ∧ F k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → F k = 0 → deriv F k ≠ 0)
    (hreal : ∀ k : ℝ, 0 < k → F k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → F k = ‖F k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ F k = 0} : ℝ) := by
  obtain ⟨θ₀, θ₁, h0, h1, hd⟩ := levinson_count_threshold_order F G m hG hFG hG0 hsym hlim hfin
    hsimple hreal θ hθc hθ
  refine ⟨θ₀, θ₁, h0, h1, ?_⟩
  rcases hm with rfl | rfl
  · have hset : {k : ℂ | 0 ≤ k.im ∧ F k = 0} = {k : ℂ | 0 < k.im ∧ F k = 0} := by
      ext k
      constructor
      · rintro ⟨hk, hFk⟩
        rcases pwl_zero_cases F hsym hreal k hk hFk with rfl | h
        · exact absurd (by simpa [hFG] using hFk) hG0
        · exact ⟨h, hFk⟩
      · rintro ⟨h, hFk⟩
        exact ⟨h.le, hFk⟩
    rw [hset, hd]
    push_cast
    ring
  · have hset : {k : ℂ | 0 ≤ k.im ∧ F k = 0} = insert 0 {k : ℂ | 0 < k.im ∧ F k = 0} := by
      ext k
      simp only [mem_insert_iff, mem_setOf_eq]
      constructor
      · rintro ⟨hk, hFk⟩
        rcases pwl_zero_cases F hsym hreal k hk hFk with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hFk⟩
      · rintro (rfl | ⟨h, hFk⟩)
        · exact ⟨by simp, by simp [hFG]⟩
        · exact ⟨h.le, hFk⟩
    rw [hset, Set.ncard_insert_of_notMem (by simp) hfin, hd]
    push_cast
    ring

/-- A continuous function on the positive real axis without zeros there has a continuous argument. -/
theorem exists_continuous_arg_Ioi (F : ℂ → ℂ) (hc : ContinuousOn (fun k : ℝ => F k) (Ioi 0))
    (hne : ∀ k : ℝ, 0 < k → F k ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧ ∀ k : ℝ, 0 < k → F k = ‖F k‖ * exp (θ k * I) := by
  obtain ⟨L, hLc, hL⟩ := jlv_exists_continuous_log (convex_Ioi (0 : ℝ)) (x₀ := 1)
    (mem_Ioi.mpr one_pos) _ hc fun k hk => hne k hk
  refine ⟨fun k => (L k).im, Complex.continuous_im.comp_continuousOn hLc, fun k hk => ?_⟩
  rw [← hL k hk, Complex.norm_exp, ofReal_exp, ← exp_add, re_add_im]

end Coelestis.AdvancedQuantum
