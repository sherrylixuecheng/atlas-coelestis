import Coelestis.AdvancedQuantum.AharonovBohmWeylEndpoints
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# QA-11 · Aharonov–Bohm channels at nonreal energy: deficiency indices as solution counts

At normalized flux `α` the channel `m` has radial expression `τ_ν f = −f'' − f'/r + ν² f/r²` on
`L²((0, ∞), r dr)`, `ν = |m − α| ≥ 0`. For complex `z`, `τ_ν f = z f` is
`abRadialKineticC ν f r = z r² f r` with `abRadialKineticC ν f r = −r² f'' − r f' + ν² f`
(complex-valued `f : ℝ → ℂ`). Round 11 (`AharonovBohmWeylEndpoints`) classified the endpoints at
real energy `k² > 0`. This module counts the solutions in `L²((0, ∞), r dr)` at nonreal `z`,
which by von Neumann's definition are the deficiency indices of the minimal channel operator.

* **QA-11.13 (complex global existence).** The complex system with coefficients frozen at
  `max t a` is globally Lipschitz; round 11's Picard–Lindelöf gluing, run forward and on the
  time-reversed field, gives a solution on all of `ℝ` that solves the equation on `(a, ∞)`; the
  solutions for `a = min r s / 2` agree by uniqueness and glue to a solution on `r > 0`.
* **QA-11.14 (limit point at `∞`, `Im z ≠ 0`).** With `κ² = −z`, `Re κ = p > 0`, put
  `A = f' + κ f`, `B = f' − κ f`; then `A' = κ A + e`, `B' = −κ B + e`,
  `‖e‖ ≤ (M/r)(‖A‖ + ‖B‖)`. For `r ≥ R`, `‖A‖² − 4‖B‖²` increases (a solution that leaves the
  cone `4‖A‖² ≤ ‖B‖²` is bounded below, not `L²`) and `‖B‖² − 4‖A‖²` decreases (in the cone
  `‖B‖² e^{pr}` decreases, so `f` decays exponentially). A solution staying in the cone forever
  exists by Cantor's intersection theorem applied to the compact sets of initial data at `R`
  whose solution is in the cone at `R + n`. Any solution `L²` near `∞`, minus the right multiple
  of it, has `B(R) = 0` and must have `A(R) = 0`, hence vanishes.
* **QA-11.15 (the puncture, any complex `z`).** With `F = r f'`,
  `(‖f‖² + ‖F‖²) r^{1+ν²} e^{‖z‖r²/2}` increases, so `r ‖f‖² ≤ C r^{−ν²}`: every solution is
  `L²((0, 1], r dr)` for `ν < 1`. For `ν > 0` put `a = F + ν f`, `b = F − ν f`; if
  `‖b(r₁)‖ > 2‖a(r₁)‖` with `9‖z‖r₁² ≤ 8ν²`, then `(‖b‖² − 4‖a‖²) r^{2ν} e^{−9‖z‖r²/(8ν)}`
  decreases, so `‖f‖² ≥ c r^{−2ν}`, not `L²` near `0` when `ν ≥ 1`.
* **QA-11.16 (deficiency indices).** For `ν ≥ 0`, `Im z ≠ 0`: a nonzero solution in
  `L²((0, ∞), r dr)` exists iff `ν < 1`, and any two are proportional. For `ν ≥ 1` an `L²`
  solution stays in the cone `‖b‖ ≤ 2‖a‖` near `0`, so `‖a‖² ≤ C r^{2ν}` and `Im (r f' f̄) → 0`
  at `0⁺`; it is a multiple of the decaying solution, so `Im (r f' f̄) → 0` at `∞`; and
  `(Im (r f' f̄))' = −Im z · r ‖f‖²`, so `Im z · Im (r f' f̄)` is decreasing with limit `0` at both
  ends, hence `0`, hence `f = 0`.

Not covered: the `L²(r dr)` operator itself (minimal and maximal realizations, adjoints, the
von Neumann deficiency subspaces as subspaces of `L²`), self-adjoint extensions and their
parametrization, the general Weyl alternative for Sturm–Liouville operators. The dimension is
stated as "a nonzero `L²` solution exists iff `ν < 1`, and any two are proportional", not with
`Module.finrank` (the solution space would be a submodule whose definition embeds proofs).

Sources: D. Fermi, arXiv:2407.15115, §3.1 (deficiency indices of the radial channels: `(1, 1)`
for the two channels with Bessel order `|ℓ + α| < 1`, `(0, 0)` otherwise; read 2026-12-28 in the
arXiv HTML). Weyl's limit-point/limit-circle alternative is not used in the proofs (the count is
proved directly); its statement was not checked against a readable source [UNVERIFIED].
Catalogue ids: QA-11.13–QA-11.16 (proposed). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set Metric MeasureTheory
open scoped Topology NNReal

namespace Coelestis.AdvancedQuantum

/-- The order-`ν` radial expression `−r² f'' − r f' + ν² f` for a complex-valued `f`
(the complex-energy channel equation is `abRadialKineticC ν f r = z r² f r`). -/
noncomputable def abRadialKineticC (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -((r : ℂ) ^ 2) * deriv (deriv f) r - (r : ℂ) * deriv f r + (ν : ℂ) ^ 2 * f r

/-! ### Complex energy: existence, uniqueness, linear structure -/

/-- Proof-only shorthand: `f` solves the complex-energy channel equation on `(A, ∞)`. -/
def abSolC (ν : ℝ) (z : ℂ) (A : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ r, A < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
    abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r

/-- The complex channel equation as a first-order system for `(f, f')`, coefficients frozen at
`max t a`. -/
noncomputable def abTruncFieldC (ν : ℝ) (z : ℂ) (a t : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.2, ((ν : ℂ) ^ 2 / ((max t a : ℝ) : ℂ) ^ 2 - z) * x.1 - x.2 / ((max t a : ℝ) : ℂ))

theorem abTruncFieldC_lipschitz (ν : ℝ) (z : ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    LipschitzWith (Real.toNNReal (1 + 1 / a + (ν ^ 2 / a ^ 2 + ‖z‖)))
      (abTruncFieldC ν z a t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hm : a ≤ max t a := le_max_right _ _
  have hm0 : 0 < max t a := lt_of_lt_of_le ha hm
  have hK0 : 0 ≤ 1 + 1 / a + (ν ^ 2 / a ^ 2 + ‖z‖) := by positivity
  rw [Real.coe_toNNReal _ hK0, dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
  simp only [abTruncFieldC, Prod.fst_sub, Prod.snd_sub]
  set d := max ‖x.1 - y.1‖ ‖x.2 - y.2‖ with hd
  have hd1 : ‖x.1 - y.1‖ ≤ d := le_max_left _ _
  have hd2 : ‖x.2 - y.2‖ ≤ d := le_max_right _ _
  have hD0 : 0 ≤ d := le_trans (norm_nonneg _) hd1
  set c : ℂ := (ν : ℂ) ^ 2 / ((max t a : ℝ) : ℂ) ^ 2 - z with hc
  have hcn : ‖c‖ ≤ ν ^ 2 / a ^ 2 + ‖z‖ := by
    have hnu : ‖(ν : ℂ) ^ 2 / ((max t a : ℝ) : ℂ) ^ 2‖ ≤ ν ^ 2 / a ^ 2 := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, abs_of_pos hm0]
      exact div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity) (pow_le_pow_left₀ ha.le hm 2)
    linarith [norm_sub_le ((ν : ℂ) ^ 2 / ((max t a : ℝ) : ℂ) ^ 2) z]
  have hinv : ‖(x.2 - y.2) / ((max t a : ℝ) : ℂ)‖ ≤ d * (1 / a) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0, div_eq_mul_one_div]
    exact mul_le_mul hd2 (one_div_le_one_div_of_le ha hm) (by positivity) hD0
  have ha0 : 0 ≤ 1 / a := by positivity
  have hc0 : 0 ≤ ν ^ 2 / a ^ 2 + ‖z‖ := by positivity
  apply max_le
  · nlinarith
  · have e : c * x.1 - x.2 / ((max t a : ℝ) : ℂ) - (c * y.1 - y.2 / ((max t a : ℝ) : ℂ)) =
        c * (x.1 - y.1) - (x.2 - y.2) / ((max t a : ℝ) : ℂ) := by ring
    rw [e]
    have hn1 : ‖c * (x.1 - y.1)‖ ≤ (ν ^ 2 / a ^ 2 + ‖z‖) * d := by
      rw [norm_mul]; exact mul_le_mul hcn hd1 (norm_nonneg _) hc0
    have := norm_sub_le (c * (x.1 - y.1)) ((x.2 - y.2) / ((max t a : ℝ) : ℂ))
    nlinarith

theorem abTruncFieldC_cont (ν : ℝ) (z : ℂ) {a : ℝ} (ha : 0 < a) (x : ℂ × ℂ) :
    Continuous fun t => abTruncFieldC ν z a t x := by
  have hm : Continuous fun t : ℝ => ((max t a : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.max continuous_const)
  have hne : ∀ t : ℝ, ((max t a : ℝ) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le ha (le_max_right t a)).ne'
  unfold abTruncFieldC
  refine continuous_const.prodMk ?_
  exact (((continuous_const.div (hm.pow 2) fun t => pow_ne_zero 2 (hne t)).sub
    continuous_const).mul continuous_const).sub (continuous_const.div hm hne)

/-- The second derivative of a solution, read off from the equation. -/
theorem abSolC_second {ν : ℝ} {z : ℂ} {f : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hR : abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) :
    deriv (deriv f) r =
      ((ν : ℂ) ^ 2 / (r : ℂ) ^ 2 - z) * f r - deriv f r / (r : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  unfold abRadialKineticC at hR
  field_simp
  linear_combination -hR

theorem abSolC_vec (ν : ℝ) (z : ℂ) {A : ℝ} (hA : 0 < A) {u : ℝ → ℂ} (hu : abSolC ν z A u)
    {t : ℝ} (ht : A < t) :
    HasDerivAt (fun t => (u t, deriv u t)) (abTruncFieldC ν z A t (u t, deriv u t)) t := by
  obtain ⟨hd, hd2, hR⟩ := hu t ht
  have hta : max t A = t := max_eq_left ht.le
  convert hd.hasDerivAt.prodMk hd2.hasDerivAt using 1
  refine Prod.ext ?_ ?_
  · simp [abTruncFieldC]
  · simp only [abTruncFieldC, hta]
    rw [abSolC_second (lt_trans hA ht) hR]

/-- Uniqueness on `(A, ∞)`, `A > 0`. -/
theorem abSolC_unique (ν : ℝ) (z : ℂ) {A : ℝ} (hA : 0 < A) {f g : ℝ → ℂ}
    (hf : abSolC ν z A f) (hg : abSolC ν z A g)
    {r₁ : ℝ} (hr₁ : A < r₁) (h0 : f r₁ = g r₁) (h1 : deriv f r₁ = deriv g r₁) :
    ∀ r, A < r → f r = g r := by
  intro r hr
  have hB : r ∈ Ioo A (max r r₁ + 1) := ⟨hr, by linarith [le_max_left r r₁]⟩
  have := ODE_solution_unique_of_mem_Ioo (v := abTruncFieldC ν z A) (s := fun _ => univ)
    (K := Real.toNNReal (1 + 1 / A + (ν ^ 2 / A ^ 2 + ‖z‖)))
    (fun t _ => (abTruncFieldC_lipschitz ν z hA t).lipschitzOnWith)
    (t₀ := r₁) ⟨hr₁, by linarith [le_max_right r r₁]⟩
    (fun t ht => ⟨abSolC_vec ν z hA hf ht.1, trivial⟩)
    (fun t ht => ⟨abSolC_vec ν z hA hg ht.1, trivial⟩) (by rw [h0, h1]) hB
  exact congrArg Prod.fst this

theorem abSolC_mono {ν : ℝ} {z : ℂ} {A B : ℝ} (hAB : A ≤ B) {f : ℝ → ℂ} (hf : abSolC ν z A f) :
    abSolC ν z B f := fun r hr => hf r (lt_of_le_of_lt hAB hr)

/-- Uniqueness on `(T, ∞)`, `T ≥ 0`. -/
theorem abSolC_unique_T (ν : ℝ) (z : ℂ) {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℂ}
    (hf : abSolC ν z T f) (hg : abSolC ν z T g)
    {r₁ : ℝ} (hr₁ : T < r₁) (h0 : f r₁ = g r₁) (h1 : deriv f r₁ = deriv g r₁) :
    ∀ r, T < r → f r = g r := by
  intro r hr
  have hm : T < min r r₁ := lt_min hr hr₁
  have hA : 0 < (T + min r r₁) / 2 := by linarith
  have hTA : T ≤ (T + min r r₁) / 2 := by linarith
  exact abSolC_unique ν z hA (abSolC_mono hTA hf) (abSolC_mono hTA hg)
    (by linarith [min_le_right r r₁]) h0 h1 r (by linarith [min_le_left r r₁])

/-- Global existence on all of `ℝ` for a linear field that is `K`-Lipschitz at every time
(right existence, and right existence for the time-reversed field, glued). -/
theorem abLinear_global_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E → E) (K : ℝ≥0) (hLip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hzero : ∀ t, v t 0 = 0) (s : ℝ) (x : E) :
    ∃ α : ℝ → E, α s = x ∧ ∀ t, HasDerivAt α (v t (α t)) t := by
  obtain ⟨α, hα0, hα⟩ := abLinear_right_exists v K hLip hcont hzero s x
  obtain ⟨β, hβ0, hβ⟩ := abLinear_right_exists (fun t y => -v (-t) y) K
    (fun t => LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_neg_neg]; exact (hLip (-t)).dist_le_mul a b)
    (fun y => ((hcont y).comp continuous_neg).neg) (fun t => by simp [hzero]) (-s) x
  set h : ℝ := 1 / (4 * ((K : ℝ) + 1)) with hh
  have hpos : 0 < h := by positivity
  have hγ : ∀ t, t < s + h → HasDerivAt (fun t => β (-t)) (v t (β (-t))) t := by
    intro t ht
    have := (hβ (-t) (by linarith)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this
  refine ⟨fun t => if t ≤ s then β (-t) else α t, by simp [hβ0], fun t => ?_⟩
  rcases lt_trichotomy t s with hlt | heq | hgt
  · have hev : (fun t => if t ≤ s then β (-t) else α t) =ᶠ[𝓝 t] fun t => β (-t) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      simp [le_of_lt (mem_Iio.1 hu)]
    simpa [le_of_lt hlt] using (hγ t (by linarith)).congr_of_eventuallyEq hev
  · subst heq
    have h1 := hγ t (by linarith)
    have h2 := hα t (by linarith)
    simp only [hβ0] at h1
    rw [hα0] at h2
    simpa [hβ0] using abPiecewise_hasDerivAt h1 h2 (by simp [hβ0, hα0])
  · have hev : (fun t => if t ≤ s then β (-t) else α t) =ᶠ[𝓝 t] α := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      simp [not_le.2 (mem_Ioi.1 hu)]
    simpa [not_le.2 hgt] using (hα t (by linarith)).congr_of_eventuallyEq hev

/-- A solution on `(a, ∞)` with prescribed data at `s` (any `s`, `a > 0`). -/
theorem abSolC_exists_on (ν : ℝ) (z : ℂ) {a : ℝ} (ha : 0 < a) (s : ℝ) (p q : ℂ) :
    ∃ g : ℝ → ℂ, g s = p ∧ deriv g s = q ∧ abSolC ν z a g := by
  obtain ⟨α, hα0, hα⟩ := abLinear_global_exists (abTruncFieldC ν z a) _
    (abTruncFieldC_lipschitz ν z ha) (abTruncFieldC_cont ν z ha)
    (fun t => by simp [abTruncFieldC]) s (p, q)
  have h1 : ∀ t, HasDerivAt (fun t => (α t).1) (α t).2 t := by
    intro t
    have := (hα t).hasFDerivAt.fst.hasDerivAt
    simpa [abTruncFieldC] using this
  have h2 : ∀ t, a < t → HasDerivAt (fun t => (α t).2)
      (((ν : ℂ) ^ 2 / (t : ℂ) ^ 2 - z) * (α t).1 - (α t).2 / (t : ℂ)) t := by
    intro t ht
    have hta : max t a = t := max_eq_left ht.le
    have := (hα t).hasFDerivAt.snd.hasDerivAt
    simpa [abTruncFieldC, hta] using this
  have hd : deriv (fun t => (α t).1) = fun t => (α t).2 := funext fun t => (h1 t).deriv
  refine ⟨fun t => (α t).1, by simp [hα0], by rw [hd]; simp [hα0], fun t ht => ?_⟩
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lt_trans ha ht).ne'
  rw [hd]
  refine ⟨(h1 t).differentiableAt, (h2 t ht).differentiableAt, ?_⟩
  unfold abRadialKineticC
  rw [hd, (h2 t ht).deriv]
  field_simp
  ring

theorem abSolC_congr {f g : ℝ → ℂ} {ν : ℝ} {z : ℂ} {t : ℝ} (hfg : f =ᶠ[𝓝 t] g)
    (hg : DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧
      abRadialKineticC ν g t = z * (t : ℂ) ^ 2 * g t) :
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      abRadialKineticC ν f t = z * (t : ℂ) ^ 2 * f t := by
  have h1 := hfg.deriv
  refine ⟨hg.1.congr_of_eventuallyEq hfg, hg.2.1.congr_of_eventuallyEq h1, ?_⟩
  have h2 := hg.2.2
  unfold abRadialKineticC at h2 ⊢
  rw [h1.deriv_eq, hfg.deriv_eq, hfg.eq_of_nhds]
  exact h2

/-- **Global existence** of a solution on `r > 0` with data `(p, q)` at `s > 0`: the solutions
on `(a, ∞)` for `a = min r s / 2` agree by uniqueness and are glued. -/
theorem abSolC_global (ν : ℝ) (z : ℂ) {s : ℝ} (hs : 0 < s) (p q : ℂ) :
    ∃ f : ℝ → ℂ, f s = p ∧ deriv f s = q ∧ abSolC ν z 0 f := by
  have key : ∀ n : ℝ, ∃ g : ℝ → ℂ, 0 < n → g s = p ∧ deriv g s = q ∧ abSolC ν z n g := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨g, h1, h2, h3⟩ := abSolC_exists_on ν z hn s p q
      exact ⟨g, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose g hg using key
  have hapos : ∀ r, 0 < r → 0 < min r s / 2 := fun r hr => by
    have := lt_min hr hs; linarith
  have halt : ∀ r, 0 < r → min r s / 2 < r := fun r hr => by
    have := min_le_left r s; have := lt_min hr hs; linarith
  have hals : ∀ r, 0 < r → min r s / 2 < s := fun r hr => by
    have := min_le_right r s; have := lt_min hr hs; linarith
  have hev : ∀ r, 0 < r →
      (fun u => g (min u s / 2) u) =ᶠ[𝓝 r] g (min r s / 2) := by
    intro r hr
    filter_upwards [Ioi_mem_nhds (halt r hr)] with u hu
    have hu0 : 0 < u := lt_trans (hapos r hr) hu
    set a := min r s / 2
    set a' := min u s / 2
    have hM : 0 < max a a' := lt_of_lt_of_le (hapos r hr) (le_max_left _ _)
    obtain ⟨g1, g2, g3⟩ := hg a (hapos r hr)
    obtain ⟨k1, k2, k3⟩ := hg a' (hapos u hu0)
    exact (abSolC_unique ν z hM (abSolC_mono (le_max_right a a') k3)
      (abSolC_mono (le_max_left a a') g3) (max_lt (hals r hr) (hals u hu0))
      (by rw [g1, k1]) (by rw [g2, k2]) u (max_lt hu (halt u hu0)))
  refine ⟨fun u => g (min u s / 2) u, ?_, ?_, fun r hr => ?_⟩
  · exact (hg _ (hapos s hs)).1
  · rw [(hev s hs).deriv_eq]; exact (hg _ (hapos s hs)).2.1
  · exact abSolC_congr (hev r hr) ((hg _ (hapos r hr)).2.2 r (halt r hr))

/-- Linear combinations of solutions are solutions. -/
theorem abSolC_comb {ν : ℝ} {z : ℂ} {T : ℝ} (c₁ c₂ : ℂ) {f g : ℝ → ℂ}
    (hf : abSolC ν z T f) (hg : abSolC ν z T g) :
    abSolC ν z T (fun s => c₁ * f s + c₂ * g s) := by
  intro t ht
  have hd : ∀ u, T < u → HasDerivAt (fun s => c₁ * f s + c₂ * g s)
      (c₁ * deriv f u + c₂ * deriv g u) u := fun u hu =>
    (((hf u hu).1.hasDerivAt).const_mul c₁).add (((hg u hu).1.hasDerivAt).const_mul c₂)
  have hEq : deriv (fun s => c₁ * f s + c₂ * g s) =ᶠ[𝓝 t]
      fun s => c₁ * deriv f s + c₂ * deriv g s := by
    filter_upwards [Ioi_mem_nhds ht] with u hu using (hd u hu).deriv
  have hd2 : HasDerivAt (fun s => c₁ * deriv f s + c₂ * deriv g s)
      (c₁ * deriv (deriv f) t + c₂ * deriv (deriv g) t) t :=
    (((hf t ht).2.1.hasDerivAt).const_mul c₁).add (((hg t ht).2.1.hasDerivAt).const_mul c₂)
  have hd2' := hd2.congr_of_eventuallyEq hEq
  refine ⟨(hd t ht).differentiableAt, hd2'.differentiableAt, ?_⟩
  have h1 := (hf t ht).2.2
  have h2 := (hg t ht).2.2
  unfold abRadialKineticC at h1 h2 ⊢
  rw [hd2'.deriv, (hd t ht).deriv]
  linear_combination c₁ * h1 + c₂ * h2

theorem abSolC_zero (ν : ℝ) (z : ℂ) (T : ℝ) : abSolC ν z T (fun _ => 0) := by
  intro t _
  refine ⟨differentiableAt_const _, ?_, ?_⟩
  · simp
  · simp [abRadialKineticC]

/-- A solution on `(0, ∞)` with zero data at one point vanishes. -/
theorem abSolC_eq_zero {ν : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {r₁ : ℝ}
    (hr₁ : 0 < r₁) (h0 : f r₁ = 0) (h1 : deriv f r₁ = 0) : ∀ r, 0 < r → f r = 0 := by
  intro r hr
  have := abSolC_unique_T ν z le_rfl hf (abSolC_zero ν z 0) hr₁ (by simp [h0])
    (by simp [h1]) r hr
  simpa using this

/-- Derivatives along a solution: `f' = deriv f`, and `(deriv f)' = c f − f'/r`. -/
theorem abSolC_hasDeriv {ν : ℝ} {z : ℂ} {T : ℝ} {f : ℝ → ℂ} (hf : abSolC ν z T f) {r : ℝ}
    (hT : 0 ≤ T) (hr : T < r) :
    HasDerivAt f (deriv f r) r ∧ HasDerivAt (deriv f)
      (((ν : ℂ) ^ 2 / (r : ℂ) ^ 2 - z) * f r - deriv f r / (r : ℂ)) r := by
  obtain ⟨h1, h2, h3⟩ := hf r hr
  refine ⟨h1.hasDerivAt, ?_⟩
  rw [← abSolC_second (lt_of_le_of_lt hT hr) h3]
  exact h2.hasDerivAt

/-! ### Calculus helpers for norms -/

/-- Monotonicity from pointwise derivatives that are nonnegative. -/
theorem abMonotoneOn_of_exists {D : Set ℝ} (hD : Convex ℝ D) {ϕ : ℝ → ℝ}
    (h : ∀ x ∈ D, ∃ d, HasDerivAt ϕ d x ∧ 0 ≤ d) : MonotoneOn ϕ D :=
  monotoneOn_of_deriv_nonneg hD
    (fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun x hx => by
      obtain ⟨d, hd, hd0⟩ := h x (interior_subset hx)
      rw [hd.deriv]; exact hd0)


/-- `⟪u, κ u + v⟫_ℝ` is `Re κ ‖u‖²` up to `‖u‖ ‖v‖`. -/
theorem abInner_bound (u v κ : ℂ) :
    |inner ℝ u (κ * u + v) - κ.re * ‖u‖ ^ 2| ≤ ‖u‖ * ‖v‖ := by
  have h1 : inner ℝ u (κ * u) = κ.re * ‖u‖ ^ 2 := by
    rw [Complex.inner, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.re_mul_ofReal]
  rw [inner_add_right, h1, add_sub_cancel_left]
  exact abs_real_inner_le_norm u v

/-- Derivative of `r ↦ r^p e^{q r²}` at `r > 0`. -/
theorem abWeight_hasDerivAt (p q : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => r ^ p * Real.exp (q * r ^ 2))
      (r ^ p * Real.exp (q * r ^ 2) * (p / r + 2 * q * r)) r := by
  have h1 := Real.hasDerivAt_rpow_const (x := r) (p := p) (Or.inl hr.ne')
  have h2 := (((hasDerivAt_id' r).pow 2).const_mul q).exp
  convert h1.mul h2 using 1
  rw [Real.rpow_sub_one hr.ne']
  norm_num
  field_simp

theorem abWeight_pos (p q : ℝ) {r : ℝ} (hr : 0 < r) : 0 < r ^ p * Real.exp (q * r ^ 2) := by
  positivity

/-- `‖w‖²` along a curve with derivative `κ w + v`: the derivative is
`2 ⟪w, κ w + v⟫`, within `2‖w‖‖v‖` of `2 Re κ ‖w‖²`. -/
theorem abNormSq_hasDerivAt {w : ℝ → ℂ} {κ v : ℂ} {r : ℝ} (hw : HasDerivAt w (κ * w r + v) r) :
    HasDerivAt (fun r => ‖w r‖ ^ 2) (2 * inner ℝ (w r) (κ * w r + v)) r :=
  hw.norm_sq

/-! ### The puncture at complex energy -/

/-- `F = r f'` along a solution: `F' = (ν²/r − z r) f`. -/
theorem abSolC_hasDeriv_F {ν : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => (r : ℂ) * deriv f r)
      (((ν : ℂ) ^ 2 / (r : ℂ) - z * r) * f r) r := by
  obtain ⟨h1, h2⟩ := abSolC_hasDeriv hf le_rfl hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hid : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  convert hid.mul h2 using 1
  field_simp
  ring

/-- Crude growth bound at the puncture, any real `ν`, any complex `z`:
`‖f‖² + ‖r f'‖² ≤ C r^{−(1+ν²)}` on `(0, R]`. -/
theorem abCrude_bound {ν : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {R : ℝ} (hR : 0 < R) :
    ∃ C, ∀ r, 0 < r → r ≤ R →
      ‖f r‖ ^ 2 + ‖(r : ℂ) * deriv f r‖ ^ 2 ≤ C * r ^ (-(1 + ν ^ 2)) := by
  set p : ℝ := 1 + ν ^ 2
  set q : ℝ := ‖z‖ / 2
  set Ψ : ℝ → ℝ := fun r => (‖f r‖ ^ 2 + ‖(r : ℂ) * deriv f r‖ ^ 2) *
    (r ^ p * Real.exp (q * r ^ 2))
  have hderiv : ∀ r ∈ Ioc 0 R, ∃ d, HasDerivAt Ψ d r ∧ 0 ≤ d := by
    intro r hr'
    have hr : 0 < r := hr'.1
    obtain ⟨h1, _⟩ := abSolC_hasDeriv hf le_rfl hr
    have hF := abSolC_hasDeriv_F hf hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    set F : ℂ := (r : ℂ) * deriv f r
    have h1' : HasDerivAt f ((0 : ℂ) * f r + F / r) r := by
      have e : (0 : ℂ) * f r + F / r = deriv f r := by simp only [F, zero_mul, zero_add]; field_simp
      rw [e]; exact h1
    have hF' : HasDerivAt (fun r : ℝ => (r : ℂ) * deriv f r)
        ((0 : ℂ) * F + ((ν : ℂ) ^ 2 / (r : ℂ) - z * r) * f r) r := by simpa using hF
    have i1 := abInner_bound (f r) (F / r) 0
    have i2 := abInner_bound F (((ν : ℂ) ^ 2 / (r : ℂ) - z * r) * f r) 0
    simp only [Complex.zero_re, zero_mul, sub_zero] at i1 i2
    have hW := abWeight_hasDerivAt p q hr
    refine ⟨_, (h1'.norm_sq.add hF'.norm_sq).mul hW, ?_⟩
    have nF : ‖F / (r : ℂ)‖ = ‖F‖ / r := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have nG : ‖((ν : ℂ) ^ 2 / (r : ℂ) - z * r) * f r‖ ≤ (ν ^ 2 / r + ‖z‖ * r) * ‖f r‖ := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, abs_of_pos hr]
    have hw0 := abWeight_pos p q hr
    set x := ‖f r‖
    set y := ‖F‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    simp only [zero_mul, zero_add] at i1 i2 ⊢
    rw [nF] at i1
    have i2' : |inner ℝ F (((ν : ℂ) ^ 2 / (r : ℂ) - z * r) * f r)| ≤
        y * ((ν ^ 2 / r + ‖z‖ * r) * x) := i2.trans (mul_le_mul_of_nonneg_left nG hy)
    have hS : 0 ≤ 2 * inner ℝ (f r) (F / r) + 2 * inner ℝ F
        (((ν : ℂ) ^ 2 / (r : ℂ) - z * r) * f r) + (x ^ 2 + y ^ 2) * (p / r + 2 * q * r) := by
      have hxy : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
      have hc : 0 ≤ p / r + 2 * q * r := by positivity
      have e1 : x * (y / r) = (x * y) * (1 / r) := by ring
      have e2 : y * ((ν ^ 2 / r + ‖z‖ * r) * x) = (x * y) * (ν ^ 2 / r + ‖z‖ * r) := by ring
      have e3 : p / r + 2 * q * r = 1 / r + (ν ^ 2 / r + ‖z‖ * r) := by
        simp only [p, q]; ring
      rw [e1] at i1; rw [e2] at i2'
      have := abs_le.1 i1; have := abs_le.1 i2'
      have hm := mul_le_mul_of_nonneg_right hxy hc
      rw [e3] at hm ⊢
      nlinarith
    have := mul_nonneg hS hw0.le
    simp only [Pi.add_apply]
    linarith [this]
  have hmono : MonotoneOn Ψ (Ioc 0 R) := abMonotoneOn_of_exists (convex_Ioc 0 R) hderiv
  refine ⟨Ψ R, fun r hr hrR => ?_⟩
  have hle : Ψ r ≤ Ψ R := hmono ⟨hr, hrR⟩ ⟨hR, le_rfl⟩ hrR
  have hw := abWeight_pos p q hr
  have he : 1 ≤ Real.exp (q * r ^ 2) := Real.one_le_exp (by positivity)
  have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  have hinv : r ^ (-p) * r ^ p = 1 := by
    rw [← Real.rpow_add hr]; simp
  have hS0 : 0 ≤ ‖f r‖ ^ 2 + ‖(r : ℂ) * deriv f r‖ ^ 2 := by positivity
  have h3 : (‖f r‖ ^ 2 + ‖(r : ℂ) * deriv f r‖ ^ 2) * r ^ p ≤ Ψ R := by
    refine le_trans ?_ hle
    simp only [Ψ]
    nlinarith [mul_nonneg hS0 hrp.le]
  calc ‖f r‖ ^ 2 + ‖(r : ℂ) * deriv f r‖ ^ 2
      = ((‖f r‖ ^ 2 + ‖(r : ℂ) * deriv f r‖ ^ 2) * r ^ p) * r ^ (-p) := by
        rw [mul_assoc, mul_comm (r ^ p), hinv, mul_one]
    _ ≤ Ψ R * r ^ (-p) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr.le _)

/-! ### The puncture for `ν > 0`: the cone dichotomy -/

/-- Proof-only: `a = r f' + ν f` (grows like `r^ν` towards `0` for the regular solution). -/
noncomputable def abA0 (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * deriv f r + (ν : ℂ) * f r

/-- Proof-only: `b = r f' − ν f` (the `r^{−ν}` component). -/
noncomputable def abB0 (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * deriv f r - (ν : ℂ) * f r

theorem abA0_hasDerivAt {ν : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (abA0 ν f) (((ν / r : ℝ) : ℂ) * abA0 ν f r + -(z * r * f r)) r := by
  obtain ⟨h1, _⟩ := abSolC_hasDeriv hf le_rfl hr
  have hF := abSolC_hasDeriv_F hf hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have e : abA0 ν f = fun s : ℝ => (s : ℂ) * deriv f s + (ν : ℂ) * f s := rfl
  rw [e]
  convert hF.add (h1.const_mul (ν : ℂ)) using 1
  beta_reduce
  push_cast
  field_simp
  ring

theorem abB0_hasDerivAt {ν : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (abB0 ν f) (((-(ν / r) : ℝ) : ℂ) * abB0 ν f r + -(z * r * f r)) r := by
  obtain ⟨h1, _⟩ := abSolC_hasDeriv hf le_rfl hr
  have hF := abSolC_hasDeriv_F hf hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have e : abB0 ν f = fun s : ℝ => (s : ℂ) * deriv f s - (ν : ℂ) * f s := rfl
  rw [e]
  convert hF.sub (h1.const_mul (ν : ℂ)) using 1
  beta_reduce
  push_cast
  field_simp
  ring

theorem abAB0_f (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) :
    ((2 * ν : ℝ) : ℂ) * f r = abA0 ν f r - abB0 ν f r := by
  simp only [abA0, abB0]; push_cast; ring

theorem abAB0_F (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) :
    (2 : ℂ) * ((r : ℂ) * deriv f r) = abA0 ν f r + abB0 ν f r := by
  simp only [abA0, abB0]; ring

/-- `2ν ‖f‖` lies between `‖b‖ − ‖a‖` and `‖a‖ + ‖b‖`. -/
theorem abAB0_norm {ν : ℝ} (hν : 0 < ν) (f : ℝ → ℂ) (r : ℝ) :
    2 * ν * ‖f r‖ ≤ ‖abA0 ν f r‖ + ‖abB0 ν f r‖ ∧
      ‖abB0 ν f r‖ - ‖abA0 ν f r‖ ≤ 2 * ν * ‖f r‖ := by
  have e : 2 * ν * ‖f r‖ = ‖abA0 ν f r - abB0 ν f r‖ := by
    rw [← abAB0_f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [e]
  refine ⟨norm_sub_le _ _, ?_⟩
  have := norm_sub_norm_le (abB0 ν f r) (abA0 ν f r)
  rw [norm_sub_rev] at this
  exact this

theorem abNorm_zrf (z : ℂ) {r : ℝ} (hr : 0 < r) (x : ℂ) :
    ‖-(z * (r : ℂ) * x)‖ = ‖z‖ * r * ‖x‖ := by
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

/-- The algebra of the shrinking cone `‖b‖ ≥ 2‖a‖` towards `0`. -/
theorem abCone0_alg {ν r ζ α β ϕ Ia Ib : ℝ} (hν : 0 < ν) (hr : 0 < r) (hζ : 0 ≤ ζ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsm : 9 * ζ * r ^ 2 ≤ 8 * ν ^ 2) (hfa : 2 * ν * ϕ ≤ α + β)
    (hIa : |Ia - ν / r * α ^ 2| ≤ α * (ζ * r * ϕ))
    (hIb : |Ib - -(ν / r) * β ^ 2| ≤ β * (ζ * r * ϕ)) :
    2 * Ib - 4 * (2 * Ia) +
      (β ^ 2 - 4 * α ^ 2) * (2 * ν / r + 2 * (-(9 * ζ / (4 * ν) / 2)) * r) ≤ 0 := by
  set ρ := ν / r with hρ
  set σ := 9 * ζ * r / (4 * ν) with hσ
  set τ := ζ * r * ϕ with hτ
  have e1 : 2 * ν / r + 2 * (-(9 * ζ / (4 * ν) / 2)) * r = 2 * ρ - σ := by
    rw [hρ, hσ]; field_simp; ring
  have hσ0 : 0 ≤ σ := by positivity
  have hσρ : σ ≤ 2 * ρ := by
    rw [hσ, hρ, div_le_iff₀ (by positivity)]
    rw [show 2 * (ν / r) * (4 * ν) = 8 * ν ^ 2 / r by field_simp; ring, le_div_iff₀ hr]
    nlinarith
  have hτσ : 9 * τ ≤ 2 * σ * (α + β) := by
    have a1 : 2 * σ * (α + β) = 9 * ζ * r / (2 * ν) * (α + β) := by rw [hσ]; field_simp; ring
    have a2 : 9 * τ = 9 * ζ * r / (2 * ν) * (2 * ν * ϕ) := by rw [hτ]; field_simp
    rw [a1, a2]
    exact mul_le_mul_of_nonneg_left hfa (by positivity)
  rw [e1]
  have p1 := mul_le_mul_of_nonneg_right hτσ (by positivity : (0 : ℝ) ≤ β + 4 * α)
  have p2 := mul_nonneg hσ0 (sq_nonneg (β - 2 * α))
  have p3 := mul_nonneg (sq_nonneg α) (by linarith : (0 : ℝ) ≤ 2 * ρ - σ)
  have q1 := abs_le.1 hIa
  have q2 := abs_le.1 hIb
  nlinarith

/-- **Shrinking cone at `0`.** If `‖b(r₁)‖ > 2‖a(r₁)‖` at a point `r₁` with
`9‖z‖r₁² ≤ 8ν²`, then `‖f(r)‖² ≥ c r^{−2ν}` on `(0, r₁]`. -/
theorem abNear0_big {ν : ℝ} (hν : 0 < ν) {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hsmall : 9 * ‖z‖ * r₁ ^ 2 ≤ 8 * ν ^ 2)
    (hD : 4 * ‖abA0 ν f r₁‖ ^ 2 < ‖abB0 ν f r₁‖ ^ 2) :
    ∃ c, 0 < c ∧ ∀ r, 0 < r → r ≤ r₁ → c * r ^ (-(2 * ν)) ≤ ‖f r‖ ^ 2 := by
  set c₁ := 9 * ‖z‖ / (4 * ν)
  set w : ℝ → ℝ := fun r => r ^ (2 * ν) * Real.exp (-(c₁ / 2) * r ^ 2)
  set Φ : ℝ → ℝ := fun r => (‖abB0 ν f r‖ ^ 2 - 4 * ‖abA0 ν f r‖ ^ 2) * w r
  have hder : ∀ r, 0 < r → HasDerivAt (fun r => -Φ r)
      (-((2 * inner ℝ (abB0 ν f r) (((-(ν / r) : ℝ) : ℂ) * abB0 ν f r + -(z * r * f r)) -
        4 * (2 * inner ℝ (abA0 ν f r) (((ν / r : ℝ) : ℂ) * abA0 ν f r + -(z * r * f r)))) * w r +
        (‖abB0 ν f r‖ ^ 2 - 4 * ‖abA0 ν f r‖ ^ 2) *
          (w r * (2 * ν / r + 2 * (-(c₁ / 2)) * r)))) r := by
    intro r hr
    exact ((((abB0_hasDerivAt hf hr).norm_sq).sub
      (((abA0_hasDerivAt hf hr).norm_sq).const_mul 4)).mul
      (abWeight_hasDerivAt (2 * ν) (-(c₁ / 2)) hr)).neg
  have hmono : MonotoneOn (fun r => -Φ r) (Ioc 0 r₁) := by
    refine abMonotoneOn_of_hasDerivAt (convex_Ioc 0 r₁) (fun x hx => hder x hx.1) ?_
    intro r hr
    rw [interior_Ioc] at hr
    have hwr : 0 < w r := abWeight_pos _ _ hr.1
    have iA := abInner_bound (abA0 ν f r) (-(z * r * f r)) ((ν / r : ℝ) : ℂ)
    have iB := abInner_bound (abB0 ν f r) (-(z * r * f r)) ((-(ν / r) : ℝ) : ℂ)
    rw [Complex.ofReal_re, abNorm_zrf z hr.1] at iA iB
    have hsm : 9 * ‖z‖ * r ^ 2 ≤ 8 * ν ^ 2 := by
      have : r ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hr.1.le hr.2.le 2
      nlinarith [norm_nonneg z]
    have key := abCone0_alg hν hr.1 (norm_nonneg z) (norm_nonneg _) (norm_nonneg _) hsm
      (abAB0_norm hν f r).1 iA iB
    have : (2 * inner ℝ (abB0 ν f r) (((-(ν / r) : ℝ) : ℂ) * abB0 ν f r + -(z * r * f r)) -
        4 * (2 * inner ℝ (abA0 ν f r) (((ν / r : ℝ) : ℂ) * abA0 ν f r + -(z * r * f r)))) * w r +
        (‖abB0 ν f r‖ ^ 2 - 4 * ‖abA0 ν f r‖ ^ 2) *
          (w r * (2 * ν / r + 2 * (-(c₁ / 2)) * r)) =
        w r * (2 * inner ℝ (abB0 ν f r) (((-(ν / r) : ℝ) : ℂ) * abB0 ν f r + -(z * r * f r)) -
          4 * (2 * inner ℝ (abA0 ν f r) (((ν / r : ℝ) : ℂ) * abA0 ν f r + -(z * r * f r))) +
          (‖abB0 ν f r‖ ^ 2 - 4 * ‖abA0 ν f r‖ ^ 2) *
            (2 * ν / r + 2 * (-(9 * ‖z‖ / (4 * ν) / 2)) * r)) := by ring
    rw [this]
    have := mul_nonpos_of_nonneg_of_nonpos hwr.le key
    linarith
  have hw1 : 0 < w r₁ := abWeight_pos _ _ hr₁
  have hΦ1 : 0 < Φ r₁ := mul_pos (by linarith) hw1
  refine ⟨Φ r₁ / (16 * ν ^ 2), by positivity, fun r hr hrr => ?_⟩
  have hle : Φ r₁ ≤ Φ r := by
    have := hmono ⟨hr, hrr⟩ ⟨hr₁, le_rfl⟩ hrr
    linarith
  have hwr : 0 < w r := abWeight_pos _ _ hr
  have hwle : w r ≤ r ^ (2 * ν) := by
    have h1 : Real.exp (-(c₁ / 2) * r ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ c₁ := by positivity
      nlinarith [sq_nonneg r]
    have h2 : 0 < r ^ (2 * ν) := Real.rpow_pos_of_pos hr _
    simp only [w]
    nlinarith
  set D := ‖abB0 ν f r‖ ^ 2 - 4 * ‖abA0 ν f r‖ ^ 2
  have hDpos : 0 < D := by
    have : 0 < D * w r := lt_of_lt_of_le hΦ1 hle
    exact pos_of_mul_pos_left this hwr.le
  have hDr : Φ r₁ * r ^ (-(2 * ν)) ≤ D := by
    have h1 : Φ r₁ ≤ D * r ^ (2 * ν) :=
      hle.trans (mul_le_mul_of_nonneg_left hwle hDpos.le)
    have h2 : r ^ (2 * ν) * r ^ (-(2 * ν)) = 1 := by
      rw [← Real.rpow_add hr]; simp
    have h3 : Φ r₁ * r ^ (-(2 * ν)) ≤ D * r ^ (2 * ν) * r ^ (-(2 * ν)) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr.le (-(2 * ν)))
    rw [mul_assoc D, h2, mul_one] at h3
    exact h3
  -- `‖f‖ ≥ ‖b‖ / (4ν)` in the cone
  obtain ⟨_, hlow⟩ := abAB0_norm hν f r
  have hα := norm_nonneg (abA0 ν f r)
  have hβ := norm_nonneg (abB0 ν f r)
  have hba : 2 * ‖abA0 ν f r‖ ≤ ‖abB0 ν f r‖ := by nlinarith
  have hfb : ‖abB0 ν f r‖ ≤ 4 * ν * ‖f r‖ := by linarith
  have hsq : ‖abB0 ν f r‖ ^ 2 ≤ 16 * ν ^ 2 * ‖f r‖ ^ 2 := by
    have := pow_le_pow_left₀ hβ hfb 2
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Inside the cone `‖b‖ ≤ 2‖a‖` on `(0, r₀]`**, `‖a(r)‖² ≤ C r^{2ν}`. -/
theorem abNear0_small {ν : ℝ} (hν : 0 < ν) {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hD : ∀ r, 0 < r → r ≤ r₀ → ‖abB0 ν f r‖ ^ 2 ≤ 4 * ‖abA0 ν f r‖ ^ 2) :
    ∃ C, ∀ r, 0 < r → r ≤ r₀ → ‖abA0 ν f r‖ ^ 2 ≤ C * r ^ (2 * ν) := by
  set c₂ := 3 * ‖z‖ / ν
  set w : ℝ → ℝ := fun r => r ^ (-(2 * ν)) * Real.exp (c₂ / 2 * r ^ 2)
  set Ψ : ℝ → ℝ := fun r => ‖abA0 ν f r‖ ^ 2 * w r
  have hmono : MonotoneOn Ψ (Ioc 0 r₀) := by
    refine abMonotoneOn_of_hasDerivAt (convex_Ioc 0 r₀)
      (fun x hx => ((abA0_hasDerivAt hf hx.1).norm_sq).mul
        (abWeight_hasDerivAt (-(2 * ν)) (c₂ / 2) hx.1)) ?_
    intro r hr
    rw [interior_Ioc] at hr
    have hwr : 0 < w r := abWeight_pos _ _ hr.1
    have iA := abInner_bound (abA0 ν f r) (-(z * r * f r)) ((ν / r : ℝ) : ℂ)
    rw [Complex.ofReal_re, abNorm_zrf z hr.1] at iA
    obtain ⟨hup, _⟩ := abAB0_norm hν f r
    have hα := norm_nonneg (abA0 ν f r)
    have hβ := norm_nonneg (abB0 ν f r)
    have hb2 : ‖abB0 ν f r‖ ≤ 2 * ‖abA0 ν f r‖ := by
      have := hD r hr.1 hr.2.le
      nlinarith
    -- `ζ r ‖f‖ ≤ (c₂ r / 2) ‖a‖`
    have hτ : ‖z‖ * r * ‖f r‖ ≤ c₂ * r / 2 * ‖abA0 ν f r‖ := by
      have h3 : 2 * ν * ‖f r‖ ≤ 3 * ‖abA0 ν f r‖ := by linarith
      have : c₂ * r / 2 * ‖abA0 ν f r‖ = ‖z‖ * r / (2 * ν) * (3 * ‖abA0 ν f r‖) := by
        simp only [c₂]; field_simp
      rw [this]
      have h4 : ‖z‖ * r * ‖f r‖ = ‖z‖ * r / (2 * ν) * (2 * ν * ‖f r‖) := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left h3 (div_nonneg (mul_nonneg (norm_nonneg z) hr.1.le) (by linarith))
    have q := abs_le.1 iA
    have e : 2 * ν / r = 2 * (ν / r) := by ring
    have hp : (-(2 * ν)) / r + 2 * (c₂ / 2) * r = -(2 * (ν / r)) + c₂ * r := by ring
    show 0 ≤ 2 * inner ℝ (abA0 ν f r) (((ν / r : ℝ) : ℂ) * abA0 ν f r + -(z * r * f r)) * w r +
      ‖abA0 ν f r‖ ^ 2 * (w r * ((-(2 * ν)) / r + 2 * (c₂ / 2) * r))
    rw [hp]
    have hm := mul_le_mul_of_nonneg_left hτ hα
    have : 0 ≤ 2 * inner ℝ (abA0 ν f r) (((ν / r : ℝ) : ℂ) * abA0 ν f r + -(z * r * f r)) +
        ‖abA0 ν f r‖ ^ 2 * (-(2 * (ν / r)) + c₂ * r) := by nlinarith
    have := mul_nonneg this hwr.le
    linarith
  refine ⟨Ψ r₀, fun r hr hrr => ?_⟩
  have hle : Ψ r ≤ Ψ r₀ := hmono ⟨hr, hrr⟩ ⟨hr₀, le_rfl⟩ hrr
  have hge : r ^ (-(2 * ν)) ≤ w r := by
    have h1 : 1 ≤ Real.exp (c₂ / 2 * r ^ 2) := Real.one_le_exp (by positivity)
    have h2 : 0 < r ^ (-(2 * ν)) := Real.rpow_pos_of_pos hr _
    simp only [w]; nlinarith
  have h2 : r ^ (-(2 * ν)) * r ^ (2 * ν) = 1 := by
    rw [← Real.rpow_add hr]; simp
  have hA := sq_nonneg ‖abA0 ν f r‖
  have h3 : ‖abA0 ν f r‖ ^ 2 * r ^ (-(2 * ν)) ≤ Ψ r₀ :=
    le_trans (mul_le_mul_of_nonneg_left hge hA) hle
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr.le (2 * ν))
  rw [mul_assoc, h2, mul_one] at h4
  exact h4

/-- Proof-only: the boundary form `G = r f' f̄`. -/
noncomputable def abGC (f : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * deriv f r * star (f r)

/-- In the small cone at `0`, `Im (r f' f̄) → 0`. -/
theorem abNear0_G_tendsto {ν : ℝ} (hν : 0 < ν) {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hD : ∀ r, 0 < r → r ≤ r₀ → ‖abB0 ν f r‖ ^ 2 ≤ 4 * ‖abA0 ν f r‖ ^ 2) :
    Tendsto (fun r => (abGC f r).im) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := abNear0_small hν hf hr₀ hD
  have hbound : ∀ r, 0 < r → r ≤ r₀ → ‖(abGC f r).im‖ ≤ 9 / (4 * ν) * C * r ^ (2 * ν) := by
    intro r hr hrr
    obtain ⟨hup, _⟩ := abAB0_norm hν f r
    have hα := norm_nonneg (abA0 ν f r)
    have hβ := norm_nonneg (abB0 ν f r)
    have hb2 : ‖abB0 ν f r‖ ≤ 2 * ‖abA0 ν f r‖ := by
      have := hD r hr hrr; nlinarith
    have hF : 2 * ‖(r : ℂ) * deriv f r‖ ≤ ‖abA0 ν f r‖ + ‖abB0 ν f r‖ := by
      calc 2 * ‖(r : ℂ) * deriv f r‖ = ‖(2 : ℂ) * ((r : ℂ) * deriv f r)‖ := by
            rw [norm_mul]; norm_num
        _ = ‖abA0 ν f r + abB0 ν f r‖ := by rw [abAB0_F]
        _ ≤ _ := norm_add_le _ _
    have hG : ‖(abGC f r).im‖ ≤ ‖(r : ℂ) * deriv f r‖ * ‖f r‖ := by
      refine (Real.norm_eq_abs _ ▸ Complex.abs_im_le_norm _).trans (le_of_eq ?_)
      rw [abGC, norm_mul, norm_star]
    have hFn := norm_nonneg ((r : ℂ) * deriv f r)
    have hfn := norm_nonneg (f r)
    have h1 : ‖(r : ℂ) * deriv f r‖ * ‖f r‖ ≤ 9 / (4 * ν) * ‖abA0 ν f r‖ ^ 2 := by
      have e1 : ‖(r : ℂ) * deriv f r‖ ≤ 3 / 2 * ‖abA0 ν f r‖ := by linarith
      have e2 : ‖f r‖ ≤ 3 / (2 * ν) * ‖abA0 ν f r‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      calc ‖(r : ℂ) * deriv f r‖ * ‖f r‖ ≤ (3 / 2 * ‖abA0 ν f r‖) * (3 / (2 * ν) * ‖abA0 ν f r‖) :=
            mul_le_mul e1 e2 hfn (by positivity)
        _ = 9 / (4 * ν) * ‖abA0 ν f r‖ ^ 2 := by field_simp; ring
    have h2 := mul_le_mul_of_nonneg_left (hC r hr hrr) (by positivity : (0 : ℝ) ≤ 9 / (4 * ν))
    linarith
  have hlim : Tendsto (fun r : ℝ => 9 / (4 * ν) * C * r ^ (2 * ν)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => r ^ (2 * ν)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => r ^ (2 * ν)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (2 * ν))) :=
        ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 * ν)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rwa [Real.zero_rpow (by linarith)] at h
    simpa using this.const_mul (9 / (4 * ν) * C)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr using hbound r hr.1 hr.2.le

/-! ### Infinity at nonreal energy: `f ≈ e^{±κ r}` with `κ² = −z`, `Re κ > 0` -/

theorem abSqrt_exists {z : ℂ} (hz : z.im ≠ 0) : ∃ κ : ℂ, κ ^ 2 = -z ∧ 0 < κ.re := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-z) (by norm_num : 0 < 2)
  rcases lt_trichotomy w.re 0 with h | h | h
  · refine ⟨-w, by rw [neg_sq]; exact hw, ?_⟩
    rw [Complex.neg_re]; linarith
  · exfalso
    have := congrArg Complex.im hw
    simp only [sq, Complex.mul_im, h, zero_mul, mul_zero, add_zero, Complex.neg_im] at this
    exact hz (by linarith)
  · exact ⟨w, hw, h⟩

/-- Proof-only: `A = f' + κ f` (the growing component `e^{κ r}`). -/
noncomputable def abAI (κ : ℂ) (f : ℝ → ℂ) (r : ℝ) : ℂ := deriv f r + κ * f r

/-- Proof-only: `B = f' − κ f` (the decaying component `e^{−κ r}`). -/
noncomputable def abBI (κ : ℂ) (f : ℝ → ℂ) (r : ℝ) : ℂ := deriv f r - κ * f r

/-- Proof-only: the error term `ν² f / r² − f'/r`. -/
noncomputable def abEI (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r - deriv f r / (r : ℂ)

theorem abAI_hasDerivAt {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) {f : ℝ → ℂ} (hf : abSolC ν z 0 f)
    {r : ℝ} (hr : 0 < r) : HasDerivAt (abAI κ f) (κ * abAI κ f r + abEI ν f r) r := by
  obtain ⟨h1, h2⟩ := abSolC_hasDeriv hf le_rfl hr
  have e : abAI κ f = fun s => deriv f s + κ * f s := rfl
  rw [e]
  convert h2.add (h1.const_mul κ) using 1
  simp only [abEI]
  linear_combination (f r) * hκ

theorem abBI_hasDerivAt {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) {f : ℝ → ℂ} (hf : abSolC ν z 0 f)
    {r : ℝ} (hr : 0 < r) : HasDerivAt (abBI κ f) (-κ * abBI κ f r + abEI ν f r) r := by
  obtain ⟨h1, h2⟩ := abSolC_hasDeriv hf le_rfl hr
  have e : abBI κ f = fun s => deriv f s - κ * f s := rfl
  rw [e]
  convert h2.sub (h1.const_mul κ) using 1
  simp only [abEI]
  linear_combination (f r) * hκ

theorem abABI_norm {κ : ℂ} (hκ : κ ≠ 0) (f : ℝ → ℂ) (r : ℝ) :
    2 * ‖κ‖ * ‖f r‖ ≤ ‖abAI κ f r‖ + ‖abBI κ f r‖ ∧
      ‖abAI κ f r‖ - ‖abBI κ f r‖ ≤ 2 * ‖κ‖ * ‖f r‖ ∧
      2 * ‖deriv f r‖ ≤ ‖abAI κ f r‖ + ‖abBI κ f r‖ := by
  have e1 : 2 * ‖κ‖ * ‖f r‖ = ‖abAI κ f r - abBI κ f r‖ := by
    rw [show abAI κ f r - abBI κ f r = 2 * κ * f r by simp only [abAI, abBI]; ring]
    rw [norm_mul, norm_mul]; norm_num
  have e2 : 2 * ‖deriv f r‖ = ‖abAI κ f r + abBI κ f r‖ := by
    rw [show abAI κ f r + abBI κ f r = 2 * deriv f r by simp only [abAI, abBI]; ring]
    rw [norm_mul]; norm_num
  rw [e1, e2]
  exact ⟨norm_sub_le _ _, norm_sub_norm_le _ _, norm_add_le _ _⟩

/-- `‖ν² f/r² − f'/r‖ ≤ (M/r)(‖A‖ + ‖B‖)` for `r ≥ 1`, `M = ν²/(2‖κ‖) + 1/2`. -/
theorem abEI_bound {ν : ℝ} {κ : ℂ} (hκ : κ ≠ 0) (f : ℝ → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    ‖abEI ν f r‖ ≤ (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) / r * (‖abAI κ f r‖ + ‖abBI κ f r‖) := by
  obtain ⟨h1, _, h3⟩ := abABI_norm hκ f r
  have hr0 : 0 < r := by linarith
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  set S := ‖abAI κ f r‖ + ‖abBI κ f r‖
  have n1 : ‖(ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r‖ = ν ^ 2 / r ^ 2 * ‖f r‖ := by
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_pos hr0]
  have n2 : ‖deriv f r / (r : ℂ)‖ = ‖deriv f r‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hf1 : ‖f r‖ ≤ S / (2 * ‖κ‖) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hrr : 1 / r ^ 2 ≤ 1 / r := by
    rw [div_le_div_iff₀ (by positivity) hr0]; nlinarith
  calc ‖abEI ν f r‖ ≤ ν ^ 2 / r ^ 2 * ‖f r‖ + ‖deriv f r‖ / r := by
        rw [← n1, ← n2]; exact norm_sub_le _ _
    _ ≤ ν ^ 2 * (1 / r) * (S / (2 * ‖κ‖)) + (S / 2) / r := by
        gcongr
        · rw [div_eq_mul_one_div]; gcongr
        · linarith
    _ = (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) / r * S := by field_simp

/-- Derivatives of `‖A‖²`, `‖B‖²` with the inner-product bounds, for `r ≥ 1`. -/
theorem abInf_inner {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) (hκ0 : κ ≠ 0) {f : ℝ → ℂ}
    (hf : abSolC ν z 0 f) {r : ℝ} (hr : 1 ≤ r) :
    ∃ IA IB : ℝ, HasDerivAt (fun r => ‖abAI κ f r‖ ^ 2) (2 * IA) r ∧
      HasDerivAt (fun r => ‖abBI κ f r‖ ^ 2) (2 * IB) r ∧
      |IA - κ.re * ‖abAI κ f r‖ ^ 2| ≤ ‖abAI κ f r‖ *
        ((ν ^ 2 / (2 * ‖κ‖) + 1 / 2) / r * (‖abAI κ f r‖ + ‖abBI κ f r‖)) ∧
      |IB - (-κ.re) * ‖abBI κ f r‖ ^ 2| ≤ ‖abBI κ f r‖ *
        ((ν ^ 2 / (2 * ‖κ‖) + 1 / 2) / r * (‖abAI κ f r‖ + ‖abBI κ f r‖)) := by
  have hr0 : 0 < r := by linarith
  have hE := abEI_bound (ν := ν) hκ0 f hr
  refine ⟨_, _, (abAI_hasDerivAt hκ hf hr0).norm_sq, (abBI_hasDerivAt hκ hf hr0).norm_sq, ?_, ?_⟩
  · exact (abInner_bound _ _ _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
  · have := abInner_bound (abBI κ f r) (abEI ν f r) (-κ)
    rw [Complex.neg_re] at this
    exact this.trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))

theorem abInf_grow_alg {p ε α β Ia Ib : ℝ} (hε : 0 ≤ ε) (h9 : 9 * ε ≤ 2 * p)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hIa : |Ia - p * α ^ 2| ≤ α * (ε * (α + β)))
    (hIb : |Ib - -p * β ^ 2| ≤ β * (ε * (α + β))) : 0 ≤ 2 * Ia - 4 * (2 * Ib) := by
  have q1 := abs_le.1 hIa
  have q2 := abs_le.1 hIb
  have p1 := mul_nonneg hε (sq_nonneg (α - 2 * β))
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * p - 9 / 2 * ε)
    (by positivity : (0 : ℝ) ≤ α ^ 2 + 4 * β ^ 2)
  nlinarith

theorem abInf_decay_alg {p ε α β Ia Ib : ℝ} (hε : 0 ≤ ε) (h9 : 9 * ε ≤ 2 * p)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hIa : |Ia - p * α ^ 2| ≤ α * (ε * (α + β)))
    (hIb : |Ib - -p * β ^ 2| ≤ β * (ε * (α + β))) : 2 * Ib - 4 * (2 * Ia) ≤ 0 := by
  have q1 := abs_le.1 hIa
  have q2 := abs_le.1 hIb
  have p1 := mul_nonneg hε (sq_nonneg (β - 2 * α))
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * p - 9 / 2 * ε)
    (by positivity : (0 : ℝ) ≤ β ^ 2 + 4 * α ^ 2)
  nlinarith

/-- Standing hypotheses at infinity. -/
theorem abInf_eps {ν : ℝ} {κ : ℂ} {R r : ℝ} (hR1 : 1 ≤ R)
    (hR : 9 * (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) ≤ 2 * κ.re * R) (hr : R ≤ r) :
    0 ≤ (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) / r ∧
      9 * ((ν ^ 2 / (2 * ‖κ‖) + 1 / 2) / r) ≤ 2 * κ.re := by
  have hr0 : 0 < r := by linarith
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hr0]
  have hp : 0 ≤ 2 * κ.re * R := le_trans (by positivity) hR
  have : 0 ≤ κ.re := by nlinarith
  nlinarith

/-- **Growing cone**: `‖A‖² − 4‖B‖²` is increasing on `[R, ∞)`. -/
theorem abInf_grow {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) (hκ0 : κ ≠ 0) {f : ℝ → ℂ}
    (hf : abSolC ν z 0 f) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : 9 * (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) ≤ 2 * κ.re * R) :
    MonotoneOn (fun r => ‖abAI κ f r‖ ^ 2 - 4 * ‖abBI κ f r‖ ^ 2) (Ici R) := by
  have hd : ∀ r ∈ Ici R, ∃ d, HasDerivAt (fun r => ‖abAI κ f r‖ ^ 2 - 4 * ‖abBI κ f r‖ ^ 2) d r ∧
      0 ≤ d := by
    intro r hr
    obtain ⟨IA, IB, hA, hB, iA, iB⟩ := abInf_inner hκ hκ0 hf (le_trans hR1 hr)
    obtain ⟨hε, h9⟩ := abInf_eps hR1 hR hr
    exact ⟨_, hA.sub (hB.const_mul 4),
      abInf_grow_alg hε h9 (norm_nonneg _) (norm_nonneg _) iA iB⟩
  exact abMonotoneOn_of_exists (convex_Ici R) hd

/-- **Decaying cone**: `‖B‖² − 4‖A‖²` is decreasing on `[R, ∞)`. -/
theorem abInf_decayE {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) (hκ0 : κ ≠ 0) {f : ℝ → ℂ}
    (hf : abSolC ν z 0 f) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : 9 * (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) ≤ 2 * κ.re * R) :
    AntitoneOn (fun r => ‖abBI κ f r‖ ^ 2 - 4 * ‖abAI κ f r‖ ^ 2) (Ici R) := by
  have hd : ∀ r ∈ Ici R, ∃ d,
      HasDerivAt (fun r => -(‖abBI κ f r‖ ^ 2 - 4 * ‖abAI κ f r‖ ^ 2)) d r ∧ 0 ≤ d := by
    intro r hr
    obtain ⟨IA, IB, hA, hB, iA, iB⟩ := abInf_inner hκ hκ0 hf (le_trans hR1 hr)
    obtain ⟨hε, h9⟩ := abInf_eps hR1 hR hr
    refine ⟨_, (hB.sub (hA.const_mul 4)).neg, ?_⟩
    have := abInf_decay_alg hε h9 (norm_nonneg _) (norm_nonneg _) iA iB
    linarith
  have := abMonotoneOn_of_exists (convex_Ici R) hd
  intro a ha b hb hab
  have := this ha hb hab
  simp only at this
  linarith

/-- In the decaying cone, `‖B‖² ≤ C e^{−p r}` on `[R, ∞)`. -/
theorem abInf_decay {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) (hκ0 : κ ≠ 0) {f : ℝ → ℂ}
    (hf : abSolC ν z 0 f) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : 9 * (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) ≤ 2 * κ.re * R)
    (hE : ∀ r, R ≤ r → 4 * ‖abAI κ f r‖ ^ 2 ≤ ‖abBI κ f r‖ ^ 2) :
    ∃ C, ∀ r, R ≤ r → ‖abBI κ f r‖ ^ 2 ≤ C * Real.exp (-κ.re * r) := by
  set Ψ : ℝ → ℝ := fun r => -(‖abBI κ f r‖ ^ 2 * Real.exp (κ.re * r))
  have hd : ∀ r ∈ Ici R, ∃ d, HasDerivAt Ψ d r ∧ 0 ≤ d := by
    intro r hr
    obtain ⟨IA, IB, hA, hB, iA, iB⟩ := abInf_inner hκ hκ0 hf (le_trans hR1 hr)
    obtain ⟨hε, h9⟩ := abInf_eps hR1 hR hr
    have hexp : HasDerivAt (fun r => Real.exp (κ.re * r)) (Real.exp (κ.re * r) * κ.re) r := by
      simpa using ((hasDerivAt_id r).const_mul κ.re).exp
    refine ⟨_, (hB.mul hexp).neg, ?_⟩
    have hα := norm_nonneg (abAI κ f r)
    have hβ := norm_nonneg (abBI κ f r)
    have h2 : 2 * ‖abAI κ f r‖ ≤ ‖abBI κ f r‖ := by
      have := hE r hr; nlinarith
    have q := abs_le.1 iB
    set ε := (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) / r
    have hm : ‖abBI κ f r‖ * (ε * (‖abAI κ f r‖ + ‖abBI κ f r‖)) ≤
        3 / 2 * ε * ‖abBI κ f r‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : ‖abAI κ f r‖ + ‖abBI κ f r‖ ≤
        3 / 2 * ‖abBI κ f r‖) (mul_nonneg hβ hε)
      nlinarith
    have hkey : 2 * IB + κ.re * ‖abBI κ f r‖ ^ 2 ≤ 0 := by nlinarith
    have hex := Real.exp_pos (κ.re * r)
    have := mul_nonpos_of_nonpos_of_nonneg hkey hex.le
    nlinarith
  have hmono := abMonotoneOn_of_exists (convex_Ici R) hd
  refine ⟨‖abBI κ f R‖ ^ 2 * Real.exp (κ.re * R), fun r hr => ?_⟩
  have := hmono (Set.mem_Ici.2 le_rfl) hr hr
  simp only [Ψ] at this
  have h1 : ‖abBI κ f r‖ ^ 2 * Real.exp (κ.re * r) ≤ ‖abBI κ f R‖ ^ 2 * Real.exp (κ.re * R) := by
    linarith
  have h2 : Real.exp (κ.re * r) * Real.exp (-κ.re * r) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-κ.re * r)).le
  rw [mul_assoc, h2, mul_one] at h3
  exact h3

/-- Continuity of `r ↦ r ‖f r‖²` on `r > 0`. -/
theorem abSolC_cont {ν : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) :
    ContinuousOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0) := fun r hr =>
  (continuousAt_id.mul (((hf r hr).1.continuousAt.norm).pow 2)).continuousWithinAt

/-- A function bounded below by `c > 0` near `∞` is not integrable near `∞`. -/
theorem abNotIntegrable_const {F : ℝ → ℝ} {b c : ℝ} (hc : 0 < c) (hF : ∀ r, b < r → c ≤ F r) :
    ¬ IntegrableOn F (Ioi b) := by
  intro h
  have h2 : IntegrableOn (fun _ : ℝ => c) (Ioi b) := by
    refine Integrable.mono' h aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_pos hc]; exact hF r hr
  rw [integrableOn_const_iff] at h2
  rcases h2 with h2 | h2
  · simp at h2; linarith
  · simp at h2

/-- **Outside the decaying cone at one point `≥ R`, a solution is not `L²` near `∞`.** -/
theorem abInf_notL2 {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) (hκ0 : κ ≠ 0) {f : ℝ → ℂ}
    (hf : abSolC ν z 0 f) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : 9 * (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) ≤ 2 * κ.re * R) {r₁ : ℝ} (hr₁ : R ≤ r₁)
    (hD : 4 * ‖abBI κ f r₁‖ ^ 2 < ‖abAI κ f r₁‖ ^ 2) (b : ℝ) :
    ¬ IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi b) := by
  have hmono := abInf_grow hκ hκ0 hf hR1 hR
  set d := ‖abAI κ f r₁‖ ^ 2 - 4 * ‖abBI κ f r₁‖ ^ 2
  have hd : 0 < d := by linarith
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ0
  intro hI
  refine abNotIntegrable_const (b := max b r₁) (c := d / (16 * ‖κ‖ ^ 2)) (by positivity)
    (fun r hr => ?_) (hI.mono_set (Ioi_subset_Ioi (le_max_left _ _)))
  have hr1 : r₁ < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hle := hmono (show r₁ ∈ Ici R from hr₁) (show r ∈ Ici R from le_trans hr₁ hr1.le) hr1.le
  simp only at hle
  obtain ⟨_, hlow, _⟩ := abABI_norm hκ0 f r
  have hα := norm_nonneg (abAI κ f r)
  have hβ := norm_nonneg (abBI κ f r)
  have h2 : 2 * ‖abBI κ f r‖ ≤ ‖abAI κ f r‖ := by nlinarith
  have hfa : ‖abAI κ f r‖ ≤ 4 * ‖κ‖ * ‖f r‖ := by linarith
  have hsq : ‖abAI κ f r‖ ^ 2 ≤ 16 * ‖κ‖ ^ 2 * ‖f r‖ ^ 2 := by
    have := pow_le_pow_left₀ hα hfa 2; nlinarith
  have hf2 : d / (16 * ‖κ‖ ^ 2) ≤ ‖f r‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hr1' : 1 ≤ r := by linarith
  nlinarith [sq_nonneg ‖f r‖]

/-- **Decay in the decaying cone**: `L²` near `∞` and `Im (r f' f̄) → 0`. -/
theorem abInf_decay_conseq {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) (hκ0 : κ ≠ 0) (hp : 0 < κ.re)
    {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : 9 * (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) ≤ 2 * κ.re * R)
    (hE : ∀ r, R ≤ r → 4 * ‖abAI κ f r‖ ^ 2 ≤ ‖abBI κ f r‖ ^ 2) :
    IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi R) ∧
      Tendsto (fun r => (abGC f r).im) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := abInf_decay hκ hκ0 hf hR1 hR hE
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ0
  set p := κ.re
  -- `r e^{−p r} ≤ (2/p) e^{−p r/2}`
  have hre : ∀ r, 0 ≤ r → r * Real.exp (-p * r) ≤ 2 / p * Real.exp (-(p / 2) * r) := by
    intro r hr
    have h1 : p / 2 * r ≤ Real.exp (p / 2 * r) := by
      linarith [Real.add_one_le_exp (p / 2 * r)]
    have h2 : Real.exp (-p * r) = Real.exp (-(p / 2) * r) * Real.exp (-(p / 2) * r) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (p / 2 * r) * Real.exp (-(p / 2) * r) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [h2, div_mul_eq_mul_div, le_div_iff₀ hp]
    have h4 := Real.exp_pos (-(p / 2) * r)
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_pos h4 h4).le]
  have hC0 : 0 ≤ C := by
    have := hC R le_rfl
    have h := Real.exp_pos (-p * R)
    by_contra hneg; push Not at hneg
    nlinarith [sq_nonneg ‖abBI κ f R‖]
  have hbnd : ∀ r, R ≤ r → ‖f r‖ ^ 2 ≤ 9 / (16 * ‖κ‖ ^ 2) * (C * Real.exp (-p * r)) ∧
      ‖deriv f r‖ * ‖f r‖ ≤ 9 / (16 * ‖κ‖) * (C * Real.exp (-p * r)) := by
    intro r hr
    obtain ⟨hup, _, hd⟩ := abABI_norm hκ0 f r
    have hα := norm_nonneg (abAI κ f r)
    have hβ := norm_nonneg (abBI κ f r)
    have h2 : 2 * ‖abAI κ f r‖ ≤ ‖abBI κ f r‖ := by
      have := hE r hr; nlinarith
    have e1 : ‖f r‖ ≤ 3 / (4 * ‖κ‖) * ‖abBI κ f r‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have e2 : ‖deriv f r‖ ≤ 3 / 4 * ‖abBI κ f r‖ := by linarith
    have hB := hC r hr
    have hf0 := norm_nonneg (f r)
    constructor
    · calc ‖f r‖ ^ 2 ≤ (3 / (4 * ‖κ‖) * ‖abBI κ f r‖) ^ 2 := pow_le_pow_left₀ hf0 e1 2
        _ = 9 / (16 * ‖κ‖ ^ 2) * ‖abBI κ f r‖ ^ 2 := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
    · calc ‖deriv f r‖ * ‖f r‖ ≤ (3 / 4 * ‖abBI κ f r‖) * (3 / (4 * ‖κ‖) * ‖abBI κ f r‖) :=
            mul_le_mul e2 e1 hf0 (by positivity)
        _ = 9 / (16 * ‖κ‖) * ‖abBI κ f r‖ ^ 2 := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  constructor
  · have hint : IntegrableOn (fun r => 9 / (16 * ‖κ‖ ^ 2) * C * (2 / p) *
        Real.exp (-(p / 2) * r)) (Ioi R) :=
      (exp_neg_integrableOn_Ioi R (by linarith : 0 < p / 2)).const_mul _
    refine hint.mono' (((abSolC_cont hf).mono fun r (hr : r ∈ Ioi R) =>
      show r ∈ Ioi 0 from lt_of_lt_of_le (by linarith : (0 : ℝ) < R) (le_of_lt hr)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr' : R ≤ r := le_of_lt hr
    have hr0 : 0 ≤ r := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (hbnd r hr').1 hr0
    have h2 := mul_le_mul_of_nonneg_left (hre r hr0)
      (by positivity : (0 : ℝ) ≤ 9 / (16 * ‖κ‖ ^ 2) * C)
    nlinarith
  · have hlim : Tendsto (fun r : ℝ => 9 / (16 * ‖κ‖) * C * (2 / p) *
        Real.exp (-(p / 2) * r)) atTop (𝓝 0) := by
      have : Tendsto (fun r : ℝ => Real.exp (-(p / 2) * r)) atTop (𝓝 0) := by
        have := Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by linarith : -(p / 2) < 0))
        simpa [Function.comp_def] using this
      simpa using this.const_mul (9 / (16 * ‖κ‖) * C * (2 / p))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop R] with r hr
    have hr0 : 0 ≤ r := by linarith
    have hG : ‖(abGC f r).im‖ ≤ r * (‖deriv f r‖ * ‖f r‖) := by
      refine (Real.norm_eq_abs _ ▸ Complex.abs_im_le_norm _).trans (le_of_eq ?_)
      rw [abGC, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr0]
      ring
    have h1 := mul_le_mul_of_nonneg_left (hbnd r hr).2 hr0
    have h2 := mul_le_mul_of_nonneg_left (hre r hr0)
      (by positivity : (0 : ℝ) ≤ 9 / (16 * ‖κ‖) * C)
    nlinarith

/-! ### The decaying solution at infinity (Cantor intersection) and its uniqueness -/

theorem abComb_deriv {ν : ℝ} {z : ℂ} {f g : ℝ → ℂ} (hf : abSolC ν z 0 f) (hg : abSolC ν z 0 g)
    (c₁ c₂ : ℂ) {r : ℝ} (hr : 0 < r) :
    deriv (fun s => c₁ * f s + c₂ * g s) r = c₁ * deriv f r + c₂ * deriv g r :=
  ((((hf r hr).1.hasDerivAt).const_mul c₁).add (((hg r hr).1.hasDerivAt).const_mul c₂)).deriv

theorem abAI_comb {ν : ℝ} {z : ℂ} (κ : ℂ) {f g : ℝ → ℂ} (hf : abSolC ν z 0 f)
    (hg : abSolC ν z 0 g) (c₁ c₂ : ℂ) {r : ℝ} (hr : 0 < r) :
    abAI κ (fun s => c₁ * f s + c₂ * g s) r = c₁ * abAI κ f r + c₂ * abAI κ g r := by
  simp only [abAI, abComb_deriv hf hg c₁ c₂ hr]; ring

theorem abBI_comb {ν : ℝ} {z : ℂ} (κ : ℂ) {f g : ℝ → ℂ} (hf : abSolC ν z 0 f)
    (hg : abSolC ν z 0 g) (c₁ c₂ : ℂ) {r : ℝ} (hr : 0 < r) :
    abBI κ (fun s => c₁ * f s + c₂ * g s) r = c₁ * abBI κ f r + c₂ * abBI κ g r := by
  simp only [abBI, abComb_deriv hf hg c₁ c₂ hr]; ring

/-- Functions equal on `r > 0` have the same `A`, `B` there. -/
theorem abABI_congr {κ : ℂ} {f g : ℝ → ℂ} (hfg : ∀ r, 0 < r → f r = g r) {r : ℝ} (hr : 0 < r) :
    abAI κ f r = abAI κ g r ∧ abBI κ f r = abBI κ g r := by
  have hev : f =ᶠ[𝓝 r] g := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using hfg s hs
  refine ⟨?_, ?_⟩ <;> simp only [abAI, abBI, hev.deriv_eq, hfg r hr]

/-- Every solution on `r > 0` is a combination of the two fundamental solutions at `R`. -/
theorem abRep {ν : ℝ} {z : ℂ} {R : ℝ} (hR : 0 < R) {ϕ₁ ϕ₂ g : ℝ → ℂ} (h₁ : abSolC ν z 0 ϕ₁)
    (h₂ : abSolC ν z 0 ϕ₂) (e₁ : ϕ₁ R = 1) (e₁' : deriv ϕ₁ R = 0) (e₂ : ϕ₂ R = 0)
    (e₂' : deriv ϕ₂ R = 1) (hg : abSolC ν z 0 g) :
    ∀ r, 0 < r → g r = g R * ϕ₁ r + deriv g R * ϕ₂ r := by
  refine abSolC_unique_T ν z le_rfl hg (abSolC_comb _ _ h₁ h₂) hR (by simp [e₁, e₂]) ?_
  rw [abComb_deriv h₁ h₂ _ _ hR, e₁', e₂']; ring

/-- Nonzero `B` at one point means the solution is not identically zero. -/
theorem abSolC_ne_zero {κ : ℂ} {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hB : abBI κ f R ≠ 0) : ∃ r, 0 < r ∧ f r ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hev : f =ᶠ[𝓝 R] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hR] with s hs using hcon s hs
  apply hB
  simp [abBI, hev.deriv_eq, hcon R hR]

/-- **A decaying solution at infinity for nonreal `z`.** There are `κ` (`κ² = −z`, `Re κ > 0`),
`R ≥ 1` with the standing hypotheses, and a solution on `r > 0` with `‖B(R)‖ = 1` that stays in
the decaying cone `4‖A‖² ≤ ‖B‖²` on `[R, ∞)`. -/
theorem abInf_exists (ν : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    ∃ κ : ℂ, ∃ R : ℝ, ∃ f : ℝ → ℂ, κ ^ 2 = -z ∧ 0 < κ.re ∧ 1 ≤ R ∧
      9 * (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) ≤ 2 * κ.re * R ∧ abSolC ν z 0 f ∧
      ‖abBI κ f R‖ = 1 ∧ ∀ r, R ≤ r → 4 * ‖abAI κ f r‖ ^ 2 ≤ ‖abBI κ f r‖ ^ 2 := by
  obtain ⟨κ, hκ, hp⟩ := abSqrt_exists hz
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hp
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ0
  set M := ν ^ 2 / (2 * ‖κ‖) + 1 / 2
  set R := max 1 (9 * M / (2 * κ.re))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hR : 9 * M ≤ 2 * κ.re * R := by
    have : 9 * M / (2 * κ.re) ≤ R := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at this; linarith
  obtain ⟨ϕ₁, e₁, e₁', h₁⟩ := abSolC_global ν z hR0 1 0
  obtain ⟨ϕ₂, e₂, e₂', h₂⟩ := abSolC_global ν z hR0 0 1
  set S : ℂ × ℂ → ℝ → ℂ := fun w s => w.1 * ϕ₁ s + w.2 * ϕ₂ s
  have hS : ∀ w, abSolC ν z 0 (S w) := fun w => abSolC_comb _ _ h₁ h₂
  set Aw : ℂ × ℂ → ℝ → ℂ := fun w r => w.1 * abAI κ ϕ₁ r + w.2 * abAI κ ϕ₂ r
  set Bw : ℂ × ℂ → ℝ → ℂ := fun w r => w.1 * abBI κ ϕ₁ r + w.2 * abBI κ ϕ₂ r
  have hSA : ∀ w r, 0 < r → abAI κ (S w) r = Aw w r := fun w r hr =>
    abAI_comb κ h₁ h₂ w.1 w.2 hr
  have hSB : ∀ w r, 0 < r → abBI κ (S w) r = Bw w r := fun w r hr =>
    abBI_comb κ h₁ h₂ w.1 w.2 hr
  have hAR : ∀ w : ℂ × ℂ, Aw w R = w.1 * κ + w.2 := fun w => by
    simp only [Aw, abAI, e₁, e₁', e₂, e₂']; ring
  have hBR : ∀ w : ℂ × ℂ, Bw w R = w.2 - w.1 * κ := fun w => by
    simp only [Bw, abBI, e₁, e₁', e₂, e₂']; ring
  have hcA : ∀ r, Continuous fun w : ℂ × ℂ => Aw w r := fun r =>
    (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  have hcB : ∀ r, Continuous fun w : ℂ × ℂ => Bw w r := fun r =>
    (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  set K : ℕ → Set (ℂ × ℂ) := fun n =>
    {w | ‖Bw w R‖ = 1 ∧ 4 * ‖Aw w (R + n)‖ ^ 2 ≤ ‖Bw w (R + n)‖ ^ 2}
  -- antitone cone quantity, transported to `Aw`, `Bw`
  have hanti : ∀ w : ℂ × ℂ, ∀ r s, R ≤ r → r ≤ s →
      ‖Bw w s‖ ^ 2 - 4 * ‖Aw w s‖ ^ 2 ≤ ‖Bw w r‖ ^ 2 - 4 * ‖Aw w r‖ ^ 2 := by
    intro w r s hr hs
    have := abInf_decayE hκ hκ0 (hS w) hR1 hR (show r ∈ Ici R from hr)
      (show s ∈ Ici R from le_trans hr hs) hs
    simp only at this
    rwa [hSA w r (by linarith), hSB w r (by linarith), hSA w s (by linarith),
      hSB w s (by linarith)] at this
  have hclosed : ∀ n, IsClosed (K n) := fun n =>
    (isClosed_eq (hcB R).norm continuous_const).inter
      (isClosed_le (continuous_const.mul ((hcA _).norm.pow 2)) ((hcB _).norm.pow 2))
  have hdec : ∀ n, K (n + 1) ⊆ K n := by
    intro n w hw
    refine ⟨hw.1, ?_⟩
    have := hanti w (R + n) (R + (n + 1 : ℕ)) (by have := n.cast_nonneg (α := ℝ); linarith)
      (by push_cast; linarith)
    have h2 := hw.2
    linarith
  have hcpt : IsCompact (K 0) := by
    refine Metric.isCompact_of_isClosed_isBounded (hclosed 0)
      (isBounded_iff_forall_norm_le.2 ⟨3 / 4 + 3 / (4 * ‖κ‖), fun w hw => ?_⟩)
    obtain ⟨h1, h2⟩ := hw
    simp only [Nat.cast_zero, add_zero] at h2
    rw [hAR, hBR] at h2; rw [hBR] at h1
    have hA : ‖w.1 * κ + w.2‖ ≤ 1 / 2 := by
      have := norm_nonneg (w.1 * κ + w.2); nlinarith
    have hw2 : ‖w.2‖ ≤ 3 / 4 := by
      have e : (2 : ℂ) * w.2 = (w.1 * κ + w.2) + (w.2 - w.1 * κ) := by ring
      have := congrArg norm e
      rw [norm_mul] at this; norm_num at this
      have := norm_add_le (w.1 * κ + w.2) (w.2 - w.1 * κ)
      linarith
    have hw1 : ‖w.1‖ ≤ 3 / (4 * ‖κ‖) := by
      have e : (2 : ℂ) * (w.1 * κ) = (w.1 * κ + w.2) - (w.2 - w.1 * κ) := by ring
      have := congrArg norm e
      rw [norm_mul, norm_mul] at this; norm_num at this
      have := norm_sub_le (w.1 * κ + w.2) (w.2 - w.1 * κ)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have : 0 ≤ (3 : ℝ) / 4 := by norm_num
      linarith
    · have : 0 ≤ 3 / (4 * ‖κ‖) := by positivity
      linarith
  have hne : ∀ n, (K n).Nonempty := by
    intro n
    have hRn : 0 < R + n := by have := n.cast_nonneg (α := ℝ); linarith
    obtain ⟨ψ, hψ0, hψ1, hψ⟩ := abSolC_global ν z hRn (-(1 / (2 * κ))) (1 / 2)
    have hA0 : abAI κ ψ (R + n) = 0 := by
      simp only [abAI, hψ0, hψ1]; field_simp; ring
    have hB0 : abBI κ ψ (R + n) = 1 := by
      simp only [abBI, hψ0, hψ1]; field_simp; ring
    set w₀ : ℂ × ℂ := (ψ R, deriv ψ R)
    have hrep := abRep hR0 h₁ h₂ e₁ e₁' e₂ e₂' hψ
    have hψS : ∀ r, 0 < r → ψ r = S w₀ r := hrep
    have hAψ : ∀ r, 0 < r → abAI κ ψ r = Aw w₀ r := fun r hr => by
      rw [(abABI_congr hψS hr).1, hSA w₀ r hr]
    have hBψ : ∀ r, 0 < r → abBI κ ψ r = Bw w₀ r := fun r hr => by
      rw [(abABI_congr hψS hr).2, hSB w₀ r hr]
    have hEn : 4 * ‖Aw w₀ (R + n)‖ ^ 2 ≤ ‖Bw w₀ (R + n)‖ ^ 2 := by
      rw [← hAψ _ hRn, ← hBψ _ hRn, hA0, hB0]; norm_num
    have hBR1 : 1 ≤ ‖Bw w₀ R‖ := by
      have := hanti w₀ R (R + n) le_rfl (by have := n.cast_nonneg (α := ℝ); linarith)
      rw [← hAψ _ hRn, ← hBψ _ hRn, hA0, hB0] at this
      norm_num at this
      have h0 := norm_nonneg (Bw w₀ R)
      nlinarith [sq_nonneg ‖Aw w₀ R‖]
    set l : ℝ := ‖Bw w₀ R‖⁻¹
    have hl : 0 < l := by positivity
    refine ⟨((l : ℂ) * w₀.1, (l : ℂ) * w₀.2), ?_, ?_⟩
    · have : Bw ((l : ℂ) * w₀.1, (l : ℂ) * w₀.2) R = (l : ℂ) * Bw w₀ R := by
        simp only [Bw]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      exact inv_mul_cancel₀ (by linarith)
    · have e1 : Aw ((l : ℂ) * w₀.1, (l : ℂ) * w₀.2) (R + n) = (l : ℂ) * Aw w₀ (R + n) := by
        simp only [Aw]; ring
      have e2 : Bw ((l : ℂ) * w₀.1, (l : ℂ) * w₀.2) (R + n) = (l : ℂ) * Bw w₀ (R + n) := by
        simp only [Bw]; ring
      rw [e1, e2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      nlinarith [sq_nonneg l]
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hdec hne
    hcpt hclosed
  rw [mem_iInter] at hw
  refine ⟨κ, R, S w, hκ, hp, hR1, hR, hS w, ?_, ?_⟩
  · rw [hSB w R hR0]; exact (hw 0).1
  · intro r hr
    set n := ⌈r - R⌉₊
    have hn : r ≤ R + n := by have := Nat.le_ceil (r - R); linarith
    have h1 := hanti w r (R + n) hr hn
    have h2 := (hw n).2
    rw [hSA w r (by linarith), hSB w r (by linarith)]
    linarith

/-- **Uniqueness at infinity**: a solution that is `L²` near `∞` is a multiple of the decaying
solution. -/
theorem abInf_unique {ν : ℝ} {z κ : ℂ} (hκ : κ ^ 2 = -z) (hκ0 : κ ≠ 0) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : 9 * (ν ^ 2 / (2 * ‖κ‖) + 1 / 2) ≤ 2 * κ.re * R) {f g : ℝ → ℂ}
    (hf : abSolC ν z 0 f) (hB : abBI κ f R ≠ 0)
    (hfL : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi R)) (hg : abSolC ν z 0 g)
    (hgL : ∃ b, IntegrableOn (fun r => r * ‖g r‖ ^ 2) (Ioi b)) :
    ∃ c : ℂ, ∀ r, 0 < r → g r = c * f r := by
  obtain ⟨b, hb⟩ := hgL
  have hR0 : 0 < R := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = abBI κ g R / abBI κ f R := ⟨_, rfl⟩
  set h : ℝ → ℂ := fun s => 1 * g s + (-c) * f s
  have hh : abSolC ν z 0 h := abSolC_comb _ _ hg hf
  have hBh : abBI κ h R = 0 := by
    rw [abBI_comb κ hg hf _ _ hR0, hc]; field_simp; ring
  have hAh : abAI κ h R = 0 := by
    by_contra hA
    have hD : 4 * ‖abBI κ h R‖ ^ 2 < ‖abAI κ h R‖ ^ 2 := by
      rw [hBh, norm_zero]; have := norm_pos_iff.2 hA; nlinarith
    apply abInf_notL2 hκ hκ0 hh hR1 hR le_rfl hD (max b R)
    set m := max b R
    have hm0 : 0 < m := lt_of_lt_of_le hR0 (le_max_right _ _)
    have hgi : IntegrableOn (fun r => r * ‖g r‖ ^ 2) (Ioi m) :=
      hb.mono_set (Ioi_subset_Ioi (le_max_left _ _))
    have hfi : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi m) :=
      hfL.mono_set (Ioi_subset_Ioi (le_max_right _ _))
    refine ((hgi.const_mul 2).add (hfi.const_mul (2 * ‖c‖ ^ 2))).mono'
      (((abSolC_cont hh).mono fun r (hr : r ∈ Ioi m) =>
        show r ∈ Ioi 0 from lt_trans hm0 hr).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 ≤ r := (lt_trans hm0 hr).le
    have hn : ‖h r‖ ≤ ‖g r‖ + ‖c‖ * ‖f r‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul]
    have hsq : ‖h r‖ ^ 2 ≤ 2 * ‖g r‖ ^ 2 + 2 * ‖c‖ ^ 2 * ‖f r‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖g r‖ - ‖c‖ * ‖f r‖)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hsq hr0
    simp only [Pi.add_apply]
    nlinarith
  obtain ⟨h1, _, h3⟩ := abABI_norm hκ0 h R
  rw [hAh, hBh, norm_zero] at h1 h3
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ0
  have hz0 : h R = 0 := by
    have : ‖h R‖ = 0 := by nlinarith [norm_nonneg (h R)]
    exact norm_eq_zero.1 this
  have hz1 : deriv h R = 0 := by
    have : ‖deriv h R‖ = 0 := by nlinarith [norm_nonneg (deriv h R)]
    exact norm_eq_zero.1 this
  refine ⟨c, fun r hr => ?_⟩
  have := abSolC_eq_zero hh hR0 hz0 hz1 r hr
  simp only [h] at this
  linear_combination this

/-! ### `ν < 1`: every solution is `L²` at the puncture -/

theorem abL2_near0 {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ν < 1) {z : ℂ} {f : ℝ → ℂ}
    (hf : abSolC ν z 0 f) : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioc 0 1) := by
  obtain ⟨C, hC⟩ := abCrude_bound hf one_pos
  refine abIntegrableOn_of_bound (abSolC_cont hf) (s := -ν ^ 2) (K := C) (by nlinarith) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hr0 := hr.1
  have hb := hC r hr0 hr.2.le
  have e : r ^ (-ν ^ 2) = r * r ^ (-(1 + ν ^ 2)) := by
    rw [show -ν ^ 2 = 1 + -(1 + ν ^ 2) by ring, Real.rpow_add hr0, Real.rpow_one]
  rw [abs_of_nonneg (by positivity), e]
  have := mul_le_mul_of_nonneg_left hb hr0.le
  nlinarith [sq_nonneg ‖(r : ℂ) * deriv f r‖]

/-! ### `ν ≥ 1`: a solution in the shrinking cone at `0` -/

theorem abR0_small {ν : ℝ} (hν : 0 < ν) (z : ℂ) :
    0 < min 1 (ν / (‖z‖ + 1)) ∧ 9 * ‖z‖ * (min 1 (ν / (‖z‖ + 1))) ^ 2 ≤ 8 * ν ^ 2 := by
  have hz := norm_nonneg z
  refine ⟨lt_min one_pos (by positivity), ?_⟩
  set r₀ := min 1 (ν / (‖z‖ + 1))
  have h0 : 0 < r₀ := lt_min one_pos (by positivity)
  have h1 : r₀ * (‖z‖ + 1) ≤ ν := by
    have := min_le_right 1 (ν / (‖z‖ + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  have h2 : (r₀ * (‖z‖ + 1)) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [sq_nonneg r₀, mul_nonneg hz (sq_nonneg r₀)]

/-- For `ν ≥ 1`, a solution that is `L²` near `0` lies in the small cone near `0`. -/
theorem abNear0_L2_small {ν : ℝ} (hν : 1 ≤ ν) {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f)
    {ε : ℝ} (hε : 0 < ε) (hL : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioc 0 ε)) :
    ∀ r, 0 < r → r ≤ min ε (min 1 (ν / (‖z‖ + 1))) →
      ‖abB0 ν f r‖ ^ 2 ≤ 4 * ‖abA0 ν f r‖ ^ 2 := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨_, hsm⟩ := abR0_small hν0 z
  intro r₁ hr₁ hr₁0
  by_contra hcon
  push Not at hcon
  have hsm1 : 9 * ‖z‖ * r₁ ^ 2 ≤ 8 * ν ^ 2 := by
    have := pow_le_pow_left₀ hr₁.le (hr₁0.trans (min_le_right _ _)) 2
    nlinarith [norm_nonneg z]
  obtain ⟨c, hc, hlow⟩ := abNear0_big hν0 hf hr₁ hsm1 hcon
  refine abNotIntegrableOn_loc (s := 1 - 2 * ν) (c := c) (by linarith) hc ?_ hr₁
    (hL.mono_set (Ioc_subset_Ioc le_rfl (hr₁0.trans (min_le_left _ _))))
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  have hr0 := hr.1
  have e : r ^ (1 - 2 * ν) = r * r ^ (-(2 * ν)) := by
    rw [show 1 - 2 * ν = 1 + -(2 * ν) by ring, Real.rpow_add hr0, Real.rpow_one]
  rw [abs_of_nonneg (by positivity), e]
  have := mul_le_mul_of_nonneg_left (hlow r hr0 hr.2.le) hr0.le
  linarith

/-! ### The boundary form `Im (r f' f̄)` -/

theorem abGC_im_hasDerivAt {ν : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : abSolC ν z 0 f) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (fun r => (abGC f r).im) (-(z.im * (r * ‖f r‖ ^ 2))) r := by
  obtain ⟨h1, _⟩ := abSolC_hasDeriv hf le_rfl hr
  have hF := abSolC_hasDeriv_F hf hr
  have hG := hF.mul h1.star
  have m1 : f r * star (f r) = ((‖f r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have m2 : deriv f r * star (deriv f r) = ((‖deriv f r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e : ((ν : ℂ) ^ 2 / (r : ℂ) - z * r) * f r * star (f r) +
      (r : ℂ) * deriv f r * star (deriv f r) =
      ((ν ^ 2 / r * ‖f r‖ ^ 2 + r * ‖deriv f r‖ ^ 2 : ℝ) : ℂ) -
        z * ((r * ‖f r‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc ((ν : ℂ) ^ 2 / (r : ℂ) - z * r), m1, mul_assoc (r : ℂ), m2]
    push_cast; ring
  have hIm := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt r hG
  rw [e] at hIm
  have hfun : (fun r => (abGC f r).im) =
      ⇑Complex.imCLM ∘ (fun x : ℝ => (x : ℂ) * deriv f x * star (f x)) := by
    funext x; simp [abGC]
  rw [hfun]
  convert hIm using 1
  rw [Complex.imCLM_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **No `L²` solution for `ν ≥ 1`, `Im z ≠ 0`.** -/
theorem abNoL2 {ν : ℝ} (hν : 1 ≤ ν) {z : ℂ} (hz : z.im ≠ 0) {f : ℝ → ℂ} (hf : abSolC ν z 0 f)
    (hL : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0)) : ∀ r, 0 < r → f r = 0 := by
  have hν0 : 0 < ν := by linarith
  -- the puncture
  have hsmall := abNear0_L2_small hν hf one_pos (hL.mono_set Ioc_subset_Ioi_self)
  obtain ⟨hr00, _⟩ := abR0_small hν0 z
  have hT0 : Tendsto (fun r => (abGC f r).im) (𝓝[>] 0) (𝓝 0) :=
    abNear0_G_tendsto hν0 hf (lt_min one_pos hr00) hsmall
  -- infinity
  obtain ⟨κ, R, ϕ, hκ, hp, hR1, hR, hϕ, hϕB, hϕE⟩ := abInf_exists ν z hz
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hp
  obtain ⟨hϕL, _⟩ := abInf_decay_conseq hκ hκ0 hp hϕ hR1 hR hϕE
  obtain ⟨c, hc⟩ := abInf_unique hκ hκ0 hR1 hR hϕ (by rw [← norm_ne_zero_iff, hϕB]; norm_num)
    hϕL hf ⟨0, hL⟩
  have hfE : ∀ r, R ≤ r → 4 * ‖abAI κ f r‖ ^ 2 ≤ ‖abBI κ f r‖ ^ 2 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hcz : abSolC ν z 0 (fun s => c * ϕ s + 0 * ϕ s) := abSolC_comb _ _ hϕ hϕ
    have hfe : ∀ s, 0 < s → f s = (fun s => c * ϕ s + 0 * ϕ s) s := fun s hs => by
      simp [hc s hs]
    obtain ⟨eA, eB⟩ := abABI_congr (κ := κ) hfe hr0
    rw [eA, eB, abAI_comb κ hϕ hϕ _ _ hr0, abBI_comb κ hϕ hϕ _ _ hr0]
    simp only [zero_mul, add_zero, norm_mul]
    have := hϕE r hr
    nlinarith [sq_nonneg ‖c‖]
  obtain ⟨_, hTinf⟩ := abInf_decay_conseq hκ hκ0 hp hf hR1 hR hfE
  -- monotonicity of `H = Im z · Im G`
  set H : ℝ → ℝ := fun r => z.im * (abGC f r).im
  have hHd : ∀ r, 0 < r → HasDerivAt H (z.im * -(z.im * (r * ‖f r‖ ^ 2))) r := fun r hr =>
    (abGC_im_hasDerivAt hf hr).const_mul z.im
  have hanti : ∀ a b, 0 < a → a ≤ b → H b ≤ H a := by
    have := @abMonotoneOn_of_hasDerivAt (Ioi (0 : ℝ)) (convex_Ioi (0 : ℝ)) (fun r => -H r) _
      (fun x hx => (hHd x hx).neg) (fun x hx => by
        rw [interior_Ioi] at hx
        have : 0 ≤ z.im ^ 2 * (x * ‖f x‖ ^ 2) := by
          have := (mem_Ioi.1 hx).le; positivity
        show 0 ≤ -(z.im * -(z.im * (x * ‖f x‖ ^ 2)))
        nlinarith)
    intro a b ha hab
    have := this ha (lt_of_lt_of_le ha hab) hab
    simp only at this
    linarith
  have hH0 : ∀ r, 0 < r → H r = 0 := by
    intro r hr
    have hTa : Tendsto H (𝓝[>] 0) (𝓝 0) := by simpa [H] using hT0.const_mul z.im
    have hTb : Tendsto H atTop (𝓝 0) := by simpa [H] using hTinf.const_mul z.im
    have h1 : H r ≤ 0 := ge_of_tendsto hTa (by
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs using hanti s r hs.1 hs.2.le)
    have h2 : 0 ≤ H r := le_of_tendsto hTb (by
      filter_upwards [eventually_ge_atTop r] with s hs using hanti r s hr hs)
    linarith
  intro r hr
  have hev : H =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using hH0 s hs
  have h0 := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  have := (hHd r hr).unique h0
  have hz2 : 0 < z.im ^ 2 := by positivity
  have : r * ‖f r‖ ^ 2 = 0 := by
    have : z.im ^ 2 * (r * ‖f r‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h)

/-! ### Numbered results -/

/-- **QA-11.13 (proposed). Complex energy: global existence and uniqueness.** For every real
`ν` and complex `z`, every initial value problem `f(r₀) = p`, `f'(r₀) = q` at `r₀ > 0` for the
complex-valued channel equation `−r² f'' − r f' + ν² f = z r² f` has a solution on all of
`r > 0`; and two solutions on `(T, ∞)`, `T ≥ 0`, with the same value and derivative at one point
agree on `(T, ∞)`. -/
theorem ab_channel_complex_global_existence (ν : ℝ) (z : ℂ) :
    (∀ r₀ : ℝ, 0 < r₀ → ∀ p q : ℂ, ∃ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) ∧ f r₀ = p ∧ deriv f r₀ = q) ∧
    (∀ T, 0 ≤ T → ∀ f g : ℝ → ℂ,
      (∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) →
      (∀ r, T < r → DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ (deriv g) r ∧
        abRadialKineticC ν g r = z * (r : ℂ) ^ 2 * g r) →
      ∀ r₁, T < r₁ → f r₁ = g r₁ → deriv f r₁ = deriv g r₁ → ∀ r, T < r → f r = g r) := by
  refine ⟨fun r₀ hr₀ p q => ?_, fun T hT f g hf hg r₁ hr₁ h0 h1 =>
    abSolC_unique_T ν z hT hf hg hr₁ h0 h1⟩
  obtain ⟨f, h1, h2, h3⟩ := abSolC_global ν z hr₀ p q
  exact ⟨f, h3, h1, h2⟩

/-- **QA-11.14 (proposed). Limit point at `∞` at nonreal energy.** For every real `ν` and every
`z` with `Im z ≠ 0` there is a nonzero solution of the channel equation on `r > 0` that is in
`L²((b, ∞), r dr)` for some `b`, and every solution on `r > 0` that is square-integrable near `∞`
is a complex multiple of it: exactly one solution up to scalars is `L²` near `∞`. -/
theorem ab_channel_limit_point_infty_complex (ν : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    ∃ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) ∧
      (∃ r, 0 < r ∧ f r ≠ 0) ∧
      (∃ b : ℝ, IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi b)) ∧
      ∀ g : ℝ → ℂ,
        (∀ r, 0 < r → DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ (deriv g) r ∧
          abRadialKineticC ν g r = z * (r : ℂ) ^ 2 * g r) →
        (∃ b : ℝ, IntegrableOn (fun r => r * ‖g r‖ ^ 2) (Ioi b)) →
        ∃ c : ℂ, ∀ r, 0 < r → g r = c * f r := by
  obtain ⟨κ, R, f, hκ, hp, hR1, hR, hf, hB, hE⟩ := abInf_exists ν z hz
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hp
  have hB0 : abBI κ f R ≠ 0 := by rw [← norm_ne_zero_iff, hB]; norm_num
  obtain ⟨hL, _⟩ := abInf_decay_conseq hκ hκ0 hp hf hR1 hR hE
  exact ⟨f, hf, abSolC_ne_zero (by linarith) hB0, ⟨R, hL⟩,
    fun g hg hgL => abInf_unique hκ hκ0 hR1 hR hf hB0 hL hg hgL⟩

/-- **QA-11.15 (proposed). Limit circle at the puncture at every complex energy.** For real
`ν ≥ 0` and every complex `z`: every solution of the channel equation on `r > 0` lies in
`L²((0, 1], r dr)` if and only if `ν < 1`. -/
theorem ab_channel_limit_circle_complex (ν : ℝ) (hν : 0 ≤ ν) (z : ℂ) :
    (∀ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) →
      IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioc 0 1)) ↔ ν < 1 := by
  constructor
  · intro hall
    by_contra hge
    push Not at hge
    have hν0 : 0 < ν := by linarith
    obtain ⟨hr0, _⟩ := abR0_small hν0 z
    set r₀ := min 1 (ν / (‖z‖ + 1))
    obtain ⟨f, hf0, hf1, hf⟩ := abSolC_global ν z hr0 (-(1 / (2 * ν))) (1 / (2 * r₀))
    have hs := abNear0_L2_small hge hf one_pos (hall f hf) r₀ hr0
      (le_min (min_le_left _ _) le_rfl)
    have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν0.ne'
    have hA : abA0 ν f r₀ = 0 := by
      simp only [abA0, hf0, hf1]; field_simp; ring
    have hBv : abB0 ν f r₀ = 1 := by
      simp only [abB0, hf0, hf1]; field_simp; ring
    rw [hA, hBv] at hs
    norm_num at hs
  · intro hlt f hf
    exact abL2_near0 hν hlt hf

/-- **QA-11.16 (proposed). Deficiency indices of each channel, as a solution-space statement.**
For real `ν ≥ 0` and `Im z ≠ 0` (in particular `z = ±i`): a nonzero solution of the channel
equation on `r > 0` lying in `L²((0, ∞), r dr)` exists if and only if `ν < 1`; and any two such
solutions are proportional. So the space of `L²((0, ∞), r dr)` solutions at energy `z` has
dimension `1` for `ν < 1` and `0` for `ν ≥ 1` (deficiency indices `(1, 1)` and `(0, 0)` of the
minimal channel operator, read through the von Neumann definition; the operator itself is not
formalized). -/
theorem ab_channel_deficiency_indices (ν : ℝ) (hν : 0 ≤ ν) (z : ℂ) (hz : z.im ≠ 0) :
    ((∃ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) ∧
      (∃ r, 0 < r ∧ f r ≠ 0) ∧ IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0)) ↔ ν < 1) ∧
    (∀ f g : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ (deriv g) r ∧
        abRadialKineticC ν g r = z * (r : ℂ) ^ 2 * g r) →
      (∃ r, 0 < r ∧ f r ≠ 0) →
      IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0) →
      IntegrableOn (fun r => r * ‖g r‖ ^ 2) (Ioi 0) →
      ∃ c : ℂ, ∀ r, 0 < r → g r = c * f r) := by
  obtain ⟨κ, R, ϕ, hκ, hp, hR1, hR, hϕ, hϕB, hϕE⟩ := abInf_exists ν z hz
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hp
  have hB0 : abBI κ ϕ R ≠ 0 := by rw [← norm_ne_zero_iff, hϕB]; norm_num
  obtain ⟨hϕL, _⟩ := abInf_decay_conseq hκ hκ0 hp hϕ hR1 hR hϕE
  refine ⟨⟨fun ⟨f, hf, ⟨r, hr, hfr⟩, hL⟩ => ?_, fun hlt => ?_⟩, ?_⟩
  · by_contra hge
    push Not at hge
    exact hfr (abNoL2 hge hz hf hL r hr)
  · refine ⟨ϕ, hϕ, abSolC_ne_zero (by linarith) hB0, ?_⟩
    have h1 := abL2_near0 hν hlt hϕ
    have h2 : IntegrableOn (fun r => r * ‖ϕ r‖ ^ 2) (Icc 1 R) :=
      ((abSolC_cont hϕ).mono fun r (hr : r ∈ Icc 1 R) =>
        show r ∈ Ioi 0 from lt_of_lt_of_le one_pos hr.1).integrableOn_Icc
    refine ((h1.union h2).union hϕL).mono_set fun r (hr : 0 < r) => ?_
    rcases le_or_gt r 1 with h | h
    · exact Or.inl (Or.inl ⟨hr, h⟩)
    · rcases le_or_gt r R with h' | h'
      · exact Or.inl (Or.inr ⟨h.le, h'⟩)
      · exact Or.inr h'
  · intro f g hf hg ⟨r₀, hr₀, hfr₀⟩ hfL hgL
    obtain ⟨c₁, hc₁⟩ := abInf_unique hκ hκ0 hR1 hR hϕ hB0 hϕL hf ⟨0, hfL⟩
    obtain ⟨c₂, hc₂⟩ := abInf_unique hκ hκ0 hR1 hR hϕ hB0 hϕL hg ⟨0, hgL⟩
    have hc₁0 : c₁ ≠ 0 := fun h => hfr₀ (by rw [hc₁ r₀ hr₀, h, zero_mul])
    refine ⟨c₂ / c₁, fun r hr => ?_⟩
    rw [hc₂ r hr, hc₁ r hr]
    field_simp

end Coelestis.AdvancedQuantum
