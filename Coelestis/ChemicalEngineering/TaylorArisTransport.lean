import Coelestis.ChemicalEngineering.TaylorArisMoments
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Taylor–Aris dispersion: radial moment equations from the transport equation (CE-12)

This module derives Aris's radial moment equations, which `TaylorArisMoments` takes as the
inputs `TaylorArisRadialMoment`, from the advection–diffusion equation for the concentration.

Setting. A passive solute with molecular diffusivity `D` is carried by steady Poiseuille flow
`u(s) = U + U (1 - 2 s)` in a straight circular tube of radius `a`. The concentration is
`c(t, x, s)`, with axial coordinate `x ∈ ℝ` and squared normalized radius `s = (r / a)² ∈ [0, 1]`.
Since `(1/r) ∂_r (r ∂_r c) = (4 / a²) ∂ₛ (s ∂ₛ c)`, the transport equation
`∂ₜ c + u ∂ₓ c = D (Δ_r c + ∂ₓ² c)` reads, in these variables,
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` with `κ = 4 D / a²`; the theorems are stated in
this form (the change of variables `r ↦ s` itself is not formalized). The wall is impermeable,
`∂ₛ c = 0` at `s = 1`.

Assumptions, collected in `TaylorArisAxialSolution`, for `t > 0`:
* classical derivatives: `∂ₜ c`, `∂ₓ c`, `∂ₓ² c` for `s ∈ [0, 1]`, and `∂ₛ c` and the radial
  flux derivative `∂ₛ (s ∂ₛ c)` for `s ∈ (0, 1)`, with the transport equation there;
* `c` and `∂ₜ c` continuous in `(t, s)` on `(0, ∞) × [0, 1]` for each `x`, `∂ₛ c` continuous in
  `s` on `[0, 1]`, and `∂ₜ c`, `∂ₛ c`, `∂ₛ (s ∂ₛ c)` measurable in `x`;
* the no-flux wall condition `∂ₛ c(t, x, 1) = 0`;
* axial decay, locally uniform in time: for `0 < T₁` there is an integrable `g(x)` with
  `(1 + x²) |f(t, x, s)| ≤ g(x)` for `t ∈ [T₁, T₂]` and each of `f = c, ∂ₜ c, ∂ₓ c, ∂ₓ² c, ∂ₛ c`
  (on `s ∈ [0, 1]`) and `f = ∂ₛ (s ∂ₛ c)` (on `s ∈ (0, 1)`).
The decay bound justifies differentiation under the axial integral (dominated convergence) and
makes every boundary term at `x = ±∞` in the integrations by parts vanish (integrable functions
with integrable derivatives tend to zero at infinity).

Results, for the axial moments `c_p(t, s) = ∫ x^p c(t, x, s) dx`:
* `taylor_aris_zeroth_moment_equation`: `c₀` solves `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)` with no wall flux.
* `taylor_aris_first_moment_equation`: if `c₀ ≡ 1` (uniform, normalized release), `c₁` solves
  `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u`.
* `taylor_aris_second_moment_equation`: if `c₀ ≡ 1`, `c₂` solves
  `∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u c₁ + 2 D`.
* `taylor_aris_variance_rate_of_transport`: if `c₀ ≡ 1`, the time derivative of the axial
  variance `∫₀¹ c₂ ds - (∫₀¹ c₁ ds)²` of the solute cloud tends to `2 (D + a² U² / (48 D))`.

Proof sketch. Multiply the transport equation by `x^p` and integrate over `x ∈ ℝ`. The time and
radial derivatives pass under the integral by dominated differentiation. Integration by parts on
the line gives `∫ x^p ∂ₓ c = -p c_{p-1}` and `∫ x^p ∂ₓ² c = p (p-1) c_{p-2}`. The last result
combines these with `taylor_aris_variance_rate_of_moment_equations` (CE-12.6).

Not covered: deriving `c₀ ≡ 1` from a uniform initial release (uniqueness for the zeroth-moment
equation up to `t = 0`), a nonuniform `c₀`, existence of solutions with the assumed regularity
and decay, and convergence of the full concentration profile.

Catalogue: CE-12 (derives the inputs of CE-12.4–CE-12.6 from the transport equation).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- A classical solution `c(t, x, s)` of the transport equation
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` for `t > 0`, `x ∈ ℝ`, `s ∈ [0, 1]`, with partial
derivatives `ct = ∂ₜ c`, `cx = ∂ₓ c`, `cxx = ∂ₓ² c`, `cs = ∂ₛ c` and radial flux derivative
`cf = ∂ₛ (s ∂ₛ c)`, no flux through the wall `s = 1`, and axial decay locally uniform in time. -/
structure TaylorArisAxialSolution (κ D : ℝ) (u : ℝ → ℝ) (c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ) :
    Prop where
  hasDerivAt_t : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun τ => c τ x s) (ct t x s) t
  hasDerivAt_x : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun y => c t y s) (cx t x s) x
  hasDerivAt_xx : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun y => cx t y s) (cxx t x s) x
  hasDerivAt_s : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun σ => c t x σ) (cs t x s) s
  hasDerivAt_flux : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun σ => σ * cs t x σ) (cf t x s) s
  cont : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => c q.1 x q.2) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  cont_t : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => ct q.1 x q.2) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  cont_s : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ContinuousOn (fun σ => cs t x σ) (Icc (0 : ℝ) 1)
  meas_t : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, Measurable fun x => ct t x s
  meas_s : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, Measurable fun x => cs t x s
  meas_flux : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1, Measurable fun x => cf t x s
  pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1,
    ct t x s + u s * cx t x s = κ * cf t x s + D * cxx t x s
  wall : ∀ t : ℝ, 0 < t → ∀ x : ℝ, cs t x 1 = 0
  envelope : ∀ T₁ T₂ : ℝ, 0 < T₁ → ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t ∈ Icc T₁ T₂, ∀ x : ℝ,
    (∀ s ∈ Icc (0 : ℝ) 1, (1 + x ^ 2) * (|c t x s| + |ct t x s| + |cx t x s| + |cxx t x s| +
      |cs t x s|) ≤ g x) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, (1 + x ^ 2) * |cf t x s| ≤ g x)

section Helpers

variable {κ D : ℝ} {u : ℝ → ℝ} {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}

private lemma weight_le {p : ℕ} (hp : p ≤ 2) (x : ℝ) : |x ^ p| ≤ 1 + x ^ 2 := by
  interval_cases p
  · rw [pow_zero, abs_one]; nlinarith [sq_nonneg x]
  · rw [pow_one]; nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]
  · rw [abs_of_nonneg (sq_nonneg x)]; linarith

private lemma weighted_norm_le {p : ℕ} (hp : p ≤ 2) {x y g : ℝ} (h : (1 + x ^ 2) * |y| ≤ g) :
    ‖x ^ p * y‖ ≤ g := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right (weight_le hp x) (abs_nonneg y)).trans h

private lemma integrable_weighted {p : ℕ} (hp : p ≤ 2) {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : Integrable g) (hb : ∀ x, (1 + x ^ 2) * |f x| ≤ g x) :
    Integrable fun x => x ^ p * f x :=
  hg.mono' ((continuous_pow p).aestronglyMeasurable.mul hf)
    (ae_of_all _ fun x => weighted_norm_le hp (hb x))

/-- The decay envelope, split into one bound per derivative. -/
private lemma axial_bounds (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) {T₁ : ℝ}
    (T₂ : ℝ) (hT₁ : 0 < T₁) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t ∈ Icc T₁ T₂, ∀ x : ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, (1 + x ^ 2) * |c t x s| ≤ g x ∧ (1 + x ^ 2) * |ct t x s| ≤ g x ∧
        (1 + x ^ 2) * |cx t x s| ≤ g x ∧ (1 + x ^ 2) * |cxx t x s| ≤ g x ∧
        (1 + x ^ 2) * |cs t x s| ≤ g x) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, (1 + x ^ 2) * |cf t x s| ≤ g x) := by
  obtain ⟨g, hg, hb⟩ := h.envelope T₁ T₂ hT₁
  refine ⟨g, hg, fun t ht x => ⟨fun s hs => ?_, (hb t ht x).2⟩⟩
  have e := (hb t ht x).1 s hs
  have hw : 0 ≤ 1 + x ^ 2 := by positivity
  have a1 := abs_nonneg (c t x s)
  have a2 := abs_nonneg (ct t x s)
  have a3 := abs_nonneg (cx t x s)
  have a4 := abs_nonneg (cxx t x s)
  have a5 := abs_nonneg (cs t x s)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hw) e

private lemma meas_c (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) {t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Icc (0 : ℝ) 1) : AEStronglyMeasurable (fun x => c t x s) volume :=
  (continuous_iff_continuousAt.2 fun x =>
    (h.hasDerivAt_x t ht x s hs).continuousAt).aestronglyMeasurable

private lemma meas_cx (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) {t s : ℝ}
    (ht : 0 < t) (hs : s ∈ Icc (0 : ℝ) 1) : AEStronglyMeasurable (fun x => cx t x s) volume :=
  (continuous_iff_continuousAt.2 fun x =>
    (h.hasDerivAt_xx t ht x s hs).continuousAt).aestronglyMeasurable

private lemma meas_cxx (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) {t s : ℝ}
    (ht : 0 < t) (hs : s ∈ Icc (0 : ℝ) 1) : AEStronglyMeasurable (fun x => cxx t x s) volume := by
  have e : (fun x => cxx t x s) = deriv (fun y => cx t y s) :=
    funext fun x => (h.hasDerivAt_xx t ht x s hs).deriv.symm
  rw [e]
  exact (measurable_deriv _).aestronglyMeasurable

/-- Integration by parts on the line: `∫ x^(p+1) f' = -(p+1) ∫ x^p f`. -/
lemma integral_pow_succ_mul_deriv {p : ℕ} {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h1 : Integrable fun x => x ^ (p + 1) * f' x)
    (h2 : Integrable fun x => x ^ p * f x) (h3 : Integrable fun x => x ^ (p + 1) * f x) :
    ∫ x, x ^ (p + 1) * f' x = -(((p : ℝ) + 1) * ∫ x, x ^ p * f x) := by
  have h2' : Integrable ((fun x : ℝ => ((p : ℝ) + 1) * x ^ p) * f) := by
    have := h2.const_mul ((p : ℝ) + 1)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x ^ (p + 1))
    (u' := fun x : ℝ => ((p : ℝ) + 1) * x ^ p) (v := f) (v' := f')
    (fun x _ => by simpa using hasDerivAt_pow (p + 1) x) (fun x _ => hf x) h1 h2' h3
  rw [key, ← MeasureTheory.integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

/-- Continuity in `(t, s)` of a weighted axial moment. -/
private lemma moment_continuousOn {p : ℕ} (hp : p ≤ 2) {F : ℝ → ℝ → ℝ → ℝ}
    (hcont : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => F q.1 x q.2) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hmeas : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (fun x => F t x s) volume)
    (hbound : ∀ T₁ T₂ : ℝ, 0 < T₁ → ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ t ∈ Icc T₁ T₂, ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, (1 + x ^ 2) * |F t x s| ≤ g x) :
    ContinuousOn (uncurry fun t s => ∫ x, x ^ p * F t x s) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  intro q hq
  have hq1 : 0 < q.1 := hq.1
  obtain ⟨g, hg, hb⟩ := hbound (q.1 / 2) (2 * q.1) (by linarith)
  have hev : ∀ᶠ r in 𝓝[Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1] q,
      r ∈ Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 ∧ r.1 ∈ Ioo (q.1 / 2) (2 * q.1) :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      ((continuous_fst.tendsto q).eventually (Ioo_mem_nhds (by linarith) (by linarith))))
  show ContinuousWithinAt (fun r : ℝ × ℝ => ∫ x, x ^ p * F r.1 x r.2) _ q
  refine continuousWithinAt_of_dominated (bound := g) ?_ ?_ hg ?_
  · exact hev.mono fun r hr =>
      (continuous_pow p).aestronglyMeasurable.mul (hmeas r.1 hr.1.1 r.2 hr.1.2)
  · exact hev.mono fun r hr => ae_of_all _ fun x =>
      weighted_norm_le hp (hb r.1 ⟨hr.2.1.le, hr.2.2.le⟩ x r.2 hr.1.2)
  · exact ae_of_all _ fun x => continuousWithinAt_const.mul (hcont x q hq)

/-- The radial flux of a weighted axial moment is differentiable, with derivative the moment of
the flux derivative. -/
private lemma moment_flux_hasDerivAt (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf)
    {p : ℕ} (hp : p ≤ 2) {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun σ => σ * ∫ x, x ^ p * cs t x σ) (∫ x, x ^ p * cf t x s) s := by
  obtain ⟨g, hg, hb⟩ := axial_bounds h t ht
  have htt : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
  have e : (fun σ => σ * ∫ x, x ^ p * cs t x σ) = fun σ => ∫ x, x ^ p * (σ * cs t x σ) :=
    funext fun σ => by
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      funext x
      ring
  rw [e]
  have hmeas : ∀ σ ∈ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun x => x ^ p * (σ * cs t x σ)) volume := fun σ hσ =>
    ((continuous_pow p).measurable.mul
      (measurable_const.mul (h.meas_s t ht σ hσ))).aestronglyMeasurable
  have hint : Integrable fun x => x ^ p * (s * cs t x s) := by
    have := (integrable_weighted hp (h.meas_s t ht s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
      hg fun x => ((hb t htt x).1 s (Ioo_subset_Icc_self hs)).2.2.2.2).const_mul s
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun σ x => x ^ p * (σ * cs t x σ)) (F' := fun σ x => x ^ p * cf t x σ)
    (bound := g) (Ioo_mem_nhds hs.1 hs.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun σ hσ =>
      hmeas σ (Ioo_subset_Icc_self hσ)) hint
    ((continuous_pow p).measurable.mul (h.meas_flux t ht s hs)).aestronglyMeasurable
    (ae_of_all _ fun x σ hσ => weighted_norm_le hp ((hb t htt x).2 σ hσ)) hg
    (ae_of_all _ fun x σ hσ => (h.hasDerivAt_flux t ht x σ hσ).const_mul _)).2

/-- Multiplying the transport equation by `x^p` and integrating over the axis. -/
lemma moment_transport_split (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf)
    {p : ℕ} (hp : p ≤ 2) {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∫ x, x ^ p * ct t x s = κ * (∫ x, x ^ p * cf t x s) + D * (∫ x, x ^ p * cxx t x s) -
      u s * ∫ x, x ^ p * cx t x s := by
  obtain ⟨g, hg, hb⟩ := axial_bounds h t ht
  have htt : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
  have hs' := Ioo_subset_Icc_self hs
  have hIf : Integrable fun x => x ^ p * cf t x s :=
    integrable_weighted hp (h.meas_flux t ht s hs).aestronglyMeasurable hg
      fun x => (hb t htt x).2 s hs
  have hIxx : Integrable fun x => x ^ p * cxx t x s :=
    integrable_weighted hp (meas_cxx h ht hs') hg fun x => ((hb t htt x).1 s hs').2.2.2.1
  have hIx : Integrable fun x => x ^ p * cx t x s :=
    integrable_weighted hp (meas_cx h ht hs') hg fun x => ((hb t htt x).1 s hs').2.2.1
  have hpt : (fun x => x ^ p * ct t x s) = fun x =>
      (κ * (x ^ p * cf t x s) + D * (x ^ p * cxx t x s)) - u s * (x ^ p * cx t x s) :=
    funext fun x => by
      have := h.pde t ht x s hs
      linear_combination x ^ p * this
  have e1 : ∫ x, (κ * (x ^ p * cf t x s) + D * (x ^ p * cxx t x s)) - u s * (x ^ p * cx t x s) =
      (∫ x, κ * (x ^ p * cf t x s) + D * (x ^ p * cxx t x s)) -
        ∫ x, u s * (x ^ p * cx t x s) :=
    integral_sub ((hIf.const_mul κ).add (hIxx.const_mul D)) (hIx.const_mul (u s))
  have e2 : ∫ x, κ * (x ^ p * cf t x s) + D * (x ^ p * cxx t x s) =
      (∫ x, κ * (x ^ p * cf t x s)) + ∫ x, D * (x ^ p * cxx t x s) :=
    integral_add (hIf.const_mul κ) (hIxx.const_mul D)
  rw [hpt, e1, e2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]

/-- The weighted axial moment of a solution satisfies the radial moment equation with any source
that matches the integrated transport equation. -/
lemma radial_moment_of_axial (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf)
    {p : ℕ} (hp : p ≤ 2) {source : ℝ → ℝ → ℝ}
    (htransport : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1,
      ∫ x, x ^ p * ct t x s = κ * (∫ x, x ^ p * cf t x s) + source t s) :
    TaylorArisRadialMoment κ source (fun t s => ∫ x, x ^ p * c t x s)
      (fun t s => ∫ x, x ^ p * ct t x s) (fun t s => ∫ x, x ^ p * cs t x s) where
  cont := moment_continuousOn hp h.cont (fun t ht s hs => meas_c h ht hs) fun T₁ T₂ hT => by
    obtain ⟨g, hg, hb⟩ := axial_bounds h T₂ hT
    exact ⟨g, hg, fun t ht x s hs => ((hb t ht x).1 s hs).1⟩
  cont_t := moment_continuousOn hp h.cont_t
    (fun t ht s hs => (h.meas_t t ht s hs).aestronglyMeasurable) fun T₁ T₂ hT => by
    obtain ⟨g, hg, hb⟩ := axial_bounds h T₂ hT
    exact ⟨g, hg, fun t ht x s hs => ((hb t ht x).1 s hs).2.1⟩
  hasDerivAt_t := fun t ht s hs => by
    obtain ⟨g, hg, hb⟩ := axial_bounds h (2 * t) (half_pos ht)
    have hsub : Ioo (t / 2) (2 * t) ⊆ Icc (t / 2) (2 * t) := Ioo_subset_Icc_self
    have hnhds : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hpos : ∀ τ ∈ Ioo (t / 2) (2 * t), 0 < τ := fun τ hτ => by linarith [hτ.1]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ x => x ^ p * c τ x s) (F' := fun τ x => x ^ p * ct τ x s)
      (bound := g) hnhds
      (Filter.eventually_of_mem hnhds fun τ hτ =>
        (continuous_pow p).aestronglyMeasurable.mul (meas_c h (hpos τ hτ) hs))
      (integrable_weighted hp (meas_c h ht hs) hg fun x =>
        ((hb t ⟨by linarith, by linarith⟩ x).1 s hs).1)
      ((continuous_pow p).measurable.mul (h.meas_t t ht s hs)).aestronglyMeasurable
      (ae_of_all _ fun x τ hτ => weighted_norm_le hp ((hb τ (hsub hτ) x).1 s hs).2.1) hg
      (ae_of_all _ fun x τ hτ => (h.hasDerivAt_t τ (hpos τ hτ) x s hs).const_mul _)).2
  cont_s := fun t ht => by
    obtain ⟨g, hg, hb⟩ := axial_bounds h t ht
    exact continuousOn_of_dominated (bound := g)
      (fun σ hσ => ((continuous_pow p).measurable.mul (h.meas_s t ht σ hσ)).aestronglyMeasurable)
      (fun σ hσ => ae_of_all _ fun x =>
        weighted_norm_le hp ((hb t ⟨le_rfl, le_rfl⟩ x).1 σ hσ).2.2.2.2) hg
      (ae_of_all _ fun x => continuousOn_const.mul (h.cont_s t ht x))
  hasDerivAt_s := fun t ht s hs => by
    obtain ⟨g, hg, hb⟩ := axial_bounds h t ht
    have htt : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
    have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun σ x => x ^ p * c t x σ) (F' := fun σ x => x ^ p * cs t x σ)
      (bound := g) hnhds
      (Filter.eventually_of_mem hnhds fun σ hσ =>
        (continuous_pow p).aestronglyMeasurable.mul (meas_c h ht (Ioo_subset_Icc_self hσ)))
      (integrable_weighted hp (meas_c h ht (Ioo_subset_Icc_self hs)) hg fun x =>
        ((hb t htt x).1 s (Ioo_subset_Icc_self hs)).1)
      ((continuous_pow p).measurable.mul
        (h.meas_s t ht s (Ioo_subset_Icc_self hs))).aestronglyMeasurable
      (ae_of_all _ fun x σ hσ =>
        weighted_norm_le hp ((hb t htt x).1 σ (Ioo_subset_Icc_self hσ)).2.2.2.2) hg
      (ae_of_all _ fun x σ hσ => (h.hasDerivAt_s t ht x σ hσ).const_mul _)).2
  flux_differentiable := fun t ht s hs => (moment_flux_hasDerivAt h hp ht hs).differentiableAt
  transport := fun t ht s hs => by
    rw [(moment_flux_hasDerivAt h hp ht hs).deriv]
    exact htransport t ht s hs
  wall := fun t ht => by simp [h.wall t ht]

/-- Integrability facts at one point `(t, s)` used by the moment computations. -/
lemma moment_integrable (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf)
    {p : ℕ} (hp : p ≤ 2) {t s : ℝ} (ht : 0 < t) (hs : s ∈ Icc (0 : ℝ) 1) :
    (Integrable fun x => x ^ p * c t x s) ∧ (Integrable fun x => x ^ p * cx t x s) ∧
      (Integrable fun x => x ^ p * cxx t x s) := by
  obtain ⟨g, hg, hb⟩ := axial_bounds h t ht
  have htt : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
  exact ⟨integrable_weighted hp (meas_c h ht hs) hg fun x => ((hb t htt x).1 s hs).1,
    integrable_weighted hp (meas_cx h ht hs) hg fun x => ((hb t htt x).1 s hs).2.2.1,
    integrable_weighted hp (meas_cxx h ht hs) hg fun x => ((hb t htt x).1 s hs).2.2.2.1⟩

end Helpers

/-- **Zeroth radial moment equation.** For a classical solution of the transport equation with
axial decay and an impermeable wall, the cross-sectional profile `c₀(t, s) = ∫ c(t, x, s) dx` of
the amount of solute solves `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)` with no wall flux (Aris's equation, p = 0). -/
theorem taylor_aris_zeroth_moment_equation {κ D : ℝ} {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) :
    TaylorArisRadialMoment κ (fun _ _ => 0) (fun t s => ∫ x, c t x s)
      (fun t s => ∫ x, ct t x s) (fun t s => ∫ x, cs t x s) := by
  have hM := radial_moment_of_axial hc (p := 0) (by norm_num) (source := fun _ _ => 0)
    fun t ht s hs => by
      have hs' := Ioo_subset_Icc_self hs
      obtain ⟨hI, hIx, hIxx⟩ := moment_integrable hc (p := 0) (by norm_num) ht hs'
      have hzero' : ∫ x, x ^ 0 * cx t x s = 0 := by
        simpa using integral_eq_zero_of_hasDerivAt_of_integrable
          (fun x => hc.hasDerivAt_x t ht x s hs') (by simpa using hIx) (by simpa using hI)
      have hxx : ∫ x, x ^ 0 * cxx t x s = 0 := by
        simpa using integral_eq_zero_of_hasDerivAt_of_integrable
          (fun x => hc.hasDerivAt_xx t ht x s hs') (by simpa using hIxx) (by simpa using hIx)
      rw [moment_transport_split hc (p := 0) (by norm_num) ht hs, hxx, hzero']
      ring
  simpa only [pow_zero, one_mul] using hM

/-- **First radial moment equation.** For a classical solution of the transport equation in
Poiseuille flow with axial decay, an impermeable wall and a cross-sectionally uniform normalized
zeroth moment (`∫ c dx = 1`), the first axial moment `c₁(t, s) = ∫ x c(t, x, s) dx` solves
`∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u(s)` with no wall flux (Aris's equation, p = 1). -/
theorem taylor_aris_first_moment_equation {κ D U : ℝ} {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D (fun s => U + taylorArisShear U s) c ct cx cxx cs cf)
    (hMass : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c t x s = 1) :
    TaylorArisRadialMoment κ (fun _ s => U + taylorArisShear U s)
      (fun t s => ∫ x, x * c t x s) (fun t s => ∫ x, x * ct t x s)
      (fun t s => ∫ x, x * cs t x s) := by
  have hM := radial_moment_of_axial hc (p := 1) (by norm_num)
    (source := fun _ s => U + taylorArisShear U s) fun t ht s hs => by
      have hs' := Ioo_subset_Icc_self hs
      obtain ⟨hI0, hIx0, hIxx0⟩ := moment_integrable hc (p := 0) (by norm_num) ht hs'
      obtain ⟨hI1, hIx1, hIxx1⟩ := moment_integrable hc (p := 1) (by norm_num) ht hs'
      have hA := integral_pow_succ_mul_deriv (p := 0)
        (fun x => hc.hasDerivAt_x t ht x s hs') hIx1 hI0 hI1
      have hB := integral_pow_succ_mul_deriv (p := 0)
        (fun x => hc.hasDerivAt_xx t ht x s hs') hIxx1 hIx0 hIx1
      have hzero : ∫ x, cx t x s = 0 :=
        integral_eq_zero_of_hasDerivAt_of_integrable
          (fun x => hc.hasDerivAt_x t ht x s hs') (by simpa using hIx0) (by simpa using hI0)
      have hm := hMass t ht s hs'
      simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero] at hA hB
      rw [hm] at hA
      rw [hzero] at hB
      rw [moment_transport_split hc (p := 1) (by norm_num) ht hs]
      simp only [pow_one]
      rw [hA, hB]
      ring
  simpa only [pow_one] using hM

/-- **Second radial moment equation.** Under the hypotheses of the first moment equation, the
second axial moment `c₂(t, s) = ∫ x² c(t, x, s) dx` solves
`∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u(s) c₁ + 2 D` with no wall flux (Aris's equation, p = 2). -/
theorem taylor_aris_second_moment_equation {κ D U : ℝ} {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D (fun s => U + taylorArisShear U s) c ct cx cxx cs cf)
    (hMass : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c t x s = 1) :
    TaylorArisRadialMoment κ
      (fun t s => 2 * (U + taylorArisShear U s) * (∫ x, x * c t x s) + 2 * D)
      (fun t s => ∫ x, x ^ 2 * c t x s) (fun t s => ∫ x, x ^ 2 * ct t x s)
      (fun t s => ∫ x, x ^ 2 * cs t x s) := by
  refine radial_moment_of_axial hc (p := 2) (by norm_num) fun t ht s hs => ?_
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨hI0, hIx0, hIxx0⟩ := moment_integrable hc (p := 0) (by norm_num) ht hs'
  obtain ⟨hI1, hIx1, hIxx1⟩ := moment_integrable hc (p := 1) (by norm_num) ht hs'
  obtain ⟨hI2, hIx2, hIxx2⟩ := moment_integrable hc (p := 2) (by norm_num) ht hs'
  have hA := integral_pow_succ_mul_deriv (p := 1)
    (fun x => hc.hasDerivAt_x t ht x s hs') hIx2 hI1 hI2
  have hB := integral_pow_succ_mul_deriv (p := 1)
    (fun x => hc.hasDerivAt_xx t ht x s hs') hIxx2 hIx1 hIx2
  have hC := integral_pow_succ_mul_deriv (p := 0)
    (fun x => hc.hasDerivAt_x t ht x s hs') hIx1 hI0 hI1
  have hm := hMass t ht s hs'
  simp only [Nat.reduceAdd, zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero,
    Nat.cast_one] at hA hB hC
  rw [hm] at hC
  rw [hC] at hB
  rw [moment_transport_split hc (p := 2) (by norm_num) ht hs, hA, hB]
  ring

/-- **Taylor–Aris variance rate from the transport equation.** For a classical solution of the
transport equation in Poiseuille flow with axial decay, an impermeable wall and a uniform
normalized zeroth moment, the time derivative of the axial variance of the solute cloud,
`∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²`, tends to `2 (D + a² U² / (48 D))`. -/
theorem taylor_aris_variance_rate_of_transport {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    (hMass : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c t x s = 1) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) :=
  taylor_aris_variance_rate_of_moment_equations ha hD
    (c₁ := fun t s => ∫ x, x * c t x s) (c₂ := fun t s => ∫ x, x ^ 2 * c t x s)
    (taylor_aris_first_moment_equation hc hMass) (taylor_aris_second_moment_equation hc hMass)

end Coelestis.ChemicalEngineering
