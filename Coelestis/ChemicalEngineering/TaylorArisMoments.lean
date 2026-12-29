import Coelestis.ChemicalEngineering.TaylorAris
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Taylor–Aris moment balance and shear-moment relaxation (CE-12)

This module removes the two hypotheses `hBalance` and `hRelax` of
`taylor_aris_asymptotic_variance_rate` (CE-12.3) in favour of Aris's radial moment equations.

Setting. A passive solute with molecular diffusivity `D > 0` is carried by steady Poiseuille
flow `u(s) = U + U (1 - 2 s)` in a straight circular tube of radius `a > 0`, written in the
squared normalized radius `s = (r/a)^2 ∈ [0, 1]`. The transverse diffusion operator is
`κ ∂ₛ (s ∂ₛ ·)` with `κ = 4 D / a²`. For the axial moments
`c_p(t, s) = ∫ x^p c(x, s, t) dx` of the concentration, Aris (1956) obtains
`∂ₜ c_p = κ ∂ₛ (s ∂ₛ c_p) + p u c_{p-1} + p (p-1) D c_{p-2}` with no flux at the wall.
Here the zeroth moment is cross-sectionally uniform and normalized, `c₀ ≡ 1` (uniform
release across the section, the case treated by Taylor). The inputs are therefore:

* `c₁` with `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u`,
* `c₂` with `∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u c₁ + 2 D`,

each continuous with a continuous time derivative on `(0, ∞) × [0, 1]`, with a radial
derivative continuous on `[0, 1]`, a differentiable radial flux `s ∂ₛ c_p` on `(0, 1)`, and
`∂ₛ c_p = 0` at the wall `s = 1`. The flux vanishes at the axis because `∂ₛ c_p` is bounded
there. The predicate `TaylorArisRadialMoment` collects these conditions.

Results.
* `taylor_aris_moment_balance`: the axial variance `m₂ - m₁²` of the section averages
  satisfies `d/dt (m₂ - m₁²) = 2 (D + ∫ (u - U) c₁ ds)` (this is `hBalance`).
* `taylor_aris_shear_moment_relaxation`: the shear moment `∫ (u - U) c₁ ds` tends to
  `∫ (u - U) B ds`, where `B` is the steady corrector of CE-12.1 (this is `hRelax`).
* `taylor_aris_variance_rate_of_moment_equations`: the variance growth rate tends to
  `2 (D + a² U² / (48 D))`.

Proof sketch. Integrating the moment equations over `[0, 1]` kills the diffusion term by the
wall and axis conditions; this gives `m₁' = U` and `m₂' = 2 U m₁ + 2 ∫ (u - U) c₁ + 2 D`.
For relaxation, `h = c₁ - m₁ - B` has zero mean and solves `∂ₜ h = κ ∂ₛ (s ∂ₛ h)`.
Integration by parts gives `d/dt ∫ h² = -2 κ ∫ s (∂ₛ h)²`. The weighted Poincaré inequality
`∫ h² ≤ ∫ s (∂ₛ h)²` for zero-mean `h` (proved from `h(s) - h(1) = -∫ₛ¹ ∂ₛ h`, the Cauchy–Schwarz
inequality with weight `1/σ`, and `∫₀¹ (-log s) ds = 1`) gives `∫ h² ≤ C e^{-2 κ t}`. The
Cauchy–Schwarz inequality then sends `∫ (u - U) h` to zero.

Not covered: the derivation of the moment equations from the three-dimensional
advection–diffusion equation (differentiation under the axial integral, decay in `x`), a
nonuniform zeroth moment, and convergence of the full concentration profile.

Catalogue: CE-12 (removes `hBalance` and `hRelax` of CE-12.3).
-/

set_option autoImplicit false

open Filter Set Function intervalIntegral
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

/-- Regularity, radial transport equation with source `source`, and the no-flux wall
condition for one axial moment `c` with time derivative `ct` and radial derivative `cs`,
for times `t > 0` and squared normalized radius `s ∈ [0, 1]`. -/
structure TaylorArisRadialMoment (κ : ℝ) (source c ct cs : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (uncurry c) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  cont_t : ContinuousOn (uncurry ct) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  hasDerivAt_t : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => c τ s) (ct t s) t
  cont_s : ∀ t : ℝ, 0 < t → ContinuousOn (cs t) (Icc (0 : ℝ) 1)
  hasDerivAt_s : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (c t) (cs t s) s
  flux_differentiable : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1,
    DifferentiableAt ℝ (fun σ => σ * cs t σ) s
  transport : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1,
    ct t s = κ * deriv (fun σ => σ * cs t σ) s + source t s
  wall : ∀ t : ℝ, 0 < t → cs t 1 = 0

lemma slice_continuousOn {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (F t) (Icc (0 : ℝ) 1) :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨ht, hs⟩)

/-- Differentiation of a cross-section average under the integral sign. -/
lemma hasDerivAt_radial_integral {F F' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hF' : ContinuousOn (uncurry F') (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => F τ s) (F' t s) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ s in (0 : ℝ)..1, F τ s) (∫ s in (0 : ℝ)..1, F' t s) t := by
  have hK : Icc (t / 2) (3 * t / 2) ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (fun x hx => show (0 : ℝ) < x by linarith [hx.1]) le_rfl
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hF'.mono hK)
  have hIoc : ∀ s ∈ Ι (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rw [uIoc_of_le zero_le_one] at hs
    exact Ioc_subset_Icc_self hs
  have hmeas : ∀ x : ℝ, 0 < x → ∀ G : ℝ → ℝ → ℝ,
      ContinuousOn (uncurry G) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) →
      MeasureTheory.AEStronglyMeasurable (G x) (MeasureTheory.volume.restrict (Ι (0 : ℝ) 1)) :=
    fun x hx G hG => ((slice_continuousOn hG hx).mono hIoc).aestronglyMeasurable measurableSet_uIoc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (t / 2) (3 * t / 2)) (bound := fun _ => M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    ((eventually_gt_nhds ht).mono fun x hx => hmeas x hx F hF)
    ((slice_continuousOn hF ht).intervalIntegrable_of_Icc zero_le_one)
    (hmeas t ht F' hF') ?_ intervalIntegrable_const ?_).2
  · refine MeasureTheory.ae_of_all _ fun s hs x hx => ?_
    exact hM (x, s) ⟨⟨hx.1.le, hx.2.le⟩, hIoc s hs⟩
  · refine MeasureTheory.ae_of_all _ fun s hs x hx => ?_
    exact hd x (by linarith [hx.1]) s (hIoc s hs)

/-- The cross-section integral of the radial diffusion term vanishes, so the section
average of the time derivative equals the section average of the source. -/
lemma radial_transport_integral {κ : ℝ} (hκ : κ ≠ 0) {source c ct cs : ℝ → ℝ → ℝ}
    (hM : TaylorArisRadialMoment κ source c ct cs) {t : ℝ} (ht : 0 < t)
    (hsrc : ContinuousOn (source t) (Icc (0 : ℝ) 1)) :
    ∫ s in (0 : ℝ)..1, ct t s = ∫ s in (0 : ℝ)..1, source t s := by
  have hct := slice_continuousOn hM.cont_t ht
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun σ => σ * cs t σ) (f' := fun σ => (ct t σ - source t σ) / κ)
    (continuousOn_id.fun_mul (hM.cont_s t ht))
    (fun σ hσ => by
      have h := (hM.flux_differentiable t ht σ hσ).hasDerivAt
      rwa [show deriv (fun σ => σ * cs t σ) σ = (ct t σ - source t σ) / κ by
        rw [hM.transport t ht σ hσ, add_sub_cancel_right, mul_div_cancel_left₀ _ hκ] ] at h)
    (((hct.fun_sub hsrc).div_const κ).intervalIntegrable_of_Icc zero_le_one)
  simp only [hM.wall t ht, mul_zero, zero_mul, sub_zero] at hFTC
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (hct.intervalIntegrable_of_Icc zero_le_one) (hsrc.intervalIntegrable_of_Icc zero_le_one)]
    at hFTC
  have := (div_eq_zero_iff.mp hFTC).resolve_right hκ
  linarith

/-- Weighted Cauchy–Schwarz inequality on a compact interval. -/
lemma weighted_integral_sq_le {a b : ℝ} (hab : a ≤ b) {w p q : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hw0 : ∀ x ∈ Icc a b, 0 ≤ w x) :
    (∫ x in a..b, w x * p x * q x) ^ 2 ≤
      (∫ x in a..b, w x * p x ^ 2) * ∫ x in a..b, w x * q x ^ 2 := by
  have hI : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      IntervalIntegrable g MeasureTheory.volume a b :=
    fun g hg => hg.intervalIntegrable_of_Icc hab
  have hquad : ∀ μ : ℝ, 0 ≤ (∫ x in a..b, w x * p x ^ 2) * (μ * μ) +
      (-2 * ∫ x in a..b, w x * p x * q x) * μ + ∫ x in a..b, w x * q x ^ 2 := by
    intro μ
    have h0 : 0 ≤ ∫ x in a..b, w x * (q x - μ * p x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x hx => mul_nonneg (hw0 x hx) (sq_nonneg _)
    have hfun : (fun x => w x * (q x - μ * p x) ^ 2) = fun x =>
        (μ * μ) * (w x * p x ^ 2) + (-2 * μ) * (w x * p x * q x) + w x * q x ^ 2 := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    · linarith
    all_goals exact hI _ (by fun_prop)
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  nlinarith [hdisc]

/-- Weighted Poincaré inequality on `[0, 1]` for zero-mean functions:
`∫ f² ≤ ∫ x f'(x)²`. -/
lemma weighted_poincare {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf' : ContinuousOn f' (Icc (0 : ℝ) 1)) (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hmean : ∫ x in (0 : ℝ)..1, f x = 0) :
    ∫ x in (0 : ℝ)..1, f x ^ 2 ≤ ∫ x in (0 : ℝ)..1, x * f' x ^ 2 := by
  have hI : ∀ g : ℝ → ℝ, ContinuousOn g (Icc (0 : ℝ) 1) →
      IntervalIntegrable g MeasureTheory.volume 0 1 :=
    fun g hg => hg.intervalIntegrable_of_Icc zero_le_one
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) 1,
      (f s - f 1) ^ 2 ≤ -Real.log s * ∫ x in (0 : ℝ)..1, x * f' x ^ 2 := by
    intro s hs
    have hsub : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs.1.le
    have hpos : ∀ x ∈ Icc s 1, 0 < x := fun x hx => hs.1.trans_le hx.1
    have hFTC : ∫ x in s..1, f' x = f 1 - f s :=
      integral_eq_sub_of_hasDerivAt_of_le hs.2.le (hf.mono hsub)
        (fun x hx => hd x ⟨hs.1.trans hx.1, hx.2⟩)
        ((hf'.mono hsub).intervalIntegrable_of_Icc hs.2.le)
    have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Icc s 1) :=
      continuousOn_inv₀.mono fun x hx => (hpos x hx).ne'
    have hCS := weighted_integral_sq_le (p := fun _ => (1 : ℝ)) (q := fun x => x * f' x)
      hs.2.le hinv continuousOn_const (continuousOn_id.fun_mul (hf'.mono hsub))
      (fun x hx => (inv_pos.mpr (hpos x hx)).le)
    have e1 : ∫ x in s..1, x⁻¹ * 1 * (x * f' x) = ∫ x in s..1, f' x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hs.2.le] at hx
      have hx0 := (hpos x hx).ne'
      field_simp
    have e2 : ∫ x in s..1, x⁻¹ * (1 : ℝ) ^ 2 = -Real.log s := by
      simp only [one_pow, mul_one]
      rw [integral_inv_of_pos hs.1 one_pos, one_div, Real.log_inv]
    have e3 : ∫ x in s..1, x⁻¹ * (x * f' x) ^ 2 = ∫ x in s..1, x * f' x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hs.2.le] at hx
      have hx0 := (hpos x hx).ne'
      field_simp
    simp only [e1, e2, e3, hFTC] at hCS
    have hle : ∫ x in s..1, x * f' x ^ 2 ≤ ∫ x in (0 : ℝ)..1, x * f' x ^ 2 := by
      have h0s : 0 ≤ ∫ x in (0 : ℝ)..s, x * f' x ^ 2 :=
        intervalIntegral.integral_nonneg hs.1.le fun x hx => mul_nonneg hx.1 (sq_nonneg _)
      have hK : ContinuousOn (fun x => x * f' x ^ 2) (Icc (0 : ℝ) 1) := by fun_prop
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := s) (c := 1) (μ := MeasureTheory.volume)
        (f := fun x => x * f' x ^ 2)
        ((hK.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        ((hK.mono hsub).intervalIntegrable_of_Icc hs.2.le)
      linarith
    have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs.1.le hs.2.le)
    calc (f s - f 1) ^ 2 = (f 1 - f s) ^ 2 := by ring
      _ ≤ -Real.log s * ∫ x in s..1, x * f' x ^ 2 := hCS
      _ ≤ -Real.log s * ∫ x in (0 : ℝ)..1, x * f' x ^ 2 := mul_le_mul_of_nonneg_left hle hlog
  have hmono : ∫ x in (0 : ℝ)..1, (f x - f 1) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, -Real.log x * ∫ x in (0 : ℝ)..1, x * f' x ^ 2 :=
    intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (hI _ (by fun_prop))
      (intervalIntegrable_log'.neg.mul_const _) hpoint
  have hlogint : ∫ x in (0 : ℝ)..1, -Real.log x * ∫ x in (0 : ℝ)..1, x * f' x ^ 2 =
      ∫ x in (0 : ℝ)..1, x * f' x ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, integral_log]
    simp
  have hexp : ∫ x in (0 : ℝ)..1, (f x - f 1) ^ 2 =
      (∫ x in (0 : ℝ)..1, f x ^ 2) + f 1 ^ 2 := by
    have hfun : (fun x => (f x - f 1) ^ 2) = fun x => f x ^ 2 + (-2 * f 1) * f x + f 1 ^ 2 := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add (f := fun x => f x ^ 2 + (-2 * f 1) * f x)
      (hI _ ((hf.fun_pow 2).fun_add (continuousOn_const.fun_mul hf))) intervalIntegrable_const,
      intervalIntegral.integral_add (hI _ (hf.fun_pow 2)) (hI _ (continuousOn_const.fun_mul hf)),
      intervalIntegral.integral_const_mul, hmean, intervalIntegral.integral_const]
    simp
  nlinarith [sq_nonneg (f 1)]

lemma corrector_hasDerivAt (a D U s : ℝ) :
    HasDerivAt (taylorArisCorrector a D U) (-(a ^ 2 * U / (4 * D)) * (1 - s)) s := by
  have h := (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).sub_const
    (1 / 3)).const_mul (-(a ^ 2 * U / (4 * D)))
  convert h using 1
  · rfl
  · simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring

private lemma corrector_continuous (a D U : ℝ) : Continuous (taylorArisCorrector a D U) := by
  unfold taylorArisCorrector; fun_prop

private lemma shear_continuous (U : ℝ) : Continuous (taylorArisShear U) := by
  unfold taylorArisShear; fun_prop

lemma shear_integral (U : ℝ) : ∫ s in (0 : ℝ)..1, taylorArisShear U s = 0 := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => U * (x - x ^ 2)) (taylorArisShear U x) x := by
    intro x _
    have h := ((hasDerivAt_id' x).fun_sub (hasDerivAt_pow 2 x)).const_mul U
    convert h using 1
    simp only [taylorArisShear, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((shear_continuous U).intervalIntegrable _ _)]
  ring

/-- **Moment balance.** Integrating Aris's first and second radial moment equations over the
cross-section gives the time derivative of the axial variance of the section averages:
`d/dt (m₂ - m₁²) = 2 (D + ∫ (u - U) c₁ ds)`. This is the hypothesis `hBalance` of CE-12.3. -/
theorem taylor_aris_moment_balance {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c₁ c₁t c₁s c₂ c₂t c₂s : ℝ → ℝ → ℝ}
    (h₁ : TaylorArisRadialMoment (4 * D / a ^ 2) (fun _ s => U + taylorArisShear U s)
      c₁ c₁t c₁s)
    (h₂ : TaylorArisRadialMoment (4 * D / a ^ 2)
      (fun t s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D) c₂ c₂t c₂s)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => (∫ s in (0 : ℝ)..1, c₂ τ s) - (∫ s in (0 : ℝ)..1, c₁ τ s) ^ 2)
      (2 * (D + ∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s)) t := by
  have hκ : (4 * D / a ^ 2) ≠ 0 := by positivity
  have hsh := (shear_continuous U).continuousOn (s := Icc (0 : ℝ) 1)
  have hc₁ := slice_continuousOn h₁.cont ht
  have hI : ∀ g : ℝ → ℝ, ContinuousOn g (Icc (0 : ℝ) 1) →
      IntervalIntegrable g MeasureTheory.volume 0 1 :=
    fun g hg => hg.intervalIntegrable_of_Icc zero_le_one
  have hm₁ := hasDerivAt_radial_integral h₁.cont h₁.cont_t h₁.hasDerivAt_t ht
  have hm₂ := hasDerivAt_radial_integral h₂.cont h₂.cont_t h₂.hasDerivAt_t ht
  have hI₁ : ∫ s in (0 : ℝ)..1, c₁t t s = U := by
    rw [radial_transport_integral hκ h₁ ht (continuousOn_const.fun_add hsh),
      intervalIntegral.integral_add (hI _ continuousOn_const) (hI _ hsh), shear_integral,
      intervalIntegral.integral_const]
    simp
  have hI₂ : ∫ s in (0 : ℝ)..1, c₂t t s = 2 * U * (∫ s in (0 : ℝ)..1, c₁ t s) +
      2 * (∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) + 2 * D := by
    rw [radial_transport_integral hκ h₂ ht
      (((continuousOn_const.fun_mul (continuousOn_const.fun_add hsh)).fun_mul hc₁).fun_add continuousOn_const)]
    have hfun : (fun s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D) = fun s =>
        (2 * U) * c₁ t s + 2 * (taylorArisShear U s * c₁ t s) + 2 * D := by
      ext s; ring
    rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, one_smul]
    all_goals exact hI _ (by fun_prop)
  rw [hI₁] at hm₁
  rw [hI₂] at hm₂
  convert hm₂.fun_sub (hm₁.fun_pow 2) using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

/-- **Shear-moment relaxation.** For Aris's first radial moment equation with a uniform
zeroth moment, the shear moment `∫ (u - U) c₁ ds` tends to its steady corrector value.
This is the hypothesis `hRelax` of CE-12.3. The deviation `c₁ - m₁ - B` decays in `L²`
at rate `e^{-4 D t / a²}` by the weighted Poincaré inequality. -/
theorem taylor_aris_shear_moment_relaxation {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c₁ c₁t c₁s : ℝ → ℝ → ℝ}
    (h₁ : TaylorArisRadialMoment (4 * D / a ^ 2) (fun _ s => U + taylorArisShear U s)
      c₁ c₁t c₁s) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s)) := by
  have hκpos : 0 < 4 * D / a ^ 2 := by positivity
  have hκ : (4 * D / a ^ 2) ≠ 0 := hκpos.ne'
  have ha' := ha.ne'
  have hD' := hD.ne'
  have hsh := (shear_continuous U).continuousOn (s := Icc (0 : ℝ) 1)
  have hBc := corrector_continuous a D U
  have hI : ∀ g : ℝ → ℝ, ContinuousOn g (Icc (0 : ℝ) 1) →
      IntervalIntegrable g MeasureTheory.volume 0 1 :=
    fun g hg => hg.intervalIntegrable_of_Icc zero_le_one
  -- the mean `m₁` drifts at the mean velocity
  have hm : ∀ t : ℝ, 0 < t → HasDerivAt (fun τ => ∫ s in (0 : ℝ)..1, c₁ τ s) U t := by
    intro t ht
    have h := hasDerivAt_radial_integral h₁.cont h₁.cont_t h₁.hasDerivAt_t ht
    rwa [radial_transport_integral hκ h₁ ht (continuousOn_const.fun_add hsh),
      intervalIntegral.integral_add
      (hI _ continuousOn_const) (hI _ hsh), shear_integral, intervalIntegral.integral_const,
      sub_zero, one_smul, add_zero] at h
  have hmc : ContinuousOn (fun τ => ∫ s in (0 : ℝ)..1, c₁ τ s) (Ioi 0) :=
    fun t ht => (hm t ht).continuousAt.continuousWithinAt
  -- the deviation `h = c₁ - m₁ - B` and its energy
  have hcontH : ContinuousOn (uncurry fun t s =>
      c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s)
      (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    (h₁.cont.fun_sub (hmc.comp continuousOn_fst fun p hp => hp.1)).fun_sub
      (hBc.comp continuous_snd).continuousOn
  have hcontH' : ContinuousOn (uncurry fun t s => 2 *
      (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) * (c₁t t s - U))
      (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_const.fun_mul hcontH).fun_mul (h₁.cont_t.fun_sub continuousOn_const)
  have hEd : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun τ => ∫ s in (0 : ℝ)..1,
        (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) ^ 2)
      (∫ s in (0 : ℝ)..1, 2 *
        (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) * (c₁t t s - U))
      t := by
    intro t ht
    refine hasDerivAt_radial_integral (F := fun τ s =>
        (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) ^ 2)
      (hcontH.fun_pow 2) hcontH' (fun τ hτ s hs => ?_) ht
    have h := (((h₁.hasDerivAt_t τ hτ s hs).fun_sub (hm τ hτ)).sub_const
      (taylorArisCorrector a D U s)).fun_pow 2
    convert h using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  -- energy dissipation: `E' = -2 κ ∫ s (∂ₛ h)²`
  have hdiss : ∀ t : ℝ, 0 < t →
      (∫ s in (0 : ℝ)..1, 2 *
        (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) * (c₁t t s - U)) =
      -2 * (4 * D / a ^ 2) * ∫ s in (0 : ℝ)..1,
        s * (c₁s t s - -(a ^ 2 * U / (4 * D)) * (1 - s)) ^ 2 := by
    intro t ht
    have hct := slice_continuousOn h₁.cont_t ht
    have hcs := h₁.cont_s t ht
    have hc := slice_continuousOn h₁.cont ht
    have hIoo : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1), x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
      rwa [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun s => c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s)
      (v := fun s => s * c₁s t s - s * (-(a ^ 2 * U / (4 * D)) * (1 - s)))
      (u' := fun s => c₁s t s - -(a ^ 2 * U / (4 * D)) * (1 - s))
      (v' := fun s => (c₁t t s - U) / (4 * D / a ^ 2))
      (by rw [uIcc_of_le zero_le_one]; exact (hc.fun_sub continuousOn_const).fun_sub hBc.continuousOn)
      (by rw [uIcc_of_le zero_le_one]; exact (continuousOn_id.fun_mul hcs).fun_sub (by fun_prop))
      (fun x hx => ((h₁.hasDerivAt_s t ht x (hIoo x hx)).sub_const _).fun_sub
        (corrector_hasDerivAt a D U x))
      (fun x hx => by
        have hx' := hIoo x hx
        have hflux := (h₁.flux_differentiable t ht x hx').hasDerivAt
        have hB := ((hasDerivAt_id' x).fun_mul (((hasDerivAt_id' x).const_sub 1).const_mul
          (-(a ^ 2 * U / (4 * D)))))
        convert hflux.fun_sub hB using 1
        rw [h₁.transport t ht x hx']
        simp only [taylorArisShear]
        field_simp; ring)
      (hI _ (hcs.fun_sub (by fun_prop)))
      (hI _ ((hct.fun_sub continuousOn_const).div_const _))
    simp only [h₁.wall t ht, mul_zero, zero_mul, sub_zero, sub_self, mul_one, zero_sub] at hIBP
    have e1 : (∫ s in (0 : ℝ)..1, 2 *
        (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) * (c₁t t s - U)) =
        2 * (4 * D / a ^ 2) * ∫ s in (0 : ℝ)..1,
          (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) *
            ((c₁t t s - U) / (4 * D / a ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      field_simp
    have e2 : (∫ s in (0 : ℝ)..1, (c₁s t s - -(a ^ 2 * U / (4 * D)) * (1 - s)) *
        (s * c₁s t s - s * (-(a ^ 2 * U / (4 * D)) * (1 - s)))) =
        ∫ s in (0 : ℝ)..1, s * (c₁s t s - -(a ^ 2 * U / (4 * D)) * (1 - s)) ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by ring
    rw [e1, hIBP, e2]
    ring
  -- weighted Poincaré: `E ≤ ∫ s (∂ₛ h)²`
  have hpoinc : ∀ t : ℝ, 0 < t →
      (∫ s in (0 : ℝ)..1,
        (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) ^ 2) ≤
      ∫ s in (0 : ℝ)..1, s * (c₁s t s - -(a ^ 2 * U / (4 * D)) * (1 - s)) ^ 2 := by
    intro t ht
    have hc := slice_continuousOn h₁.cont ht
    refine weighted_poincare ((hc.fun_sub continuousOn_const).fun_sub hBc.continuousOn)
      ((h₁.cont_s t ht).fun_sub (by fun_prop))
      (fun x hx => ((h₁.hasDerivAt_s t ht x hx).sub_const _).fun_sub
        (corrector_hasDerivAt a D U x)) ?_
    rw [intervalIntegral.integral_sub (hI _ (hc.fun_sub continuousOn_const)) (hI _ hBc.continuousOn),
      intervalIntegral.integral_sub (hI _ hc) (hI _ continuousOn_const),
      intervalIntegral.integral_const, (taylor_aris_cell_problem ha hD U).2.2.2]
    simp
  -- Grönwall: `E(t) e^{2 κ t}` is antitone on `(0, ∞)`
  set κ := 4 * D / a ^ 2 with hκdef
  set E : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..1,
    (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) ^ 2 with hEdef
  have hF : ∀ t : ℝ, 0 < t → HasDerivAt (fun τ => E τ * Real.exp (2 * κ * τ))
      ((∫ s in (0 : ℝ)..1, 2 *
        (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) * (c₁t t s - U)) *
        Real.exp (2 * κ * t) + E t * (Real.exp (2 * κ * t) * (2 * κ * 1))) t :=
    fun t ht => (hEd t ht).fun_mul ((hasDerivAt_id' t).const_mul (2 * κ)).exp
  have hanti : AntitoneOn (fun τ => E τ * Real.exp (2 * κ * τ)) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun t ht => (hF t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hF t ht).deriv, hdiss t ht]
      have hP : E t ≤ _ := hpoinc t ht
      have hexp := Real.exp_pos (2 * κ * t)
      nlinarith [mul_le_mul_of_nonneg_left hP (le_of_lt (mul_pos hexp hκpos))]
  have hE0 : ∀ t, 0 ≤ E t := fun t =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hEbound : ∀ t : ℝ, 1 ≤ t →
      E t ≤ (E 1 * Real.exp (2 * κ * 1)) * Real.exp (-(2 * κ * t)) := by
    intro t ht
    have h := hanti (show (0 : ℝ) < 1 from one_pos) (show 0 < t by linarith) ht
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h
  have hexpT : Tendsto (fun t : ℝ => Real.exp (-(2 * κ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  have hEtends : Tendsto E atTop (𝓝 0) := by
    have hb := hexpT.const_mul (E 1 * Real.exp (2 * κ * 1))
    rw [mul_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall hE0) ((eventually_ge_atTop 1).mono hEbound)
  -- Cauchy–Schwarz: the shear moment converges
  set S := ∫ s in (0 : ℝ)..1, (1 : ℝ) * taylorArisShear U s ^ 2
  have hX : ∀ t : ℝ, 0 < t →
      ((∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) -
        ∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s) ^ 2 ≤ S * E t := by
    intro t ht
    have hc := slice_continuousOn h₁.cont ht
    have hhc : ContinuousOn (fun s =>
        c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) (Icc (0 : ℝ) 1) :=
      (hc.fun_sub continuousOn_const).fun_sub hBc.continuousOn
    have hsplit : (∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) =
        (∫ s in (0 : ℝ)..1, (1 : ℝ) * taylorArisShear U s *
          (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s)) +
        (∫ σ in (0 : ℝ)..1, c₁ t σ) * (∫ s in (0 : ℝ)..1, taylorArisShear U s) +
        ∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add,
        ← intervalIntegral.integral_add]
      · exact intervalIntegral.integral_congr fun x _ => by ring
      all_goals exact hI _ (by fun_prop)
    rw [hsplit, shear_integral, mul_zero, add_zero, add_sub_cancel_right]
    have hCS := weighted_integral_sq_le zero_le_one continuousOn_const hsh hhc
      (fun _ _ => zero_le_one)
    have e : (∫ s in (0 : ℝ)..1, (1 : ℝ) *
        (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) ^ 2) = E t := by
      simp only [one_mul, hEdef]
    rw [e] at hCS
    exact hCS
  have hsq : Tendsto (fun t => ((∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) -
      ∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s) ^ 2) atTop (𝓝 0) := by
    have hb := hEtends.const_mul S
    rw [mul_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => sq_nonneg _) ((eventually_gt_atTop 0).mono hX)
  have habs := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at habs
  have hzero : Tendsto (fun t => (∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) -
      ∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simp only [comp_apply, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, le_refl]) habs
  simpa using hzero.add_const
    (∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s)

/-- **Taylor–Aris variance rate from the moment equations.** For a uniform release, Aris's
first and second radial moment equations imply that the axial variance growth rate tends to
`2 (D + a² U² / (48 D))`. This is CE-12.3 with `hBalance` and `hRelax` discharged. -/
theorem taylor_aris_variance_rate_of_moment_equations {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c₁ c₁t c₁s c₂ c₂t c₂s : ℝ → ℝ → ℝ}
    (h₁ : TaylorArisRadialMoment (4 * D / a ^ 2) (fun _ s => U + taylorArisShear U s)
      c₁ c₁t c₁s)
    (h₂ : TaylorArisRadialMoment (4 * D / a ^ 2)
      (fun t s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D) c₂ c₂t c₂s) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, c₂ t s) - (∫ s in (0 : ℝ)..1, c₁ t s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) :=
  taylor_aris_asymptotic_variance_rate ha hD _
    (fun t => ∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s)
    ((eventually_gt_atTop 0).mono fun _ ht => taylor_aris_moment_balance ha hD h₁ h₂ ht)
    (taylor_aris_shear_moment_relaxation ha hD h₁)

end Coelestis.ChemicalEngineering
