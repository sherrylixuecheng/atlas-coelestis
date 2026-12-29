import Coelestis.ChemicalEngineering.TaylorArisTransport
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Taylor–Aris dispersion with a radially nonuniform release (CE-12)

Rounds 1–3 assume a release that is uniform over the cross-section, so that the zeroth axial
moment `c₀(t, s) = ∫ c(t, x, s) dx` is identically `1`. This module drops that assumption.

Setting. As in `TaylorArisTransport`: a classical solution `c(t, x, s)` of
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` (`s = (r/a)²`, `κ = 4 D / a²`) with axial decay and
an impermeable wall, now with an arbitrary initial profile, e.g. `c(0, x, s) = f(x) g(s)` with a
nonconstant `g`. The section mass `∫₀¹ c₀ ds` is the `s`-weighted (equivalently cross-sectional
area-weighted, since `ds = 2 r dr / a²`) total amount of solute.

Results.
* `taylor_aris_section_mass_conserved`: `∫₀¹ ∫ c(t, x, s) dx ds` is the same for all `t > 0`.
* `taylor_aris_zeroth_moment_relaxation`: `c₀(t, ·)` relaxes exponentially in `L²(0, 1)` to its
  mean `M`: `∫₀¹ (c₀(t) - M)² ≤ e^{-2 κ (t - t₀)} ∫₀¹ (c₀(t₀) - M)²` for `0 < t₀ ≤ t`.
* `taylor_aris_variance_rate_of_nonuniform_moments`: for Aris's radial moment equations with a
  nonuniform zeroth moment of unit mass, `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)`,
  `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u c₀`, `∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u c₁ + 2 D c₀`, the variance growth
  rate `d/dt (m₂ - m₁²)` tends to `2 (D + a² U² / (48 D))` as `t → ∞`. This is an asymptotic
  statement; at finite times the rate differs from Taylor's value.
* `taylor_aris_first_moment_equation_nonuniform`, `taylor_aris_second_moment_equation_nonuniform`:
  these two moment equations follow from the transport equation for any release.
* `taylor_aris_variance_rate_of_transport_nonuniform`: hence, for any classical solution with
  unit section mass, the variance rate tends to `2 (D + a² U² / (48 D))`.

Proof sketch. The diffusion term integrates to zero (no flux at axis and wall), so the section
mass is constant. For `E₀ = ∫ (c₀ - M)²`, integration by parts gives `E₀' = -2 κ ∫ s (∂ₛ c₀)²`,
and the weighted Poincaré (Wirtinger-type) inequality `∫₀¹ h² ≤ ∫₀¹ s (h')²` for zero-mean `h`
on `[0, 1]` — the inequality for the operator `∂ₛ (s ∂ₛ ·)` with first nonzero Neumann
eigenvalue `≥ 1` — gives `E₀' ≤ -2 κ E₀`. With `ρ = c₀ - 1` and `h = c₁ - m₁ - B` (`B` the
steady corrector), `∂ₜ h = κ ∂ₛ (s ∂ₛ h) + u ρ - ∫ u ρ`, so
`(∫ h²)' = -2 κ ∫ s (∂ₛ h)² + 2 ∫ h u ρ ≤ -κ ∫ h² + (4 U² / κ) E₀`, which forces `∫ h² → 0`.
The rate is `2 (D + ∫ (u - U) c₁ - m₁ ∫ u ρ)`; the shear moment tends to its corrector value as
in round 1, and `m₁ ∫ u ρ → 0` because `m₁` grows at most linearly while `∫ u ρ = O(e^{-κ t})`.

Not covered: identifying the mean `M` with the initial mass `∫ f ∫ g` (needs continuity up to `t = 0`), point
releases, and convergence of the full concentration profile.

Catalogue: CE-12 (extends CE-12.6 and CE-12.11–CE-12.12 to nonuniform releases).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

section NonuniformHelpers

private lemma nu_intI {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntervalIntegrable g volume 0 1 :=
  hg.intervalIntegrable_of_Icc zero_le_one

/-- If `(f t - L)²` is eventually below a function tending to zero, then `f t → L`. -/
private lemma nu_tendsto_of_sq_le {f g : ℝ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hle : ∀ᶠ t in atTop, (f t - L) ^ 2 ≤ g t) : Tendsto f atTop (𝓝 L) := by
  have hsq : Tendsto (fun t => (f t - L) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ => sq_nonneg _) hle
  have habs := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at habs
  have hzero : Tendsto (fun t => f t - L) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simp only [comp_apply, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, le_refl]) habs
  simpa using hzero.add_const L

/-- `K e^{-r t} → 0`. -/
private lemma nu_tendsto_exp {r : ℝ} (hr : 0 < r) (K : ℝ) :
    Tendsto (fun t : ℝ => K * Real.exp (-(r * t))) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-(r * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  simpa using h.const_mul K

/-- Comparison for `E' ≤ -r E + K e^{-2 r t}` on `[t₀, ∞)`: `E e^{r t} + (K/r) e^{-r t}` is
antitone. -/
private lemma nu_gronwall {r K t₀ : ℝ} (hr : 0 < r) {E E' : ℝ → ℝ}
    (hE : ∀ t, t₀ ≤ t → HasDerivAt E (E' t) t)
    (hle : ∀ t, t₀ < t → E' t ≤ -r * E t + K * Real.exp (-(2 * r * t))) {t : ℝ} (ht : t₀ ≤ t) :
    E t * Real.exp (r * t) + K / r * Real.exp (-(r * t)) ≤
      E t₀ * Real.exp (r * t₀) + K / r * Real.exp (-(r * t₀)) := by
  have hG : ∀ τ, t₀ ≤ τ → HasDerivAt
      (fun τ => E τ * Real.exp (r * τ) + K / r * Real.exp (-(r * τ)))
      (E' τ * Real.exp (r * τ) + E τ * (Real.exp (r * τ) * (r * 1)) +
        K / r * (Real.exp (-(r * τ)) * -(r * 1))) τ := fun τ hτ =>
    ((hE τ hτ).mul ((hasDerivAt_id' τ).const_mul r).exp).add
      (((hasDerivAt_id' τ).const_mul r).neg.exp.const_mul (K / r))
  have hanti : AntitoneOn (fun τ => E τ * Real.exp (r * τ) + K / r * Real.exp (-(r * τ)))
      (Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      (fun τ hτ => (hG τ hτ).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun τ hτ => (hG τ (le_of_lt hτ)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro τ hτ
      rw [(hG τ (le_of_lt hτ)).deriv]
      have h1 := mul_le_mul_of_nonneg_right (hle τ hτ) (Real.exp_pos (r * τ)).le
      have hsplit : Real.exp (-(2 * r * τ)) * Real.exp (r * τ) = Real.exp (-(r * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hK : K / r * (Real.exp (-(r * τ)) * -(r * 1)) = -(K * Real.exp (-(r * τ))) := by
        field_simp
      have hK2 : K * Real.exp (-(2 * r * τ)) * Real.exp (r * τ) = K * Real.exp (-(r * τ)) := by
        rw [mul_assoc, hsplit]
      rw [hK]
      nlinarith [h1, hK2]
  exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

/-- Energy identity: integration by parts against the radial flux, with a reference profile
`φ` whose flux `s φ'` has derivative `g / κ` and vanishes at the wall. -/
private lemma nu_energy_identity {κ : ℝ} (hκ : κ ≠ 0) {src c ct cs : ℝ → ℝ → ℝ}
    (hM : TaylorArisRadialMoment κ src c ct cs) {t : ℝ} (ht : 0 < t)
    (hsrc : ContinuousOn (src t) (Icc (0 : ℝ) 1)) (m : ℝ) {φ φ' g : ℝ → ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : Continuous φ') (hg : Continuous g)
    (hflux : ∀ s, HasDerivAt (fun σ => σ * φ' σ) (g s / κ) s) (hφ1 : φ' 1 = 0) :
    ∫ s in (0 : ℝ)..1, (c t s - m - φ s) * (ct t s - src t s - g s) =
      -κ * ∫ s in (0 : ℝ)..1, s * (cs t s - φ' s) ^ 2 := by
  have hct := slice_continuousOn hM.cont_t ht
  have hcs := hM.cont_s t ht
  have hc := slice_continuousOn hM.cont ht
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  have hIoo : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1), x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    rwa [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => c t s - m - φ s) (v := fun s => s * cs t s - s * φ' s)
    (u' := fun s => cs t s - φ' s) (v' := fun s => (ct t s - src t s - g s) / κ)
    (by
      rw [uIcc_of_le zero_le_one]
      exact (hc.fun_sub continuousOn_const).fun_sub hφc.continuousOn)
    (by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_id.fun_mul hcs).fun_sub (continuousOn_id.fun_mul hφ'.continuousOn))
    (fun x hx => ((hM.hasDerivAt_s t ht x (hIoo x hx)).sub_const m).fun_sub (hφ x))
    (fun x hx => by
      have hx' := hIoo x hx
      have hfl := (hM.flux_differentiable t ht x hx').hasDerivAt
      convert hfl.fun_sub (hflux x) using 1
      rw [hM.transport t ht x hx', sub_div, add_sub_cancel_right, mul_div_cancel_left₀ _ hκ])
    (nu_intI (hcs.fun_sub hφ'.continuousOn))
    (nu_intI (((hct.fun_sub hsrc).fun_sub hg.continuousOn).div_const κ))
  simp only [hM.wall t ht, hφ1, mul_zero, zero_mul, sub_self, zero_sub] at hIBP
  have e1 : ∫ s in (0 : ℝ)..1, (c t s - m - φ s) * (ct t s - src t s - g s) =
      κ * ∫ s in (0 : ℝ)..1, (c t s - m - φ s) * ((ct t s - src t s - g s) / κ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    field_simp
  have e2 : ∫ s in (0 : ℝ)..1, (cs t s - φ' s) * (s * cs t s - s * φ' s) =
      ∫ s in (0 : ℝ)..1, s * (cs t s - φ' s) ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [e1, hIBP, e2]
  ring

/-- Conservation of the section mass for the source-free radial equation. -/
private lemma nu_mass_const {κ : ℝ} (hκ : κ ≠ 0) {c ct cs : ℝ → ℝ → ℝ}
    (hM : TaylorArisRadialMoment κ (fun _ _ => 0) c ct cs) {t₁ t₂ : ℝ} (h₁ : 0 < t₁)
    (h₂ : 0 < t₂) : ∫ s in (0 : ℝ)..1, c t₁ s = ∫ s in (0 : ℝ)..1, c t₂ s := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun τ => ∫ s in (0 : ℝ)..1, c τ s) 0 t := by
    intro t ht
    have h := hasDerivAt_radial_integral hM.cont hM.cont_t hM.hasDerivAt_t ht
    rw [radial_transport_integral hκ hM ht continuousOn_const] at h
    simpa using h
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t (ht : t ∈ Ioi (0 : ℝ)) => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t (ht : t ∈ Ioi (0 : ℝ)) => (hd t ht).deriv) (mem_Ioi.2 h₁) (mem_Ioi.2 h₂)

/-- Exponential `L²` relaxation of a solution of the source-free radial equation to its mean. -/
private lemma nu_zeroth_decay {κ : ℝ} (hκ : 0 < κ) {c ct cs : ℝ → ℝ → ℝ}
    (hM : TaylorArisRadialMoment κ (fun _ _ => 0) c ct cs) {M : ℝ}
    (hmean : ∀ τ : ℝ, 0 < τ → ∫ s in (0 : ℝ)..1, c τ s = M) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) :
    ∫ s in (0 : ℝ)..1, (c t s - M) ^ 2 ≤
      (∫ s in (0 : ℝ)..1, (c t₀ s - M) ^ 2) * Real.exp (-(2 * κ * (t - t₀))) := by
  have hEd : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun τ => ∫ s in (0 : ℝ)..1, (c τ s - M) ^ 2)
      (∫ s in (0 : ℝ)..1, 2 * (c τ s - M) * ct τ s) τ := by
    intro τ hτ
    refine hasDerivAt_radial_integral (F := fun τ s => (c τ s - M) ^ 2)
      (F' := fun τ s => 2 * (c τ s - M) * ct τ s)
      ((hM.cont.fun_sub continuousOn_const).fun_pow 2)
      ((continuousOn_const.fun_mul (hM.cont.fun_sub continuousOn_const)).fun_mul hM.cont_t)
      (fun σ hσ s hs => ?_) hτ
    have h := ((hM.hasDerivAt_t σ hσ s hs).sub_const M).fun_pow 2
    convert h using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  have hdiss : ∀ τ : ℝ, 0 < τ → ∫ s in (0 : ℝ)..1, 2 * (c τ s - M) * ct τ s =
      -2 * κ * ∫ s in (0 : ℝ)..1, s * cs τ s ^ 2 := by
    intro τ hτ
    have h := nu_energy_identity hκ.ne' hM hτ continuousOn_const M (φ := fun _ => 0)
      (φ' := fun _ => 0) (g := fun _ => 0) (fun s => hasDerivAt_const s 0) continuous_const
      continuous_const (fun s => by simpa using hasDerivAt_const s (0 : ℝ)) rfl
    simp only [sub_zero] at h
    have e : ∫ s in (0 : ℝ)..1, 2 * (c τ s - M) * ct τ s =
        2 * ∫ s in (0 : ℝ)..1, (c τ s - M) * ct τ s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [e, h]
    ring
  have hP : ∀ τ : ℝ, 0 < τ →
      ∫ s in (0 : ℝ)..1, (c τ s - M) ^ 2 ≤ ∫ s in (0 : ℝ)..1, s * cs τ s ^ 2 := by
    intro τ hτ
    have hc := slice_continuousOn hM.cont hτ
    refine weighted_poincare (hc.fun_sub continuousOn_const) (hM.cont_s τ hτ)
      (fun x hx => (hM.hasDerivAt_s τ hτ x hx).sub_const M) ?_
    rw [intervalIntegral.integral_sub (nu_intI hc) intervalIntegrable_const, hmean τ hτ,
      intervalIntegral.integral_const]
    simp
  have hG := nu_gronwall (r := 2 * κ) (K := 0) (by linarith)
    (E := fun τ => ∫ s in (0 : ℝ)..1, (c τ s - M) ^ 2)
    (E' := fun τ => ∫ s in (0 : ℝ)..1, 2 * (c τ s - M) * ct τ s)
    (fun τ hτ => hEd τ (ht₀.trans_le hτ)) (fun τ hτ => by
      have hτ' : 0 < τ := ht₀.trans hτ
      nlinarith [hP τ hτ', hdiss τ hτ', hκ]) ht
  simp only [zero_div, zero_mul, add_zero] at hG
  rw [show -(2 * κ * (t - t₀)) = 2 * κ * t₀ - 2 * κ * t by ring, Real.exp_sub, ← mul_div_assoc,
    le_div_iff₀ (Real.exp_pos _)]
  exact hG

/-- Relaxation of the shear moment for a nonuniform zeroth moment of unit mass. -/
private lemma nu_shear_relaxation {a D U κ : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hκdef : κ = 4 * D / a ^ 2) {c₀ c₀t c₀s c₁ c₁t c₁s : ℝ → ℝ → ℝ}
    (h₀ : TaylorArisRadialMoment κ (fun _ _ => 0) c₀ c₀t c₀s)
    (h₁ : TaylorArisRadialMoment κ (fun t s => (U + taylorArisShear U s) * c₀ t s) c₁ c₁t c₁s)
    (hmean : ∀ τ : ℝ, 0 < τ → ∫ s in (0 : ℝ)..1, c₀ τ s = 1) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s)) := by
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hκ' := hκ.ne'
  have ha' := ha.ne'
  have hD' := hD.ne'
  have hsh : ContinuousOn (taylorArisShear U) (Icc (0 : ℝ) 1) :=
    Continuous.continuousOn (by unfold taylorArisShear; fun_prop)
  have hBc : Continuous (taylorArisCorrector a D U) := by unfold taylorArisCorrector; fun_prop
  have hBint : ∫ s in (0 : ℝ)..1, taylorArisCorrector a D U s = 0 :=
    (taylor_aris_cell_problem ha hD U).2.2.2
  have hflux : ∀ s, HasDerivAt (fun σ => σ * (-(a ^ 2 * U / (4 * D)) * (1 - σ)))
      (-taylorArisShear U s / κ) s := by
    intro s
    have h := (hasDerivAt_id' s).fun_mul (((hasDerivAt_id' s).const_sub 1).const_mul
      (-(a ^ 2 * U / (4 * D))))
    convert h using 1
    rw [hκdef]
    unfold taylorArisShear
    field_simp
    ring
  -- zeroth moment: `E₀(t) ≤ E₀(1) e^{2κ} e^{-2κt}` for `t ≥ 1`
  have hE₀ : ∀ τ : ℝ, 1 ≤ τ → ∫ s in (0 : ℝ)..1, (c₀ τ s - 1) ^ 2 ≤
      (∫ s in (0 : ℝ)..1, (c₀ 1 s - 1) ^ 2) * Real.exp (2 * κ) * Real.exp (-(2 * κ * τ)) := by
    intro τ hτ
    refine (nu_zeroth_decay hκ h₀ hmean one_pos hτ).trans (le_of_eq ?_)
    rw [mul_assoc _ (Real.exp (2 * κ)), ← Real.exp_add]
    congr 2
    ring
  have hE₀1 : 0 ≤ ∫ s in (0 : ℝ)..1, (c₀ 1 s - 1) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  -- energy of `h = c₁ - m₁ - B`, written as `∫ (c₁ - B)² - m₁²`
  have hc1B : ContinuousOn (uncurry fun τ s => c₁ τ s - taylorArisCorrector a D U s)
      (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    h₁.cont.fun_sub (hBc.comp continuous_snd).continuousOn
  have hEd : ∀ τ : ℝ, 0 < τ → HasDerivAt
      (fun τ => (∫ s in (0 : ℝ)..1, (c₁ τ s - taylorArisCorrector a D U s) ^ 2) -
        (∫ s in (0 : ℝ)..1, c₁ τ s) ^ 2)
      ((∫ s in (0 : ℝ)..1, 2 * (c₁ τ s - taylorArisCorrector a D U s) * c₁t τ s) -
        2 * (∫ s in (0 : ℝ)..1, c₁ τ s) * ∫ s in (0 : ℝ)..1, c₁t τ s) τ := by
    intro τ hτ
    have hA := hasDerivAt_radial_integral
      (F := fun τ s => (c₁ τ s - taylorArisCorrector a D U s) ^ 2)
      (F' := fun τ s => 2 * (c₁ τ s - taylorArisCorrector a D U s) * c₁t τ s)
      (hc1B.fun_pow 2) ((continuousOn_const.fun_mul hc1B).fun_mul h₁.cont_t)
      (fun σ hσ s hs => by
        have h := ((h₁.hasDerivAt_t σ hσ s hs).sub_const (taylorArisCorrector a D U s)).fun_pow 2
        convert h using 1
        simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]) hτ
    have hB := (hasDerivAt_radial_integral h₁.cont h₁.cont_t h₁.hasDerivAt_t hτ).fun_pow 2
    convert hA.fun_sub hB using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  have hEq : ∀ τ : ℝ, 0 < τ →
      (∫ s in (0 : ℝ)..1, (c₁ τ s - taylorArisCorrector a D U s) ^ 2) -
        (∫ s in (0 : ℝ)..1, c₁ τ s) ^ 2 =
      ∫ s in (0 : ℝ)..1,
        (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) ^ 2 := by
    intro τ hτ
    have hc := slice_continuousOn h₁.cont hτ
    have hfun : (fun s => (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) -
        taylorArisCorrector a D U s) ^ 2) = fun s =>
        (c₁ τ s - taylorArisCorrector a D U s) ^ 2 +
          (-2 * ∫ σ in (0 : ℝ)..1, c₁ τ σ) * (c₁ τ s - taylorArisCorrector a D U s) +
          (∫ σ in (0 : ℝ)..1, c₁ τ σ) ^ 2 := by
      ext s; ring
    rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (nu_intI hc) (nu_intI hBc.continuousOn), hBint,
      intervalIntegral.integral_const]
    · simp only [sub_zero, one_smul]
      ring
    all_goals exact nu_intI (by fun_prop)
  -- `h` has zero mean
  have hhint : ∀ τ : ℝ, 0 < τ → ∫ s in (0 : ℝ)..1,
      (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) = 0 := by
    intro τ hτ
    have hc := slice_continuousOn h₁.cont hτ
    rw [intervalIntegral.integral_sub (nu_intI (hc.fun_sub continuousOn_const))
      (nu_intI hBc.continuousOn), intervalIntegral.integral_sub (nu_intI hc)
      intervalIntegrable_const, hBint, intervalIntegral.integral_const]
    simp
  -- energy identity: `Ê' = -2 κ ∫ s (∂ₛ h)² + 2 ∫ h u ρ`
  have hderiv : ∀ τ : ℝ, 0 < τ →
      (∫ s in (0 : ℝ)..1, 2 * (c₁ τ s - taylorArisCorrector a D U s) * c₁t τ s) -
        2 * (∫ s in (0 : ℝ)..1, c₁ τ s) * (∫ s in (0 : ℝ)..1, c₁t τ s) =
      -2 * κ * (∫ s in (0 : ℝ)..1, s * (c₁s τ s - -(a ^ 2 * U / (4 * D)) * (1 - s)) ^ 2) +
        2 * ∫ s in (0 : ℝ)..1,
          (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) *
            ((U + taylorArisShear U s) * (c₀ τ s - 1)) := by
    intro τ hτ
    have hc := slice_continuousOn h₁.cont hτ
    have hct := slice_continuousOn h₁.cont_t hτ
    have hc0 := slice_continuousOn h₀.cont hτ
    have hid := nu_energy_identity hκ.ne' h₁ hτ
      (show ContinuousOn (fun s => (U + taylorArisShear U s) * c₀ τ s) (Icc (0 : ℝ) 1) by
        fun_prop)
      (∫ σ in (0 : ℝ)..1, c₁ τ σ) (φ := taylorArisCorrector a D U)
      (φ' := fun s => -(a ^ 2 * U / (4 * D)) * (1 - s)) (g := fun s => -taylorArisShear U s)
      (corrector_hasDerivAt a D U) (by fun_prop)
      (by unfold taylorArisShear; fun_prop) hflux (by simp)
    beta_reduce at hid
    have e1 : (∫ s in (0 : ℝ)..1, 2 * (c₁ τ s - taylorArisCorrector a D U s) * c₁t τ s) -
        2 * (∫ s in (0 : ℝ)..1, c₁ τ s) * (∫ s in (0 : ℝ)..1, c₁t τ s) =
        2 * ∫ s in (0 : ℝ)..1,
          (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) * c₁t τ s := by
      have hfun : (fun s => (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) -
          taylorArisCorrector a D U s) * c₁t τ s) = fun s =>
          (c₁ τ s - taylorArisCorrector a D U s) * c₁t τ s -
            (∫ σ in (0 : ℝ)..1, c₁ τ σ) * c₁t τ s := by
        ext s; ring
      have h2 : ∫ s in (0 : ℝ)..1, 2 * (c₁ τ s - taylorArisCorrector a D U s) * c₁t τ s =
          2 * ∫ s in (0 : ℝ)..1, (c₁ τ s - taylorArisCorrector a D U s) * c₁t τ s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, h2]
      · ring
      all_goals exact nu_intI (by fun_prop)
    have e2 : ∫ s in (0 : ℝ)..1,
        (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) *
          (c₁t τ s - (U + taylorArisShear U s) * c₀ τ s - -taylorArisShear U s) =
        (∫ s in (0 : ℝ)..1,
          (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) * c₁t τ s) -
        (∫ s in (0 : ℝ)..1,
          (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) *
            ((U + taylorArisShear U s) * (c₀ τ s - 1))) -
        U * ∫ s in (0 : ℝ)..1,
          (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub,
        ← intervalIntegral.integral_sub]
      · exact intervalIntegral.integral_congr fun s _ => by ring
      all_goals exact nu_intI (by fun_prop)
    linear_combination e1 - 2 * e2 + 2 * hid + 2 * U * hhint τ hτ
  -- Poincaré for `h`
  have hP : ∀ τ : ℝ, 0 < τ → ∫ s in (0 : ℝ)..1,
      (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) ^ 2 ≤
      ∫ s in (0 : ℝ)..1, s * (c₁s τ s - -(a ^ 2 * U / (4 * D)) * (1 - s)) ^ 2 := by
    intro τ hτ
    have hc := slice_continuousOn h₁.cont hτ
    exact weighted_poincare ((hc.fun_sub continuousOn_const).fun_sub hBc.continuousOn)
      ((h₁.cont_s τ hτ).fun_sub (by fun_prop))
      (fun x hx => ((h₁.hasDerivAt_s τ hτ x hx).sub_const _).fun_sub
        (corrector_hasDerivAt a D U x)) (hhint τ hτ)
  -- forcing: `2 ∫ h u ρ ≤ κ ∫ h² + (4 U² / κ) ∫ ρ²`
  have hcross : ∀ τ : ℝ, 0 < τ → 2 * (∫ s in (0 : ℝ)..1,
      (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) *
        ((U + taylorArisShear U s) * (c₀ τ s - 1))) ≤
      κ * (∫ s in (0 : ℝ)..1,
        (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) ^ 2) +
      4 * U ^ 2 / κ * ∫ s in (0 : ℝ)..1, (c₀ τ s - 1) ^ 2 := by
    intro τ hτ
    have hc := slice_continuousOn h₁.cont hτ
    have hc0 := slice_continuousOn h₀.cont hτ
    have hhc : ContinuousOn (fun s => c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) -
        taylorArisCorrector a D U s) (Icc (0 : ℝ) 1) :=
      (hc.fun_sub continuousOn_const).fun_sub hBc.continuousOn
    have hrho : ContinuousOn (fun s => c₀ τ s - 1) (Icc (0 : ℝ) 1) :=
      hc0.fun_sub continuousOn_const
    have hu' : ContinuousOn (fun s => U + taylorArisShear U s) (Icc (0 : ℝ) 1) :=
      continuousOn_const.fun_add hsh
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (f := fun s => 2 * ((c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s) *
        ((U + taylorArisShear U s) * (c₀ τ s - 1))))
      (g := fun s => κ * (c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) -
        taylorArisCorrector a D U s) ^ 2 + 4 * U ^ 2 / κ * (c₀ τ s - 1) ^ 2)
      (nu_intI (continuousOn_const.fun_mul (hhc.fun_mul (hu'.fun_mul hrho))))
      (nu_intI ((continuousOn_const.fun_mul (hhc.fun_pow 2)).fun_add
        (continuousOn_const.fun_mul (hrho.fun_pow 2)))) (fun s hs => by
        have hu : (U + taylorArisShear U s) ^ 2 ≤ 4 * U ^ 2 := by
          unfold taylorArisShear
          nlinarith [mul_nonneg (sq_nonneg U) (mul_nonneg hs.1 (by linarith [hs.2] :
            (0 : ℝ) ≤ 2 - s))]
        set H := c₁ τ s - (∫ σ in (0 : ℝ)..1, c₁ τ σ) - taylorArisCorrector a D U s
        set V := U + taylorArisShear U s
        set R := c₀ τ s - 1
        have key : 2 * (H * (V * R)) ≤ κ * H ^ 2 + (V * R) ^ 2 / κ := by
          rw [← sub_nonneg]
          have e : κ * H ^ 2 + (V * R) ^ 2 / κ - 2 * (H * (V * R)) =
              (κ * H - V * R) ^ 2 / κ := by
            field_simp
            ring
          rw [e]
          positivity
        have h2 : (V * R) ^ 2 / κ ≤ 4 * U ^ 2 / κ * R ^ 2 := by
          rw [div_mul_eq_mul_div]
          gcongr
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
        linarith)
    beta_reduce at hmono
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    · exact hmono
    · exact nu_intI (continuousOn_const.fun_mul (hhc.fun_pow 2))
    · exact nu_intI (continuousOn_const.fun_mul (hrho.fun_pow 2))
  -- comparison: `Ê' ≤ -κ Ê + K e^{-2κt}`
  set K := 4 * U ^ 2 / κ * ((∫ s in (0 : ℝ)..1, (c₀ 1 s - 1) ^ 2) * Real.exp (2 * κ)) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (div_nonneg (by positivity) hκ.le)
      (mul_nonneg hE₀1 (Real.exp_pos _).le)
  have hG : ∀ t : ℝ, 1 ≤ t →
      ((∫ s in (0 : ℝ)..1, (c₁ t s - taylorArisCorrector a D U s) ^ 2) -
        (∫ s in (0 : ℝ)..1, c₁ t s) ^ 2) * Real.exp (κ * t) +
        K / κ * Real.exp (-(κ * t)) ≤
      ((∫ s in (0 : ℝ)..1, (c₁ 1 s - taylorArisCorrector a D U s) ^ 2) -
        (∫ s in (0 : ℝ)..1, c₁ 1 s) ^ 2) * Real.exp (κ * 1) +
        K / κ * Real.exp (-(κ * 1)) := fun t ht =>
    nu_gronwall (r := κ) (K := K) (t₀ := 1) hκ
      (E := fun τ => (∫ s in (0 : ℝ)..1, (c₁ τ s - taylorArisCorrector a D U s) ^ 2) -
        (∫ s in (0 : ℝ)..1, c₁ τ s) ^ 2)
      (E' := fun τ => (∫ s in (0 : ℝ)..1, 2 * (c₁ τ s - taylorArisCorrector a D U s) * c₁t τ s) -
        2 * (∫ s in (0 : ℝ)..1, c₁ τ s) * ∫ s in (0 : ℝ)..1, c₁t τ s)
      (fun τ hτ => hEd τ (by linarith)) (fun τ hτ => by
        have hτ' : 0 < τ := by linarith
        rw [hderiv τ hτ', hEq τ hτ']
        have h1 := mul_le_mul_of_nonneg_left (hP τ hτ') hκ.le
        have h2 := hcross τ hτ'
        have h3 := mul_le_mul_of_nonneg_left (hE₀ τ hτ.le)
          (div_nonneg (by positivity) hκ.le : (0 : ℝ) ≤ 4 * U ^ 2 / κ)
        rw [hK]
        nlinarith [h1, h2, h3]) ht
  -- hence `∫ h² ≤ C e^{-κ t}`
  set C := ((∫ s in (0 : ℝ)..1, (c₁ 1 s - taylorArisCorrector a D U s) ^ 2) -
    (∫ s in (0 : ℝ)..1, c₁ 1 s) ^ 2) * Real.exp (κ * 1) + K / κ * Real.exp (-(κ * 1)) with hC
  have hEh : ∀ t : ℝ, 1 ≤ t → ∫ s in (0 : ℝ)..1,
      (c₁ t s - (∫ σ in (0 : ℝ)..1, c₁ t σ) - taylorArisCorrector a D U s) ^ 2 ≤
      C * Real.exp (-(κ * t)) := by
    intro t ht
    rw [← hEq t (by linarith), Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    have hKt : 0 ≤ K / κ * Real.exp (-(κ * t)) :=
      mul_nonneg (div_nonneg hK0 hκ.le) (Real.exp_pos _).le
    linarith [hG t ht]
  -- Cauchy–Schwarz: the shear moment converges
  refine nu_tendsto_of_sq_le (nu_tendsto_exp hκ
    ((∫ s in (0 : ℝ)..1, (1 : ℝ) * taylorArisShear U s ^ 2) * C)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have htp : 0 < t := by linarith
  have hc := slice_continuousOn h₁.cont htp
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
    all_goals exact nu_intI (by fun_prop)
  rw [hsplit, shear_integral, mul_zero, add_zero, add_sub_cancel_right]
  have hCS := weighted_integral_sq_le zero_le_one continuousOn_const hsh hhc (fun _ _ => zero_le_one)
  simp only [one_mul] at hCS ⊢
  have hS0 : 0 ≤ ∫ s in (0 : ℝ)..1, taylorArisShear U s ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  calc _ ≤ _ := hCS
    _ ≤ (∫ s in (0 : ℝ)..1, taylorArisShear U s ^ 2) * (C * Real.exp (-(κ * t))) :=
        mul_le_mul_of_nonneg_left (hEh t ht) hS0
    _ = _ := by ring

end NonuniformHelpers

/-- **Conservation of section mass.** For a classical solution of the transport equation with
axial decay and an impermeable wall (`κ ≠ 0`), the total amount of solute
`∫₀¹ ∫ c(t, x, s) dx ds` is the same at all times `t > 0`, whatever the initial profile. -/
theorem taylor_aris_section_mass_conserved {κ D : ℝ} (hκ : κ ≠ 0) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) :
    ∫ s in (0 : ℝ)..1, ∫ x, c t₁ x s = ∫ s in (0 : ℝ)..1, ∫ x, c t₂ x s :=
  nu_mass_const hκ (taylor_aris_zeroth_moment_equation hc) ht₁ ht₂

/-- **Relaxation of the zeroth moment.** For a classical solution of the transport equation with
axial decay and an impermeable wall (`κ > 0`) and an arbitrary initial profile, the
cross-sectional profile `c₀(t, s) = ∫ c(t, x, s) dx` relaxes exponentially in `L²(0, 1)` to its
mean `M = ∫₀¹ c₀(t₀, s) ds` (the same for every `t₀ > 0`):
`∫₀¹ (c₀(t) - M)² ≤ e^{-2 κ (t - t₀)} ∫₀¹ (c₀(t₀) - M)²` for `0 < t₀ ≤ t`. -/
theorem taylor_aris_zeroth_moment_relaxation {κ D : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) :
    ∫ s in (0 : ℝ)..1, ((∫ x, c t x s) - ∫ σ in (0 : ℝ)..1, ∫ x, c t₀ x σ) ^ 2 ≤
      (∫ s in (0 : ℝ)..1, ((∫ x, c t₀ x s) - ∫ σ in (0 : ℝ)..1, ∫ x, c t₀ x σ) ^ 2) *
        Real.exp (-(2 * κ * (t - t₀))) :=
  nu_zeroth_decay hκ (taylor_aris_zeroth_moment_equation hc)
    (fun _ hτ => nu_mass_const hκ.ne' (taylor_aris_zeroth_moment_equation hc) hτ ht₀) ht₀ ht

/-- **Taylor–Aris variance rate with a nonuniform zeroth moment.** For Aris's radial moment
equations in Poiseuille flow with a cross-sectionally nonuniform zeroth moment `c₀` of unit
section mass, `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)`, `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u c₀`,
`∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u c₁ + 2 D c₀` (`κ = 4 D / a²`, no wall flux), the time derivative of
the axial variance `∫₀¹ c₂ ds - (∫₀¹ c₁ ds)²` tends to `2 (D + a² U² / (48 D))` as `t → ∞`.
With `c₀ ≡ 1` this is CE-12.6. -/
theorem taylor_aris_variance_rate_of_nonuniform_moments {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c₀ c₀t c₀s c₁ c₁t c₁s c₂ c₂t c₂s : ℝ → ℝ → ℝ}
    (h₀ : TaylorArisRadialMoment (4 * D / a ^ 2) (fun _ _ => 0) c₀ c₀t c₀s)
    (h₁ : TaylorArisRadialMoment (4 * D / a ^ 2)
      (fun t s => (U + taylorArisShear U s) * c₀ t s) c₁ c₁t c₁s)
    (h₂ : TaylorArisRadialMoment (4 * D / a ^ 2)
      (fun t s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D * c₀ t s) c₂ c₂t c₂s)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hnorm : ∫ s in (0 : ℝ)..1, c₀ t₀ s = 1) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, c₂ t s) - (∫ s in (0 : ℝ)..1, c₁ t s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 4 * D / a ^ 2 := ⟨_, rfl⟩
  rw [← hκdef] at h₀ h₁ h₂
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hsh : ContinuousOn (taylorArisShear U) (Icc (0 : ℝ) 1) :=
    Continuous.continuousOn (by unfold taylorArisShear; fun_prop)
  have hmean : ∀ τ : ℝ, 0 < τ → ∫ s in (0 : ℝ)..1, c₀ τ s = 1 :=
    fun τ hτ => (nu_mass_const hκ.ne' h₀ hτ ht₀).trans hnorm
  -- the drift of the first moment: `m₁' = U + y`, `y = ∫ u (c₀ - 1)`
  have hI1 : ∀ t : ℝ, 0 < t → ∫ s in (0 : ℝ)..1, c₁t t s =
      U + ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1) := by
    intro t ht
    have hc0 := slice_continuousOn h₀.cont ht
    have e : ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * c₀ t s =
        U + ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1) := by
      have hfun : (fun s => (U + taylorArisShear U s) * c₀ t s) = fun s =>
          (U + taylorArisShear U s) * (c₀ t s - 1) + (U + taylorArisShear U s) := by
        ext s; ring
      rw [hfun, intervalIntegral.integral_add,
        intervalIntegral.integral_add intervalIntegrable_const (nu_intI hsh),
        shear_integral, intervalIntegral.integral_const]
      · simp only [sub_zero, one_smul, add_zero]
        ring
      all_goals exact nu_intI (by fun_prop)
    exact (radial_transport_integral hκ.ne' h₁ ht (show ContinuousOn
      (fun s => (U + taylorArisShear U s) * c₀ t s) (Icc (0 : ℝ) 1) by fun_prop)).trans e
  have hm₁ : ∀ t : ℝ, 0 < t → HasDerivAt (fun τ => ∫ s in (0 : ℝ)..1, c₁ τ s)
      (U + ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1)) t := by
    intro t ht
    have h := hasDerivAt_radial_integral h₁.cont h₁.cont_t h₁.hasDerivAt_t ht
    rwa [hI1 t ht] at h
  -- the variance balance
  have hbal : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun t => (∫ s in (0 : ℝ)..1, c₂ t s) - (∫ s in (0 : ℝ)..1, c₁ t s) ^ 2)
      (2 * (D + ((∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) -
        (∫ s in (0 : ℝ)..1, c₁ t s) *
          ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1)))) t := by
    intro t ht
    have hc0 := slice_continuousOn h₀.cont ht
    have hc1 := slice_continuousOn h₁.cont ht
    have e2 : ∫ s in (0 : ℝ)..1, (2 * (U + taylorArisShear U s) * c₁ t s + 2 * D * c₀ t s) =
        2 * U * (∫ s in (0 : ℝ)..1, c₁ t s) +
          2 * (∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) + 2 * D := by
      have hfun : (fun s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D * c₀ t s) =
          fun s => (2 * U) * c₁ t s + 2 * (taylorArisShear U s * c₁ t s) +
            (2 * D) * c₀ t s := by
        ext s; ring
      rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hmean t ht]
      · ring
      all_goals exact nu_intI (by fun_prop)
    have hm₂ := hasDerivAt_radial_integral h₂.cont h₂.cont_t h₂.hasDerivAt_t ht
    rw [(radial_transport_integral hκ.ne' h₂ ht (show ContinuousOn
      (fun s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D * c₀ t s) (Icc (0 : ℝ) 1) by
        fun_prop)).trans e2] at hm₂
    convert hm₂.fun_sub ((hm₁ t ht).fun_pow 2) using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring
  refine taylor_aris_asymptotic_variance_rate ha hD _
    (fun t => (∫ s in (0 : ℝ)..1, taylorArisShear U s * c₁ t s) -
      (∫ s in (0 : ℝ)..1, c₁ t s) * ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1))
    ((eventually_gt_atTop 0).mono hbal) ?_
  -- relaxation of the shear moment and decay of the drift correction `m₁ y`
  have hS := nu_shear_relaxation ha hD hκdef h₀ h₁ hmean
  suffices hprod : Tendsto (fun t => (∫ s in (0 : ℝ)..1, c₁ t s) *
      ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1)) atTop (𝓝 0) by
    have h := hS.sub hprod
    rwa [sub_zero] at h
  obtain ⟨Su, hSu⟩ : ∃ Su : ℝ, Su = ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = ∫ s in (0 : ℝ)..1, (c₀ 1 s - 1) ^ 2 := ⟨_, rfl⟩
  have hSu0 : 0 ≤ Su := by
    rw [hSu]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hE₁0 : 0 ≤ E₁ := by
    rw [hE₁]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  -- `y² ≤ Su E₁ e^{-2κ(t-1)}`
  have hy : ∀ t : ℝ, 1 ≤ t →
      (∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1)) ^ 2 ≤
        Su * E₁ * Real.exp (-(2 * κ * (t - 1))) := by
    intro t ht
    have hc0 := slice_continuousOn h₀.cont (by linarith : (0 : ℝ) < t)
    have hCS := weighted_integral_sq_le zero_le_one continuousOn_const (by fun_prop :
      ContinuousOn (fun s => U + taylorArisShear U s) (Icc (0 : ℝ) 1))
      (hc0.fun_sub (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1)))
      (fun _ _ => zero_le_one)
    simp only [one_mul] at hCS
    have hdec := nu_zeroth_decay hκ h₀ hmean one_pos ht
    have hS0 : 0 ≤ ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    rw [hSu, hE₁, mul_assoc]
    exact hCS.trans (mul_le_mul_of_nonneg_left hdec hS0)
  -- `|m₁(t)| ≤ |m₁(1)| + L (t - 1)`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |U| + 1 + Su * E₁ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; nlinarith [abs_nonneg U, mul_nonneg hSu0 hE₁0]
  have hm₁b : ∀ t : ℝ, 1 ≤ t →
      |∫ s in (0 : ℝ)..1, c₁ t s| ≤ |∫ s in (0 : ℝ)..1, c₁ 1 s| + L * (t - 1) := by
    intro t ht
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun τ => ∫ s in (0 : ℝ)..1, c₁ τ s)
      (f' := fun τ => U + ∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ τ s - 1))
      (C := L) (a := 1) (b := t)
      (fun x hx => (hm₁ x (by linarith [hx.1])).hasDerivWithinAt)
      (fun x hx => by
        have h := hy x hx.1
        have hexp : Real.exp (-(2 * κ * (x - 1))) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hx.1, hκ])
        have hyy : (∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ x s - 1)) ^ 2 ≤
            Su * E₁ := by
          calc _ ≤ _ := h
            _ ≤ Su * E₁ * 1 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hSu0 hE₁0)
            _ = _ := mul_one _
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        have hab : |∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ x s - 1)| ≤
            1 + (∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ x s - 1)) ^ 2 := by
          nlinarith [abs_nonneg (∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ x s - 1)),
            sq_abs (∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ x s - 1)),
            sq_nonneg (|∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ x s - 1)| - 1)]
        rw [hL]
        linarith)
      t ⟨ht, le_rfl⟩
    beta_reduce at hmv
    rw [Real.norm_eq_abs] at hmv
    have := abs_sub_abs_le_abs_sub (∫ s in (0 : ℝ)..1, c₁ t s) (∫ s in (0 : ℝ)..1, c₁ 1 s)
    linarith
  -- `(m₁ y)² ≤ A² Su E₁ e^{2κ} e^{-κt}` with `A = |m₁(1)| + 2 L / κ`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |∫ s in (0 : ℝ)..1, c₁ 1 s| + 2 * L / κ := ⟨_, rfl⟩
  refine nu_tendsto_of_sq_le (nu_tendsto_exp hκ (A ^ 2 * (Su * E₁) * Real.exp (2 * κ))) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hm := hm₁b t ht
  have hexp := Real.add_one_le_exp (κ * t / 2)
  have hexp1 : 1 ≤ Real.exp (κ * t / 2) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hκ.le (by linarith)) zero_le_two)
  have hbound : |∫ s in (0 : ℝ)..1, c₁ t s| ≤ A * Real.exp (κ * t / 2) := by
    have h1 : L * (t - 1) ≤ 2 * L / κ * Real.exp (κ * t / 2) := by
      have : t ≤ 2 / κ * Real.exp (κ * t / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
        nlinarith
      calc L * (t - 1) ≤ L * t := by nlinarith
        _ ≤ L * (2 / κ * Real.exp (κ * t / 2)) := mul_le_mul_of_nonneg_left this hL0
        _ = _ := by ring
    have h3 : |∫ s in (0 : ℝ)..1, c₁ 1 s| ≤
        |∫ s in (0 : ℝ)..1, c₁ 1 s| * Real.exp (κ * t / 2) :=
      le_mul_of_one_le_right (abs_nonneg _) hexp1
    rw [hA]
    nlinarith
  have hsq : (∫ s in (0 : ℝ)..1, c₁ t s) ^ 2 ≤ (A * Real.exp (κ * t / 2)) ^ 2 :=
    sq_le_sq' (abs_le.1 hbound).1 (abs_le.1 hbound).2
  have hyt := hy t ht
  have hexpid : Real.exp (κ * t / 2) ^ 2 * Real.exp (-(2 * κ * (t - 1))) =
      Real.exp (2 * κ) * Real.exp (-(κ * t)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc ((∫ s in (0 : ℝ)..1, c₁ t s) *
        (∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1)) - 0) ^ 2
      = (∫ s in (0 : ℝ)..1, c₁ t s) ^ 2 *
        (∫ s in (0 : ℝ)..1, (U + taylorArisShear U s) * (c₀ t s - 1)) ^ 2 := by ring
    _ ≤ (A * Real.exp (κ * t / 2)) ^ 2 * (Su * E₁ * Real.exp (-(2 * κ * (t - 1)))) :=
        mul_le_mul hsq hyt (sq_nonneg _) (sq_nonneg _)
    _ = A ^ 2 * (Su * E₁) * (Real.exp (κ * t / 2) ^ 2 * Real.exp (-(2 * κ * (t - 1)))) := by
        ring
    _ = _ := by rw [hexpid]; ring

/-- **First radial moment equation, nonuniform release.** For a classical solution of the
transport equation in Poiseuille flow with axial decay and an impermeable wall, the first axial
moment `c₁ = ∫ x c dx` solves `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u(s) c₀` with no wall flux, where
`c₀ = ∫ c dx` need not be uniform (Aris's equation, p = 1). -/
theorem taylor_aris_first_moment_equation_nonuniform {κ D U : ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D (fun s => U + taylorArisShear U s) c ct cx cxx cs cf) :
    TaylorArisRadialMoment κ (fun t s => (U + taylorArisShear U s) * ∫ x, c t x s)
      (fun t s => ∫ x, x * c t x s) (fun t s => ∫ x, x * ct t x s)
      (fun t s => ∫ x, x * cs t x s) := by
  have hM := radial_moment_of_axial hc (p := 1) (by norm_num)
    (source := fun t s => (U + taylorArisShear U s) * ∫ x, c t x s) fun t ht s hs => by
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
      simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero] at hA hB
      rw [hzero] at hB
      rw [moment_transport_split hc (p := 1) (by norm_num) ht hs]
      simp only [pow_one]
      rw [hA, hB]
      ring
  simpa only [pow_one] using hM

/-- **Second radial moment equation, nonuniform release.** Under the hypotheses of the first, the
second axial moment `c₂ = ∫ x² c dx` solves `∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u(s) c₁ + 2 D c₀` with no
wall flux (Aris's equation, p = 2). -/
theorem taylor_aris_second_moment_equation_nonuniform {κ D U : ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D (fun s => U + taylorArisShear U s) c ct cx cxx cs cf) :
    TaylorArisRadialMoment κ
      (fun t s => 2 * (U + taylorArisShear U s) * (∫ x, x * c t x s) + 2 * D * ∫ x, c t x s)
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
  simp only [Nat.reduceAdd, zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero,
    Nat.cast_one] at hA hB hC
  rw [hC] at hB
  rw [moment_transport_split hc (p := 2) (by norm_num) ht hs, hA, hB]
  ring

/-- **Taylor–Aris variance rate for a nonuniform release.** For a classical solution of the
transport equation in Poiseuille flow with axial decay and an impermeable wall, with any initial
profile of unit section mass (`∫₀¹ ∫ c dx ds = 1` at one time `t₀ > 0`, hence at all), the time
derivative of the axial variance `∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²` tends to
`2 (D + a² U² / (48 D))` as `t → ∞`. -/
theorem taylor_aris_variance_rate_of_transport_nonuniform {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hnorm : ∫ s in (0 : ℝ)..1, ∫ x, c t₀ x s = 1) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) :=
  taylor_aris_variance_rate_of_nonuniform_moments ha hD
    (c₀ := fun t s => ∫ x, c t x s) (c₁ := fun t s => ∫ x, x * c t x s)
    (c₂ := fun t s => ∫ x, x ^ 2 * c t x s)
    (taylor_aris_zeroth_moment_equation hc) (taylor_aris_first_moment_equation_nonuniform hc)
    (taylor_aris_second_moment_equation_nonuniform hc) ht₀ hnorm

end Coelestis.ChemicalEngineering
