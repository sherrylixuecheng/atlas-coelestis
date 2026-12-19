import Coelestis.DefectsDiffusion.DiffusionSolutions
import Coelestis.DefectsDiffusion.Darken
import Mathlib.Analysis.Calculus.LHopital

/-!
# EC-18 · Sand equation for the chronopotentiometric transition time (proof)

Proofs of the statements in `CoelestisStatements/Electrochemistry/SandEquation.lean`, under the
same names.

**Theory.** A planar electrode sits at `x = 0` in a solution occupying `x > 0`. The solution
initially holds one electroactive species at the uniform bulk concentration `c*`. From `t = 0` a
constant current density `i` is forced through the electrode, and the `n`-electron reaction
consumes the species at the surface. Transport is by semi-infinite linear diffusion only (no
migration, no convection): Fick's second law `∂c/∂t = D ∂²c/∂x²` with constant `D > 0`. Faraday's
law fixes the molar flux into the electrode, `D ∂c/∂x(t, 0) = j` with `j = i/(n F)`. The
solution (Sand 1901) is

  `c(t, x) = c* − 2 j √(t/(π D)) · exp(−x²/(4 D t)) + (j x / D) · erfc(x / (2√(D t)))`,

with `erfc = 1 − erf`. Its surface value falls as `√t`,

  `c(t, 0) = c* − 2 i √t / (n F √(π D))`,

and reaches zero at the transition time `τ` given by Sand's equation

  `i √τ = n F c* √(π D) / 2`,   i.e.   `τ = π D (n F c*)² / (4 i²)`.

**Results.**
* EC-18.1 `sand_diffusion_equation`: for `D > 0`, `t > 0` the profile is `C²` in `x` and
  satisfies Fick's second law at every point `(t, x)`.
* EC-18.2 `sand_flux_boundary`: the constant-flux boundary condition `D ∂c/∂x(t, 0) = i/(n F)`;
  equivalently, with CE-06/DD-07's Fick flux `J = intrinsicFlux (fun _ => D) (c t)`, the current
  density carried by the species is `−n F J(t, 0) = i` (for `n F ≠ 0`).
* EC-18.3 `sand_tendsto_bulk`: `c(t, x) → c*` as `x → ∞` at every `t > 0` (bulk far away).
* EC-18.4 `sand_tendsto_initial`: `c(t, x) → c*` as `t → 0⁺` at every `x ≥ 0` (initial
  condition, including at the electrode surface).
* EC-18.5 `sand_surface`: the surface concentration `c(t, 0) = c* − 2 i √t / (n F √(π D))`.
* EC-18.6 `sand_equation`: `c(τ, 0) = 0` if and only if `i √τ = n F c* √(π D) / 2`.
* EC-18.7 `sand_transition_time`: for `i > 0`, `n F > 0`, `c* > 0` the time
  `τ = π D (n F c*)² / (4 i²)` is positive, satisfies Sand's equation and `c(τ, 0) = 0`, the
  surface concentration is positive at every earlier time, and `τ` is the only time at which it
  vanishes.

**Setting and assumptions.** One space dimension; `D > 0` (and `t > 0` where the profile is
used) are explicit hypotheses; `n`, `F`, `i`, `c*` are arbitrary reals except in EC-18.7
(physically `n > 0`, `F` the Faraday constant, `i > 0` for a consuming reaction, `c* > 0`). The
profile takes the molar flux `j` as a parameter and the theorems apply it at `j = i/(n F)`. The
PDE is stated pointwise (`HasDerivAt` in `t`, `deriv (deriv ·)` in `x`) on the whole line, which
contains the physical domain `x > 0`; the error function is DD-06's
`erf z = (2/√π) ∫₀^z e^{−s²} ds`. Lean's conventions (`√t = 0` for `t < 0`, `x / 0 = 0`) make
EC-18.5–7 hold for every real time; only `t ≥ 0` is physical.

**Not covered.** Uniqueness of the solution of the initial–boundary-value problem (it needs a
growth or boundedness condition and is not proved here): the statement is that this explicit
profile *is a* solution with the right boundary, far-field and initial behaviour, and that its
surface value reaches zero exactly at Sand's `τ`. Also not covered: the behaviour after `τ`
(a second electrode reaction takes over and the formula no longer applies), migration and
convection, double-layer charging, non-planar electrodes, several electroactive species,
current-reversal and programmed-current chronopotentiometry, and the potential–time curve
(Karaoglanoff equation).

**Proof sketch.** For `t > 0`, `√(t/(π D)) · exp(−x²/(4Dt)) = t · g(t, x)` with `g` DD-06's
thin-film profile of unit amount, `g = exp(−x²/(4Dt))/√(π D t)`. DD-06 gives
`∂ₓ erf(x/(2√(Dt))) = g` and `∂ₜ erf(x/(2√(Dt))) = −x/(2t) · g`. The two `x g` terms cancel in
`∂ₓc`, leaving `∂ₓc = (j/D) erfc(x/(2√(Dt)))`, which is DD-06's diffusion-couple profile with
`c₁ = 2j/D`, `c₂ = 0`; so `C²` smoothness and `∂ₓ²c = −(j/D) g` come from DD-06. In time,
`∂ₜ(t g) = g (1/2 + x²/(4Dt))`, so `∂ₜc = −2j g (1/2 + x²/(4Dt)) + j x²/(2Dt) · g = −j g = D ∂ₓ²c`.
At `x = 0`, `erf 0 = 0` gives the flux condition. The far-field limit uses `exp(−x²/(4Dt)) → 0`
and `z erfc z → 0`, proved by L'Hôpital's rule against `1/z` (the derivative ratio is
`(2/√π) z² e^{−z²} → 0`). The initial limit uses `√(t/(πD)) → 0` with the bounded factor
`exp(·) ≤ 1`, and `erfc(x/(2√(Dt))) → 0` for `x > 0` (DD-06). The surface formula is
`√(t/(πD)) = √t/√(πD)`; the transition time is `τ = s²` with `s = n F c* √(πD)/(2i)`, and
`c(t, 0) = 2i(s − √t)/(n F √(πD))` vanishes exactly at `√t = s`.

Catalogue id: EC-18.
-/

namespace Coelestis.Electrochemistry

set_option autoImplicit false

open Real Set Filter Topology Coelestis.DefectsDiffusion

/-- The Sand concentration profile under a constant molar flux `j` into the electrode,
`c(t, x) = c* − 2 j √(t/(π D)) · exp(−x²/(4 D t)) + (j x / D) · erfc(x / (2√(D t)))`, with
`erfc = 1 − erf` and DD-06's error function. The electrochemical case is `j = i/(n F)`. -/
noncomputable def sandProfile (cStar j D t x : ℝ) : ℝ :=
  cStar - 2 * j * Real.sqrt (t / (π * D)) * Real.exp (-x ^ 2 / (4 * D * t)) +
    j * x / D * (1 - erf (x / (2 * Real.sqrt (D * t))))

/-- Sand's transition time `τ = π D (n F c*)² / (4 i²)`. -/
noncomputable def sandTransitionTime (n F i cStar D : ℝ) : ℝ :=
  π * D * (n * F * cStar) ^ 2 / (4 * i ^ 2)

private lemma sqrt_div_pi_mul {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    √(t / (π * D)) = t / √(π * D * t) := by
  have hs : 0 < √(π * D * t) := Real.sqrt_pos.mpr (by positivity)
  rw [eq_div_iff hs.ne', ← Real.sqrt_mul (by positivity)]
  rw [show t / (π * D) * (π * D * t) = t ^ 2 by field_simp, Real.sqrt_sq ht.le]

private lemma sandProfile_eq {cStar j D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    sandProfile cStar j D t x = cStar - 2 * j * t * thinFilmProfile 1 D t x +
      j * x / D * (1 - erf (x / (2 * √(D * t)))) := by
  rw [sandProfile, thinFilmProfile, sqrt_div_pi_mul hD ht]
  ring

private lemma erf_scaled_hasDerivAt_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => erf (y / (2 * √(D * t)))) (thinFilmProfile 1 D t x) x := by
  have h := diffusionCoupleProfile_hasDerivAt_x (c₁ := -1) (c₂ := 1) hD ht x
  convert h using 1
  · funext y; simp only [diffusionCoupleProfile]; ring
  · norm_num

private lemma erf_scaled_hasDerivAt_t {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => erf (x / (2 * √(D * s)))) (-x / (2 * t) * thinFilmProfile 1 D t x) t := by
  have h := diffusionCoupleProfile_hasDerivAt_t (c₁ := -1) (c₂ := 1) hD ht x
  convert h using 1
  · funext s; simp only [diffusionCoupleProfile]; ring
  · norm_num

private lemma erf_zero : erf 0 = 0 := by simp [erf]

private lemma sandProfile_hasDerivAt_x {cStar j D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (sandProfile cStar j D t) (diffusionCoupleProfile (2 * j / D) 0 D t x) x := by
  have e : sandProfile cStar j D t = fun y => cStar - 2 * j * t * thinFilmProfile 1 D t y +
      j * y / D * (1 - erf (y / (2 * √(D * t)))) := funext (sandProfile_eq hD ht)
  rw [e]
  have h1 := ((thinFilmProfile_hasDerivAt_x (M := 1) hD ht x).const_mul (2 * j * t)).const_sub cStar
  have h2 := (((hasDerivAt_id x).const_mul j).div_const D).mul
    ((erf_scaled_hasDerivAt_x hD ht x).const_sub 1)
  convert h1.add h2 using 1
  · funext y; simp [mul_assoc]
  · simp only [diffusionCoupleProfile, id]
    field_simp
    ring

private lemma deriv_sandProfile_x {cStar j D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (sandProfile cStar j D t) = diffusionCoupleProfile (2 * j / D) 0 D t :=
  funext fun x => (sandProfile_hasDerivAt_x hD ht x).deriv

/-- EC-18.1 (Fick's second law). For `D > 0`, `t > 0` the Sand profile is `C²` in `x` and
`∂c/∂t = D ∂²c/∂x²` at every `x`. -/
theorem sand_diffusion_equation {cStar j D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (sandProfile cStar j D t) ∧
      HasDerivAt (fun s => sandProfile cStar j D s x)
        (D * deriv (deriv (sandProfile cStar j D t)) x) t := by
  refine ⟨?_, ?_⟩
  · have h21 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [h21, contDiff_succ_iff_deriv]
    refine ⟨fun y => (sandProfile_hasDerivAt_x hD ht y).differentiableAt, by simp, ?_⟩
    rw [deriv_sandProfile_x hD ht]
    exact (diffusionCouple_diffusion_equation (c₁ := 2 * j / D) (c₂ := 0) hD ht 0).1.of_le
      (by norm_num)
  · rw [deriv_sandProfile_x hD ht, deriv_diffusionCoupleProfile_x hD ht]
    have hev : (fun s => sandProfile cStar j D s x) =ᶠ[𝓝 t] fun s =>
        cStar - 2 * j * s * thinFilmProfile 1 D s x +
          j * x / D * (1 - erf (x / (2 * √(D * s)))) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact sandProfile_eq hD hs x
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 := ((((hasDerivAt_id t).const_mul (2 * j)).mul
      (thinFilmProfile_hasDerivAt_t (M := 1) hD ht x))).const_sub cStar
    have h2 := ((erf_scaled_hasDerivAt_t hD ht x).const_sub 1).const_mul (j * x / D)
    convert h1.add h2 using 1
    · funext s; simp [mul_assoc]
    · simp only [thinFilmProfile, id]
      field_simp
      ring

/-- EC-18.2 (constant-current boundary condition). `D ∂c/∂x(t, 0) = i/(n F)`, and the current
density carried by the species, `−n F J(t, 0)` with `J = −D ∂c/∂x` CE-06/DD-07's Fick flux
`intrinsicFlux`, equals the applied `i`. -/
theorem sand_flux_boundary {n F i cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) (hnF : n * F ≠ 0) :
    D * deriv (sandProfile cStar (i / (n * F)) D t) 0 = i / (n * F) ∧
      -(n * F) * intrinsicFlux (fun _ => D) (sandProfile cStar (i / (n * F)) D t) 0 = i := by
  have h : D * deriv (sandProfile cStar (i / (n * F)) D t) 0 = i / (n * F) := by
    rw [deriv_sandProfile_x hD ht]
    simp only [diffusionCoupleProfile, zero_div, erf_zero]
    field_simp
    ring
  refine ⟨h, ?_⟩
  have e : -(n * F) * intrinsicFlux (fun _ => D) (sandProfile cStar (i / (n * F)) D t) 0 =
      n * F * (D * deriv (sandProfile cStar (i / (n * F)) D t) 0) := by
    simp only [intrinsicFlux]; ring
  rw [e, h]
  exact mul_div_cancel₀ i hnF

/-- `z · erfc z → 0` as `z → ∞` (L'Hôpital with `1/z`). -/
private lemma tendsto_mul_one_sub_erf : Tendsto (fun z => z * (1 - erf z)) atTop (𝓝 0) := by
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hf : ∀ z : ℝ, HasDerivAt (fun z => 1 - erf z) (-(2 / √π * rexp (-z ^ 2))) z :=
    fun z => by simpa using (erf_hasDerivAt z).const_sub 1
  have hg : ∀ᶠ z in atTop, HasDerivAt (fun z : ℝ => z⁻¹) (-(z ^ 2)⁻¹) z := by
    filter_upwards [eventually_gt_atTop 0] with z hz
    exact hasDerivAt_inv hz.ne'
  have hg' : ∀ᶠ z : ℝ in atTop, -(z ^ 2)⁻¹ ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with z hz
    simp [hz.ne']
  have hftop : Tendsto (fun z => 1 - erf z) atTop (𝓝 0) := by
    simpa using erf_tendsto_atTop.const_sub 1
  have hdiv : Tendsto (fun z : ℝ => -(2 / √π * rexp (-z ^ 2)) / -(z ^ 2)⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ => (z ^ 2) ^ 1 * rexp (-(z ^ 2))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_pow_atTop two_ne_zero)
    have h1 := h0.const_mul (2 / √π)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    field_simp
  have h := HasDerivAt.lhopital_zero_atTop (Eventually.of_forall hf) hg hg' hftop
    tendsto_inv_atTop_zero hdiv
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  field_simp

/-- EC-18.3 (bulk). Far from the electrode the concentration tends to the bulk value:
`c(t, x) → c*` as `x → ∞`, for `D > 0`, `t > 0`. -/
theorem sand_tendsto_bulk {cStar j D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (sandProfile cStar j D t) atTop (𝓝 cStar) := by
  have ha : 0 < 2 * √(D * t) := by have := Real.sqrt_pos.mpr (mul_pos hD ht); positivity
  have hexp : Tendsto (fun x : ℝ => rexp (-x ^ 2 / (4 * D * t))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    simp_rw [neg_div]
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity))
  have herf : Tendsto (fun x : ℝ => x * (1 - erf (x / (2 * √(D * t))))) atTop (𝓝 0) := by
    have h := (tendsto_mul_one_sub_erf.comp (tendsto_id.atTop_div_const ha)).const_mul
      (2 * √(D * t))
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    simp only [Function.comp, id]
    field_simp
  have h := ((hexp.const_mul (2 * j * √(t / (π * D)))).const_sub cStar).add
    (herf.const_mul (j / D))
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr fun x => ?_
  simp only [sandProfile]
  ring

/-- EC-18.4 (initial condition). At every point `x ≥ 0` the concentration tends to the bulk
value as `t → 0⁺`. -/
theorem sand_tendsto_initial {cStar j D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) :
    Tendsto (fun t => sandProfile cStar j D t x) (𝓝[>] 0) (𝓝 cStar) := by
  have hsq : Tendsto (fun t : ℝ => √(t / (π * D))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => √(t / (π * D)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) fun t => ‖rexp (-x ^ 2 / (4 * D * t))‖ := by
    refine isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ x ^ 2 / (4 * D * t) := by positivity
    rw [neg_div]; linarith
  have h1 : Tendsto (fun t => 2 * j * √(t / (π * D)) * rexp (-x ^ 2 / (4 * D * t))) (𝓝[>] 0)
      (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => 2 * j * √(t / (π * D))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsq.const_mul (2 * j)
    exact h0.zero_mul_isBoundedUnder_le hbdd
  have h2 : Tendsto (fun t => j * x / D * (1 - erf (x / (2 * √(D * t))))) (𝓝[>] 0) (𝓝 0) := by
    rcases hx.eq_or_lt with h0 | hpos
    · subst h0; simp
    · have hu : Tendsto (fun s : ℝ => x / (2 * √(D * s))) (𝓝[>] 0) atTop := by
        simp_rw [div_eq_mul_inv]
        exact (tendsto_inv_nhdsGT_zero.comp (tendsto_two_sqrt_nhdsGT hD)).const_mul_atTop hpos
      have := ((erf_tendsto_atTop.comp hu).const_sub 1).const_mul (j * x / D)
      simpa using this
  have h := (h1.const_sub cStar).add h2
  simp only [sub_zero, add_zero] at h
  exact h

/-- EC-18.5 (surface concentration). `c(t, 0) = c* − 2 i √t / (n F √(π D))`. -/
theorem sand_surface (n F : ℝ) {i cStar D : ℝ} (hD : 0 ≤ D) (t : ℝ) :
    sandProfile cStar (i / (n * F)) D t 0 =
      cStar - 2 * i * Real.sqrt t / (n * F * Real.sqrt (π * D)) := by
  simp only [sandProfile]
  rw [Real.sqrt_div' t (by positivity)]
  simp
  ring

/-- EC-18.6 (Sand equation). The surface concentration vanishes at time `τ` exactly when
`i √τ = n F c* √(π D) / 2`. -/
theorem sand_equation {n F i cStar D : ℝ} (hD : 0 < D) (hnF : n * F ≠ 0) (τ : ℝ) :
    sandProfile cStar (i / (n * F)) D τ 0 = 0 ↔
      i * Real.sqrt τ = n * F * cStar * Real.sqrt (π * D) / 2 := by
  rw [sand_surface n F hD.le τ]
  have hs : 0 < √(π * D) := Real.sqrt_pos.mpr (by positivity)
  rw [sub_eq_zero, eq_div_iff (mul_ne_zero hnF hs.ne')]
  constructor <;> intro h <;> linarith

/-- EC-18.7 (transition time). For `i > 0`, `n F > 0`, `c* > 0` the time
`τ = π D (n F c*)² / (4 i²)` is positive and satisfies Sand's equation; the surface
concentration is zero at `τ`, positive at every earlier time, and zero at no other time. -/
theorem sand_transition_time {n F i cStar D : ℝ} (hD : 0 < D) (hnF : 0 < n * F) (hi : 0 < i)
    (hc : 0 < cStar) :
    0 < sandTransitionTime n F i cStar D ∧
      i * Real.sqrt (sandTransitionTime n F i cStar D) = n * F * cStar * Real.sqrt (π * D) / 2 ∧
      sandProfile cStar (i / (n * F)) D (sandTransitionTime n F i cStar D) 0 = 0 ∧
      (∀ t, t < sandTransitionTime n F i cStar D → 0 < sandProfile cStar (i / (n * F)) D t 0) ∧
      (∀ t, sandProfile cStar (i / (n * F)) D t 0 = 0 → t = sandTransitionTime n F i cStar D) := by
  have hs : 0 < √(π * D) := Real.sqrt_pos.mpr (by positivity)
  set s := n * F * cStar * √(π * D) / (2 * i) with hsdef
  have hspos : 0 < s := by positivity
  have hτ : sandTransitionTime n F i cStar D = s ^ 2 := by
    rw [sandTransitionTime, hsdef, div_pow, mul_pow (n * F * cStar), Real.sq_sqrt (by positivity)]
    ring
  have hsqτ : √(sandTransitionTime n F i cStar D) = s := by rw [hτ, Real.sqrt_sq hspos.le]
  have hrel : i * s = n * F * cStar * √(π * D) / 2 := by rw [hsdef]; field_simp
  have hsurf : ∀ t, sandProfile cStar (i / (n * F)) D t 0 = 2 * i * (s - √t) / (n * F * √(π * D)) := by
    intro t
    have hn : n ≠ 0 := by rintro rfl; simp at hnF
    have hF : F ≠ 0 := by rintro rfl; simp at hnF
    rw [sand_surface n F hD.le t, hsdef]
    field_simp
  refine ⟨by rw [hτ]; positivity, by rw [hsqτ, hrel], ?_, ?_, ?_⟩
  · rw [hsurf, hsqτ]; simp
  · intro t htτ
    rw [hsurf]
    have : √t < s := (Real.sqrt_lt' hspos).mpr (hτ ▸ htτ)
    have : 0 < s - √t := by linarith
    positivity
  · intro t h0
    rw [hsurf] at h0
    have hne : n * F * √(π * D) ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left hne, mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero] at h0
    have ht : 0 < t := by
      by_contra hle
      rw [Real.sqrt_eq_zero'.mpr (not_lt.mp hle)] at h0
      linarith
    rw [hτ, h0, Real.sq_sqrt ht.le]

end Coelestis.Electrochemistry
