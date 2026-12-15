import Englib.Resources.Nuclear.DecayHeat
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# NR-05 · Neutron activation growth equation

A thin target holding `N` stable nuclei sits in a constant neutron flux `φ`. Each target nucleus
captures a neutron with activation cross-section `σ`, so radioactive product nuclei are made at the
constant rate `R = N σ φ`. Burn-up of the target (so `N` stays constant) and self-shielding (so
every nucleus sees the same flux `φ`) are neglected. The product decays with constant decay constant
`λ > 0` (the exponential decay law, NP-01). The number `N*(t)` of product nuclei, starting from none
at the start of irradiation `t = 0`, obeys

  `dN*/dt = N σ φ − λ N*`,  `N*(0) = 0`,

whose solution is `N*(t) = (N σ φ / λ)(1 − e^{−λt})` (`activatedNuclei`). The activity is
`A(t) = λ N*(t) = N σ φ (1 − e^{−λt})` (`activationActivity`). Units are left to the user
(for example `σ` in cm², `φ` in cm⁻² s⁻¹, `λ` in s⁻¹, `A` in Bq).

Results stated here:

* `N*(0) = 0`, and `N*` solves the growth equation at every time;
* uniqueness: any function continuous on `t ≥ 0` that solves the growth equation for `t > 0`
  and starts from zero equals `N*` for all `t ≥ 0`;
* the activity formula `A = N σ φ (1 − e^{−λt})`;
* saturation: `A(t) → N σ φ` as `t → ∞`; for `N σ φ > 0`, `A` strictly increases with the
  irradiation time and stays below the saturation activity `N σ φ`;
* decay after irradiation: if irradiation stops after a time `t_i` and the product then decays
  freely (`dN*/dt = −λ N*` for the decay time `t_d > 0`), its activity after the decay time
  `t_d ≥ 0` is `N σ φ (1 − e^{−λ t_i}) e^{−λ t_d}`.

Proof sketch: differentiate the explicit solution (reusing Englib's `Nuclear.hasDerivAt_decay` for
the exponential part); for uniqueness, `(f − N*) e^{λt}` has zero derivative on `t > 0`, hence is
constant by the mean-value theorem; the limit uses `e^{−λt} → 0`.

Not covered: burn-up of target or product, self-shielding, multi-step activation (for example
`(n,γ)` on the product itself), energy-dependent flux or cross-section (the spectrum-averaged
`σ φ` is a single number here), time-varying flux, and counting corrections. Catalogue id NR-05.
-/

namespace Coelestis.Nuclear

open Filter Topology

/-- Number of activated product nuclei after irradiation time `t`, starting from none:
`N*(t) = (N σ φ / λ)(1 − e^{−λt})`. -/
noncomputable def activatedNuclei (N σ φ lam t : ℝ) : ℝ :=
  N * σ * φ / lam * (1 - Real.exp (-lam * t))

/-- Activity of the product after irradiation time `t`: `A(t) = λ N*(t)`. -/
noncomputable def activationActivity (N σ φ lam t : ℝ) : ℝ :=
  lam * activatedNuclei N σ φ lam t

/-- General linear relaxation `df/dt = R − λ f`, continuous on `t ≥ 0`, `f 0 = c`:
`f t = R/λ + (c − R/λ) e^{−λt}` for `t ≥ 0`. -/
private theorem eq_of_relaxation {R lam c : ℝ} (hlam : lam ≠ 0) {f : ℝ → ℝ}
    (hCont : ContinuousOn f (Set.Ici 0))
    (hODE : ∀ t, 0 < t → HasDerivAt f (R - lam * f t) t)
    (hInit : f 0 = c) {t : ℝ} (ht : 0 ≤ t) :
    f t = R / lam + (c - R / lam) * Real.exp (-lam * t) := by
  set s : ℝ → ℝ := fun t => R / lam + (c - R / lam) * Real.exp (-lam * t) with hs
  set g : ℝ → ℝ := fun t => (f t - s t) * Real.exp (lam * t) with hg
  have hsd : ∀ t, HasDerivAt s (-lam * ((c - R / lam) * Real.exp (-lam * t))) t := fun t =>
    (Englib.Nuclear.hasDerivAt_decay (c - R / lam) lam t).const_add (R / lam)
  have hed : ∀ t, HasDerivAt (fun t => Real.exp (lam * t)) (lam * Real.exp (lam * t)) t := by
    intro t
    have := ((hasDerivAt_id' t).const_mul lam).exp
    convert this using 1; ring
  have hgd : ∀ t, 0 < t → HasDerivAt g 0 t := by
    intro t ht
    have := ((hODE t ht).sub (hsd t)).mul (hed t)
    convert this using 1
    simp only [Pi.sub_apply, hs, neg_mul, Real.exp_neg]
    field_simp
    ring
  rcases ht.eq_or_lt with h | h
  · subst h; simp [hInit]
  have hgc : ContinuousOn g (Set.Icc 0 t) := by
    have hsc : Continuous s := by simp only [hs]; fun_prop
    exact ((hCont.mono Set.Icc_subset_Ici_self).sub hsc.continuousOn).mul
      (by fun_prop : Continuous fun t => Real.exp (lam * t)).continuousOn
  obtain ⟨x, hx, hxd⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) h hgc
    (fun x hx => hgd x hx.1)
  have hg0 : g 0 = 0 := by simp [hg, hs, hInit]
  have hgt : g t = 0 := by
    rw [hg0] at hxd
    have := hxd.symm
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · linarith
    · exact absurd h1 (by linarith)
  have he : Real.exp (lam * t) ≠ 0 := (Real.exp_pos _).ne'
  have : f t - s t = 0 := by
    rcases mul_eq_zero.mp hgt with h1 | h1
    · exact h1
    · exact absurd h1 he
  simpa [hs] using sub_eq_zero.mp this

/-- No product nuclei are present at the start of irradiation. -/
theorem activatedNuclei_zero (N σ φ lam : ℝ) : activatedNuclei N σ φ lam 0 = 0 := by
  simp [activatedNuclei]

/-- `N*` solves the activation growth equation `dN*/dt = N σ φ − λ N*` at every time. -/
theorem hasDerivAt_activatedNuclei {lam : ℝ} (hlam : 0 < lam) (N σ φ t : ℝ) :
    HasDerivAt (activatedNuclei N σ φ lam)
      (N * σ * φ - lam * activatedNuclei N σ φ lam t) t := by
  have h := (Englib.Nuclear.hasDerivAt_decay (N * σ * φ / lam) lam t).const_sub (N * σ * φ / lam)
  have hf : activatedNuclei N σ φ lam =
      fun t => N * σ * φ / lam - N * σ * φ / lam * Real.exp (-lam * t) := by
    funext t; simp only [activatedNuclei]; ring
  rw [hf]
  convert h using 1
  field_simp
  ring

/-- **Uniqueness.** A product population `f`, continuous for `t ≥ 0`, solving
`df/dt = N σ φ − λ f` for `t > 0` with `f(0) = 0`, is `N*(t)` for every `t ≥ 0`. -/
theorem eq_activatedNuclei_of_hasDerivAt {N σ φ lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hCont : ContinuousOn f (Set.Ici 0))
    (hODE : ∀ t, 0 < t → HasDerivAt f (N * σ * φ - lam * f t) t)
    (hInit : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    f t = activatedNuclei N σ φ lam t := by
  rw [eq_of_relaxation hlam.ne' hCont hODE hInit ht, activatedNuclei]
  ring

/-- **Activation growth equation.** `A(t) = N σ φ (1 − e^{−λt})`. -/
theorem activationActivity_eq {lam : ℝ} (hlam : 0 < lam) (N σ φ t : ℝ) :
    activationActivity N σ φ lam t = N * σ * φ * (1 - Real.exp (-lam * t)) := by
  simp only [activationActivity, activatedNuclei]
  field_simp

/-- **Saturation.** The activity tends to the saturation activity `N σ φ` as the irradiation
time grows. -/
theorem tendsto_activationActivity_saturation {lam : ℝ} (hlam : 0 < lam) (N σ φ : ℝ) :
    Tendsto (activationActivity N σ φ lam) atTop (𝓝 (N * σ * φ)) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by linarith) |>.congr (fun _ => rfl)
  have : Tendsto (fun t => N * σ * φ * (1 - Real.exp (-lam * t))) atTop
      (𝓝 (N * σ * φ * (1 - 0))) := (tendsto_const_nhds.sub he).const_mul _
  rw [sub_zero, mul_one] at this
  exact this.congr (fun t => (activationActivity_eq hlam N σ φ t).symm)

/-- For a positive production rate `N σ φ`, the activity strictly increases with the
irradiation time. -/
theorem activationActivity_strictMono {N σ φ lam : ℝ} (hlam : 0 < lam) (hR : 0 < N * σ * φ) :
    StrictMono (activationActivity N σ φ lam) := by
  intro a b hab
  rw [activationActivity_eq hlam, activationActivity_eq hlam]
  apply mul_lt_mul_of_pos_left _ hR
  have : Real.exp (-lam * b) < Real.exp (-lam * a) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- For a positive production rate `N σ φ`, the activity always stays below the saturation
activity `N σ φ`. -/
theorem activationActivity_lt_saturation {N σ φ lam : ℝ} (hlam : 0 < lam) (hR : 0 < N * σ * φ)
    (t : ℝ) : activationActivity N σ φ lam t < N * σ * φ := by
  rw [activationActivity_eq hlam]
  have := Real.exp_pos (-lam * t)
  nlinarith

/-- **Decay after irradiation.** Irradiation stops after time `ti`; afterwards the product
population `g` (as a function of the decay time `td`) is continuous for `td ≥ 0`, decays freely,
`dg/dtd = −λ g` for `td > 0`, and starts from `g(0) = N*(ti)`. Its activity after the decay time
`td ≥ 0` is `N σ φ (1 − e^{−λ ti}) e^{−λ td}`. -/
theorem decayedActivity_eq {N σ φ lam ti : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hCont : ContinuousOn g (Set.Ici 0))
    (hODE : ∀ td, 0 < td → HasDerivAt g (-lam * g td) td)
    (hInit : g 0 = activatedNuclei N σ φ lam ti) {td : ℝ} (htd : 0 ≤ td) :
    lam * g td = N * σ * φ * (1 - Real.exp (-lam * ti)) * Real.exp (-lam * td) := by
  have hODE' : ∀ td, 0 < td → HasDerivAt g (0 - lam * g td) td := fun td h => by
    simpa [neg_mul] using hODE td h
  rw [eq_of_relaxation hlam.ne' hCont hODE' hInit htd, activatedNuclei]
  field_simp
  ring

end Coelestis.Nuclear
