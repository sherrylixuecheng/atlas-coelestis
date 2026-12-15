import Englib.Resources.Nuclear.DecayHeat

/-!
# NR-05 · Neutron activation growth equation (statement)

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

/-- No product nuclei are present at the start of irradiation. -/
theorem activatedNuclei_zero (N σ φ lam : ℝ) : activatedNuclei N σ φ lam 0 = 0 := by
  sorry

/-- `N*` solves the activation growth equation `dN*/dt = N σ φ − λ N*` at every time. -/
theorem hasDerivAt_activatedNuclei {lam : ℝ} (hlam : 0 < lam) (N σ φ t : ℝ) :
    HasDerivAt (activatedNuclei N σ φ lam)
      (N * σ * φ - lam * activatedNuclei N σ φ lam t) t := by
  sorry

/-- **Uniqueness.** A product population `f`, continuous for `t ≥ 0`, solving
`df/dt = N σ φ − λ f` for `t > 0` with `f(0) = 0`, is `N*(t)` for every `t ≥ 0`. -/
theorem eq_activatedNuclei_of_hasDerivAt {N σ φ lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hCont : ContinuousOn f (Set.Ici 0))
    (hODE : ∀ t, 0 < t → HasDerivAt f (N * σ * φ - lam * f t) t)
    (hInit : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    f t = activatedNuclei N σ φ lam t := by
  sorry

/-- **Activation growth equation.** `A(t) = N σ φ (1 − e^{−λt})`. -/
theorem activationActivity_eq {lam : ℝ} (hlam : 0 < lam) (N σ φ t : ℝ) :
    activationActivity N σ φ lam t = N * σ * φ * (1 - Real.exp (-lam * t)) := by
  sorry

/-- **Saturation.** The activity tends to the saturation activity `N σ φ` as the irradiation
time grows. -/
theorem tendsto_activationActivity_saturation {lam : ℝ} (hlam : 0 < lam) (N σ φ : ℝ) :
    Tendsto (activationActivity N σ φ lam) atTop (𝓝 (N * σ * φ)) := by
  sorry

/-- For a positive production rate `N σ φ`, the activity strictly increases with the
irradiation time. -/
theorem activationActivity_strictMono {N σ φ lam : ℝ} (hlam : 0 < lam) (hR : 0 < N * σ * φ) :
    StrictMono (activationActivity N σ φ lam) := by
  sorry

/-- For a positive production rate `N σ φ`, the activity always stays below the saturation
activity `N σ φ`. -/
theorem activationActivity_lt_saturation {N σ φ lam : ℝ} (hlam : 0 < lam) (hR : 0 < N * σ * φ)
    (t : ℝ) : activationActivity N σ φ lam t < N * σ * φ := by
  sorry

/-- **Decay after irradiation.** Irradiation stops after time `ti`; afterwards the product
population `g` (as a function of the decay time `td`) is continuous for `td ≥ 0`, decays freely,
`dg/dtd = −λ g` for `td > 0`, and starts from `g(0) = N*(ti)`. Its activity after the decay time
`td ≥ 0` is `N σ φ (1 − e^{−λ ti}) e^{−λ td}`. -/
theorem decayedActivity_eq {N σ φ lam ti : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hCont : ContinuousOn g (Set.Ici 0))
    (hODE : ∀ td, 0 < td → HasDerivAt g (-lam * g td) td)
    (hInit : g 0 = activatedNuclei N σ φ lam ti) {td : ℝ} (htd : 0 ≤ td) :
    lam * g td = N * σ * φ * (1 - Real.exp (-lam * ti)) * Real.exp (-lam * td) := by
  sorry

end Coelestis.Nuclear
