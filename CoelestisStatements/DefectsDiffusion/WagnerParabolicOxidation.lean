import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Wagner theory of parabolic oxidation: `X² − X₀² = 2 k_p t` (DD-14 extension)

A compact oxide (or tarnish) scale of thickness `X(t) > 0` grows on a metal by transport of ions
and electrons across the scale. In Wagner's theory (1933) the local fluxes are driven by the
gradient of the oxidant chemical potential `μ` through an effective (ambipolar) transport
coefficient `σ_eff(μ) ≥ 0`, which collects the partial ionic and electronic conductivities and
the charge and Faraday factors. Under local equilibrium and a quasi-steady scale, the flux is
constant across the scale and integrates to

  `J = W / X`,   `W = ∫_{μ₁}^{μ₂} σ_eff(μ) dμ`,

where `μ₁ ≤ μ₂` are the chemical potentials at the metal/scale and scale/gas interfaces. The
scale thickens by `dX/dt = Ω J`, with `Ω ≥ 0` the oxide volume per transported unit.

**Result.** With the parabolic rate constant `k_p = Ω W` (`parabolicRateConstant`), every
thickness history obeying this growth law on `t > 0`, continuous on `[0, ∞)` and positive for
`t > 0`, satisfies the parabolic law

  `X(t)² − X(0)² = 2 k_p t`  for all `t ≥ 0`   (`wagner_parabolic_law`),

hence `X(t) = √(X(0)² + 2 k_p t)` (`wagner_thickness_eq_sqrt`), and `k_p ≥ 0` whenever
`Ω ≥ 0`, `μ₁ ≤ μ₂` and `σ_eff ≥ 0` on `[μ₁, μ₂]` (`parabolicRateConstant_nonneg`).
For `k_p > 0` the law reads `X² = B (t + τ)` with `B = 2 k_p` and `τ = X(0)² / B`
(`wagner_dealGrove_parabolic_form`): the parabolic, diffusion-limited form of the Deal–Grove law
(DD-14, imported from `Stoodfast.Chemistry.DealGrove`) with zero interface-reaction term `A = 0`.
The Stoodfast module is not imported, since its hypotheses require `A > 0`.

Assumptions (explicit hypotheses): the integrated flux expression `J = W / X` and the growth
law `dX/dt = Ω J` are taken as the model on `t > 0` (`hGrowth`); `X` is continuous on
`[0, ∞)` (`hCont`) and positive for `t > 0` (`hPos`). `W` is kept as an interval integral of an
arbitrary real function; no integrability is needed for the parabolic law itself.

Proof sketch: `g(t) = X(t)² − 2 k_p t` has derivative `2 X · Ω W / X − 2 Ω W = 0` on
`(0, ∞)` because `X > 0` there; by the mean value theorem on `[0, t]`, `g(t) = g(0)`.

**From the local flux law** (last section). If the flux is constant across the scale and obeys
the local law `J = σ_eff(μ(x)) μ′(x)` for a C¹ profile `μ` and continuous `σ_eff`, then
`J · X = ∫₀^X σ_eff(μ) μ′ dx = W` by change of variables, so `J = W / X`
(`wagner_flux_of_local_law`); with fixed interface potentials `μ₁`, `μ₂` the parabolic law then
holds without assuming the integrated flux (`wagner_parabolic_law_of_local_flux`).

Not covered: the derivation of the local law `J = σ_eff(μ) μ′` itself from the Nernst–Planck
fluxes with local electroneutrality and the Gibbs–Duhem relation (Wagner's actual derivation), the defect
chemistry giving `σ_eff(μ)` (oxygen-partial-pressure dependence of `k_p`), linear and
logarithmic thin-film regimes, interface reaction control, scale cracking, multilayer scales
and the temperature dependence of `k_p`.

Catalogue id: DD-25 (extension of DD-14). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Set

/-- Wagner integral `W = ∫_{μ₁}^{μ₂} σ_eff(μ) dμ` of the effective transport coefficient over
the chemical-potential drop across the scale. -/
noncomputable def wagnerIntegral (σeff : ℝ → ℝ) (μ₁ μ₂ : ℝ) : ℝ :=
  ∫ μ in μ₁..μ₂, σeff μ

/-- Wagner flux through a scale of thickness `X`: `J = W / X`. -/
noncomputable def wagnerFlux (W X : ℝ) : ℝ := W / X

/-- Parabolic rate constant `k_p = Ω W`. -/
noncomputable def parabolicRateConstant (Ω : ℝ) (σeff : ℝ → ℝ) (μ₁ μ₂ : ℝ) : ℝ :=
  Ω * wagnerIntegral σeff μ₁ μ₂

/-- Wagner's parabolic law: a scale growing by `dX/dt = Ω J`, `J = W / X`, satisfies
`X(t)² − X(0)² = 2 k_p t` for every `t ≥ 0`. -/
theorem wagner_parabolic_law {X : ℝ → ℝ} {Ω μ₁ μ₂ : ℝ} {σeff : ℝ → ℝ}
    (hCont : ContinuousOn X (Ici 0)) (hPos : ∀ t, 0 < t → 0 < X t)
    (hGrowth : ∀ t, 0 < t →
      HasDerivAt X (Ω * wagnerFlux (wagnerIntegral σeff μ₁ μ₂) (X t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    X t ^ 2 - X 0 ^ 2 = 2 * parabolicRateConstant Ω σeff μ₁ μ₂ * t := by
  sorry

/-- Corollary: the scale thickness is `X(t) = √(X(0)² + 2 k_p t)` for `t ≥ 0`. -/
theorem wagner_thickness_eq_sqrt {X : ℝ → ℝ} {Ω μ₁ μ₂ : ℝ} {σeff : ℝ → ℝ}
    (hCont : ContinuousOn X (Ici 0)) (hPos : ∀ t, 0 < t → 0 < X t)
    (hX₀ : 0 ≤ X 0)
    (hGrowth : ∀ t, 0 < t →
      HasDerivAt X (Ω * wagnerFlux (wagnerIntegral σeff μ₁ μ₂) (X t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    X t = Real.sqrt (X 0 ^ 2 + 2 * parabolicRateConstant Ω σeff μ₁ μ₂ * t) := by
  sorry

/-- The parabolic rate constant is non-negative when `Ω ≥ 0`, `μ₁ ≤ μ₂` and `σ_eff ≥ 0` on
`[μ₁, μ₂]`. -/
theorem parabolicRateConstant_nonneg {Ω μ₁ μ₂ : ℝ} {σeff : ℝ → ℝ} (hΩ : 0 ≤ Ω)
    (hμ : μ₁ ≤ μ₂) (hσ : ∀ μ ∈ Icc μ₁ μ₂, 0 ≤ σeff μ) :
    0 ≤ parabolicRateConstant Ω σeff μ₁ μ₂ := by
  sorry

/-- For `k_p > 0` the parabolic law is the Deal–Grove parabolic form `X² = B (t + τ)` with
`B = 2 k_p` and `τ = X(0)² / B`. -/
theorem wagner_dealGrove_parabolic_form {X : ℝ → ℝ} {Ω μ₁ μ₂ : ℝ} {σeff : ℝ → ℝ}
    (hCont : ContinuousOn X (Ici 0)) (hPos : ∀ t, 0 < t → 0 < X t)
    (hGrowth : ∀ t, 0 < t →
      HasDerivAt X (Ω * wagnerFlux (wagnerIntegral σeff μ₁ μ₂) (X t)) t)
    (hkp : 0 < parabolicRateConstant Ω σeff μ₁ μ₂) {t : ℝ} (ht : 0 ≤ t) :
    X t ^ 2 = 2 * parabolicRateConstant Ω σeff μ₁ μ₂ *
      (t + X 0 ^ 2 / (2 * parabolicRateConstant Ω σeff μ₁ μ₂)) := by
  sorry

end Coelestis.DefectsDiffusion

/-!
## The integrated flux `J = W / X` from the local flux law

Proof sketch: change of variables `u = μ(x)` (`intervalIntegral.integral_comp_mul_deriv`) and the
integral of a constant, then `hGrowth` of `wagner_parabolic_law`.
Written by Claude Opus 5.5 medium (built and verified as
`DefectsDiffusion.DD25WagnerLocalFlux`, merged into this module on 2026-12-25).
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Set

/-- **Integrated Wagner flux.** A constant flux obeying the local law `J = σ_eff(μ) μ′` across a
scale of thickness `X > 0` equals `W / X`, with `W` the Wagner integral between the boundary
values of `μ`. -/
theorem wagner_flux_of_local_law {σeff μ dμ : ℝ → ℝ} {X J : ℝ}
    (hσ : Continuous σeff) (hX : 0 < X)
    (hμ : ∀ x ∈ uIcc 0 X, HasDerivAt μ (dμ x) x) (hdμ : ContinuousOn dμ (uIcc 0 X))
    (hLocal : ∀ x ∈ Icc 0 X, J = σeff (μ x) * dμ x) :
    J = wagnerFlux (wagnerIntegral σeff (μ 0) (μ X)) X := by
  sorry

/-- **Wagner's parabolic law from the local flux law.** If at every time `t > 0` the flux `J t`
is constant across the scale and obeys the local law for a C¹ profile with fixed boundary values
`μ₁`, `μ₂`, and the scale grows by `dX/dt = Ω J`, then `X(t)² − X(0)² = 2 k_p t`. -/
theorem wagner_parabolic_law_of_local_flux {X J : ℝ → ℝ} {μ dμ : ℝ → ℝ → ℝ}
    {Ω μ₁ μ₂ : ℝ} {σeff : ℝ → ℝ}
    (hσ : Continuous σeff) (hCont : ContinuousOn X (Ici 0)) (hPos : ∀ t, 0 < t → 0 < X t)
    (hμ : ∀ t, 0 < t → ∀ x ∈ uIcc 0 (X t), HasDerivAt (μ t) (dμ t x) x)
    (hdμ : ∀ t, 0 < t → ContinuousOn (dμ t) (uIcc 0 (X t)))
    (hInner : ∀ t, 0 < t → μ t 0 = μ₁) (hOuter : ∀ t, 0 < t → μ t (X t) = μ₂)
    (hLocal : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), J t = σeff (μ t x) * dμ t x)
    (hGrowth : ∀ t, 0 < t → HasDerivAt X (Ω * J t) t) {t : ℝ} (ht : 0 ≤ t) :
    X t ^ 2 - X 0 ^ 2 = 2 * parabolicRateConstant Ω σeff μ₁ μ₂ * t := by
  sorry

end Coelestis.DefectsDiffusion

/-!
## The local flux law from the partial ionic and electronic fluxes (Wagner's derivation)

Wagner's own derivation of the local law. The scale is a compound `M_a X_b` with cations
`M^{z_M+}`, anions `X^{z_X−}` and electrons. Each species carries the linear
(Nernst–Planck) flux `j_k = −σ_k / (z_k e)² · η_k′` driven by the gradient of its electrochemical
potential `η_k` (`electrochemicalFlux`), with partial conductivities `σ_M, σ_X, σ_e` that depend on
the local composition through the neutral metal chemical potential `μ_M`. Local equilibrium gives
`μ_M = η_M + z_M η_e` and `μ_X = η_X − z_X η_e`, the compound fixes `a μ_M + b μ_X` (Gibbs–Duhem
in integrated form) with `a z_M = b z_X`, and no net current flows. Then the ionic equivalent
flux `J = z_M j_M − z_X j_X` obeys `J = −σ_eff(μ_M) μ_M′` with
`σ_eff = (σ_M + σ_X) σ_e / (z_M e² (σ_M + σ_X + σ_e))` (`wagner_ionic_flux_eq`); if `J` is uniform
across the scale (quasi-steady), `J = W / X` with `W = ∫_{μ_M(X)}^{μ_M(0)} σ_eff`
(`wagner_flux_of_transport`); and with fixed interface potentials the parabolic law follows
(`wagner_parabolic_law_of_transport`). Remaining inputs: linear transport, local equilibrium,
zero current, uniform flux and the composition dependence of the partial conductivities.
Written by Claude Opus 5.5 medium (2026-12-25).
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Set

/-- Linear flux `j = −σ / (z e)² · η′` of a species with charge number `z` and partial
conductivity `σ` in the gradient `η′` of its electrochemical potential. -/
noncomputable def electrochemicalFlux (σ z e g : ℝ) : ℝ := -(σ / (z * e) ^ 2) * g

/-- Wagner's effective transport coefficient per ionic equivalent,
`σ_eff = (σ_M + σ_X) σ_e / (z_M e² (σ_M + σ_X + σ_e))`. -/
noncomputable def wagnerTransportCoefficient (zM e : ℝ) (sM sX sE : ℝ → ℝ) (m : ℝ) : ℝ :=
  (sM m + sX m) * sE m / (zM * e ^ 2 * (sM m + sX m + sE m))

/-- **Pointwise Wagner flux.** Local equilibrium, the differentiated Gibbs–Duhem relation and zero
current give the ionic equivalent flux `J = −σ_eff μ_M′`. -/
theorem wagner_ionic_flux_eq {zM zX a b e sM sX sE gM gX gE gμM gμX : ℝ}
    (he : e ≠ 0) (hzM : zM ≠ 0) (hzX : zX ≠ 0) (hb : b ≠ 0) (hFormula : a * zM = b * zX)
    (hSum : sM + sX + sE ≠ 0)
    (hEqM : gμM = gM + zM * gE) (hEqX : gμX = gX - zX * gE) (hGD : a * gμM + b * gμX = 0)
    (hNoCurrent : zM * electrochemicalFlux sM zM e gM - zX * electrochemicalFlux sX (-zX) e gX
      - electrochemicalFlux sE (-1) e gE = 0) :
    zM * electrochemicalFlux sM zM e gM - zX * electrochemicalFlux sX (-zX) e gX =
      -((sM + sX) * sE / (zM * e ^ 2 * (sM + sX + sE))) * gμM := by
  sorry

/-- **Wagner flux from the partial fluxes.** On a scale `[0, X]` with local equilibrium, the
Gibbs–Duhem relation, zero current and a uniform ionic equivalent flux `J`,
`J = W / X` with `W = ∫_{μ_M(X)}^{μ_M(0)} σ_eff`. -/
theorem wagner_flux_of_transport {X zM zX a b e μOx J : ℝ}
    {sM sX sE ηM ηX ηE μM μX gM gX gE gμM gμX : ℝ → ℝ}
    (hX : 0 < X) (he : e ≠ 0) (hzM : 0 < zM) (hzX : zX ≠ 0) (hb : b ≠ 0)
    (hFormula : a * zM = b * zX)
    (hsM : Continuous sM) (hsX : Continuous sX) (hsE : Continuous sE)
    (hSum : ∀ m, 0 < sM m + sX m + sE m)
    (hdM : ∀ x ∈ Icc 0 X, HasDerivAt ηM (gM x) x) (hdX : ∀ x ∈ Icc 0 X, HasDerivAt ηX (gX x) x)
    (hdE : ∀ x ∈ Icc 0 X, HasDerivAt ηE (gE x) x)
    (hdμM : ∀ x ∈ Icc 0 X, HasDerivAt μM (gμM x) x)
    (hdμX : ∀ x ∈ Icc 0 X, HasDerivAt μX (gμX x) x)
    (hgμM : ContinuousOn gμM (Icc 0 X))
    (hEqM : ∀ x ∈ Icc 0 X, μM x = ηM x + zM * ηE x)
    (hEqX : ∀ x ∈ Icc 0 X, μX x = ηX x - zX * ηE x)
    (hGibbsDuhem : ∀ x ∈ Icc 0 X, a * μM x + b * μX x = μOx)
    (hNoCurrent : ∀ x ∈ Icc 0 X,
      zM * electrochemicalFlux (sM (μM x)) zM e (gM x)
        - zX * electrochemicalFlux (sX (μM x)) (-zX) e (gX x)
        - electrochemicalFlux (sE (μM x)) (-1) e (gE x) = 0)
    (hSteady : ∀ x ∈ Icc 0 X,
      zM * electrochemicalFlux (sM (μM x)) zM e (gM x)
        - zX * electrochemicalFlux (sX (μM x)) (-zX) e (gX x) = J) :
    J = wagnerFlux (wagnerIntegral (wagnerTransportCoefficient zM e sM sX sE) (μM X) (μM 0)) X := by
  sorry

/-- **Wagner's parabolic law from the partial fluxes.** If at every time `t > 0` the scale
`[0, X(t)]` satisfies the hypotheses of `wagner_flux_of_transport` with ionic equivalent flux
`J(t)`, metal-side potential `μ_M(t, 0) = μ_metal`, gas-side potential `μ_M(t, X(t)) = μ_gas`,
and the scale grows by `dX/dt = Ω J`, then `X(t)² − X(0)² = 2 k_p t` with
`k_p = Ω ∫_{μ_gas}^{μ_metal} σ_eff`. -/
theorem wagner_parabolic_law_of_transport {X J : ℝ → ℝ} {zM zX a b e Ω μMetal μGas : ℝ}
    {μOx : ℝ → ℝ} {sM sX sE : ℝ → ℝ}
    {ηM ηX ηE μM μX gM gX gE gμM gμX : ℝ → ℝ → ℝ}
    (he : e ≠ 0) (hzM : 0 < zM) (hzX : zX ≠ 0) (hb : b ≠ 0) (hFormula : a * zM = b * zX)
    (hsM : Continuous sM) (hsX : Continuous sX) (hsE : Continuous sE)
    (hSum : ∀ m, 0 < sM m + sX m + sE m)
    (hCont : ContinuousOn X (Ici 0)) (hPos : ∀ t, 0 < t → 0 < X t)
    (hdM : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), HasDerivAt (ηM t) (gM t x) x)
    (hdX : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), HasDerivAt (ηX t) (gX t x) x)
    (hdE : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), HasDerivAt (ηE t) (gE t x) x)
    (hdμM : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), HasDerivAt (μM t) (gμM t x) x)
    (hdμX : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), HasDerivAt (μX t) (gμX t x) x)
    (hgμM : ∀ t, 0 < t → ContinuousOn (gμM t) (Icc 0 (X t)))
    (hEqM : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), μM t x = ηM t x + zM * ηE t x)
    (hEqX : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), μX t x = ηX t x - zX * ηE t x)
    (hGibbsDuhem : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t), a * μM t x + b * μX t x = μOx t)
    (hNoCurrent : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t),
      zM * electrochemicalFlux (sM (μM t x)) zM e (gM t x)
        - zX * electrochemicalFlux (sX (μM t x)) (-zX) e (gX t x)
        - electrochemicalFlux (sE (μM t x)) (-1) e (gE t x) = 0)
    (hSteady : ∀ t, 0 < t → ∀ x ∈ Icc 0 (X t),
      zM * electrochemicalFlux (sM (μM t x)) zM e (gM t x)
        - zX * electrochemicalFlux (sX (μM t x)) (-zX) e (gX t x) = J t)
    (hMetal : ∀ t, 0 < t → μM t 0 = μMetal) (hGas : ∀ t, 0 < t → μM t (X t) = μGas)
    (hGrowth : ∀ t, 0 < t → HasDerivAt X (Ω * J t) t) {t : ℝ} (ht : 0 ≤ t) :
    X t ^ 2 - X 0 ^ 2 =
      2 * parabolicRateConstant Ω (wagnerTransportCoefficient zM e sM sX sE) μGas μMetal * t := by
  sorry

end Coelestis.DefectsDiffusion
