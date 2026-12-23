import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp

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

Not covered: the derivation of `J = W / X` from the Nernst–Planck fluxes with local
electroneutrality and the Gibbs–Duhem relation (Wagner's actual derivation), the defect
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
  set kp := parabolicRateConstant Ω σeff μ₁ μ₂ with hkp
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    ring
  set g : ℝ → ℝ := fun s => X s ^ 2 - 2 * kp * s with hg
  have hgc : ContinuousOn g (Icc 0 t) := by
    have hc : ContinuousOn X (Icc 0 t) := hCont.mono Icc_subset_Ici_self
    show ContinuousOn (fun s => X s ^ 2 - 2 * kp * s) (Icc 0 t)
    fun_prop
  have hgd : ∀ s ∈ Ioo 0 t, HasDerivAt g ((fun _ : ℝ => (0 : ℝ)) s) s := by
    intro s hs
    have hXs : X s ≠ 0 := (hPos s hs.1).ne'
    have hsq := (hGrowth s hs.1).fun_pow 2
    have hlin : HasDerivAt (fun r : ℝ => 2 * kp * r) (2 * kp) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * kp)
    have hd := hsq.fun_sub hlin
    have hW : X s * (wagnerIntegral σeff μ₁ μ₂ / X s) = wagnerIntegral σeff μ₁ μ₂ :=
      mul_div_cancel₀ _ hXs
    show HasDerivAt (fun r => X r ^ 2 - 2 * kp * r) 0 s
    convert hd using 1
    rw [hkp]
    unfold parabolicRateConstant wagnerFlux
    simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    linear_combination (-2 * Ω) * hW
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) htpos hgc hgd
  have hsub : t - 0 ≠ 0 := by linarith
  simp only [hg] at hc
  rw [eq_div_iff hsub, zero_mul] at hc
  linarith

/-- Corollary: the scale thickness is `X(t) = √(X(0)² + 2 k_p t)` for `t ≥ 0`. -/
theorem wagner_thickness_eq_sqrt {X : ℝ → ℝ} {Ω μ₁ μ₂ : ℝ} {σeff : ℝ → ℝ}
    (hCont : ContinuousOn X (Ici 0)) (hPos : ∀ t, 0 < t → 0 < X t)
    (hX₀ : 0 ≤ X 0)
    (hGrowth : ∀ t, 0 < t →
      HasDerivAt X (Ω * wagnerFlux (wagnerIntegral σeff μ₁ μ₂) (X t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    X t = Real.sqrt (X 0 ^ 2 + 2 * parabolicRateConstant Ω σeff μ₁ μ₂ * t) := by
  have hlaw := wagner_parabolic_law hCont hPos hGrowth ht
  have hXt : 0 ≤ X t := by
    rcases ht.eq_or_lt with h0 | htpos
    · rw [← h0]; exact hX₀
    · exact (hPos t htpos).le
  rw [← Real.sqrt_sq hXt]
  congr 1
  linarith

/-- The parabolic rate constant is non-negative when `Ω ≥ 0`, `μ₁ ≤ μ₂` and `σ_eff ≥ 0` on
`[μ₁, μ₂]`. -/
theorem parabolicRateConstant_nonneg {Ω μ₁ μ₂ : ℝ} {σeff : ℝ → ℝ} (hΩ : 0 ≤ Ω)
    (hμ : μ₁ ≤ μ₂) (hσ : ∀ μ ∈ Icc μ₁ μ₂, 0 ≤ σeff μ) :
    0 ≤ parabolicRateConstant Ω σeff μ₁ μ₂ := by
  unfold parabolicRateConstant wagnerIntegral
  exact mul_nonneg hΩ (intervalIntegral.integral_nonneg hμ hσ)

/-- For `k_p > 0` the parabolic law is the Deal–Grove parabolic form `X² = B (t + τ)` with
`B = 2 k_p` and `τ = X(0)² / B`. -/
theorem wagner_dealGrove_parabolic_form {X : ℝ → ℝ} {Ω μ₁ μ₂ : ℝ} {σeff : ℝ → ℝ}
    (hCont : ContinuousOn X (Ici 0)) (hPos : ∀ t, 0 < t → 0 < X t)
    (hGrowth : ∀ t, 0 < t →
      HasDerivAt X (Ω * wagnerFlux (wagnerIntegral σeff μ₁ μ₂) (X t)) t)
    (hkp : 0 < parabolicRateConstant Ω σeff μ₁ μ₂) {t : ℝ} (ht : 0 ≤ t) :
    X t ^ 2 = 2 * parabolicRateConstant Ω σeff μ₁ μ₂ *
      (t + X 0 ^ 2 / (2 * parabolicRateConstant Ω σeff μ₁ μ₂)) := by
  have hlaw := wagner_parabolic_law hCont hPos hGrowth ht
  have hB : 2 * parabolicRateConstant Ω σeff μ₁ μ₂ ≠ 0 := (mul_pos two_pos hkp).ne'
  rw [mul_add, mul_div_cancel₀ _ hB]
  linarith

end Coelestis.DefectsDiffusion
