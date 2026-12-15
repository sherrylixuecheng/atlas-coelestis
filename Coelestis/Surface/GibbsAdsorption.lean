import ChemPaperLib.Thermodynamics.GibbsDuhem
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# SF-08 · Gibbs adsorption isotherm; the Szyszkowski equation as its Langmuir case

**Theory.** For the interface between a two-component liquid solution (solvent `1`, solute `2`)
and its vapour, the Gibbs adsorption equation at constant temperature reads
`dγ = -Γ₁ dμ₁ - Γ₂ dμ₂`, where `γ` is the interfacial tension, `μᵢ` the chemical potentials and
`Γᵢ = nᵢ^σ / A` the surface excesses per unit area relative to a Gibbs dividing surface. Placing
the dividing surface so that the solvent excess vanishes (`Γ₁ = 0`) and taking an ideal-dilute
solute, `μ₂ = μ° + R T ln c`, gives the **Gibbs adsorption isotherm**
`Γ₂ = -(1 / R T) dγ / d ln c = -(c / R T) dγ / dc`.
If the solute follows the Langmuir isotherm `Γ₂ = Γ_max K c / (1 + K c)` (SF-01), integrating
from the pure solvent (`γ(0) = γ₀`) gives the **Szyszkowski equation**
`γ = γ₀ - R T Γ_max ln(1 + K c)`, and conversely the Szyszkowski curve has exactly the Langmuir
surface excess.

**Setting and assumptions.**
* SF-08.1 derives the interfacial Gibbs–Duhem relation from TH-03. We reuse the state space and
  `gibbsDuhem_differential` of FormalChem's `ChemPaperLib.Thermodynamics.GibbsDuhem`. A surface
  state `x : State (Fin 2)` is `(S^σ, A, n^σ)` with the area `A` in the "volume" slot and the
  excess amounts `n^σ 0` (solvent) and `n^σ 1` (solute). With `I := intensiveVariables U x` one has
  `T = I.1`, `γ = -I.2.1` (since `∂U/∂A = γ`) and `μᵢ = I.2.2 i`. The surface excess energy `U`
  is extensive and differentiable on an open domain `D`. A composition path `c ↦ x c` of
  interfacial equilibrium states, parametrized by the bulk solute concentration, has intensive
  variables `(T₀, -γ c, μ · c)` near the concentration of interest (constant temperature). Pressure
  does not appear (dividing surface with zero excess volume).
* SF-08.2 takes the resulting relation `dγ/dc = -Γ₁ dμ₁/dc - Γ₂ dμ₂/dc` at `c` as an explicit
  hypothesis, with `μ₂` differentiable at `c` (the solvent term drops out, so no regularity of `μ₁`
  is needed), the dividing-surface convention `Γ₁ = 0`, and the
  ideal-dilute chemical potential `μ₂ = μ° + R T ln c` near `c`; `R, T, c > 0`.
* `gibbsExcess R T γ c := -(1 / R T) (c γ'(c))` is the right-hand side of the isotherm; Langmuir
  adsorption is FormalChem's `adsorbedAmount Γ_max K c = Γ_max · K c / (1 + K c)` (SF-01), with
  the concentration in the place of the pressure.
* SF-08.4 assumes `γ` differentiable at every `c > 0` and continuous from the right at `c = 0`,
  where it takes the pure-solvent value `γ₀`.

**Not covered.** Ionic surfactants (the factor 2 or the salt effect from counter-ion adsorption);
non-ideal activities; temperature or pressure variations; other dividing-surface conventions
(relative versus absolute excesses); multicomponent solutions; the molecular justification of the
Langmuir isotherm at the liquid surface; the existence and differentiability of the equilibrium
path (assumed, not derived from `U`).

**Proof sketch.** SF-08.1: TH-03's `gibbsDuhem_differential` with intensive-variable derivative
`(0, -γ', μ')` along the path, divided by `A > 0`. SF-08.2: by uniqueness of derivatives
`dμ₂/dc = R T / c`, so `γ' = -Γ₂ R T / c`; the chain rule through `exp` gives `dγ / d ln c`.
SF-08.3: `d/dc ln(1 + K c) = K / (1 + K c)`. SF-08.4: `γ` minus the Szyszkowski curve has zero
derivative on `(0, ∞)` and is continuous on `[0, c]`, so by the mean value theorem it is constant.

Catalogue id SF-08 (propositions SF-08.1 to SF-08.4).
-/

namespace Coelestis.Surface

open Filter Set ChemPaperLib.Thermodynamics.GibbsDuhem ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
open scoped Topology

/-- Right-hand side of the Gibbs adsorption isotherm, `-(1 / R T) dγ / d ln c = -(c / R T) dγ/dc`,
for interfacial tension `γ` as a function of the solute concentration `c`. -/
noncomputable def gibbsExcess (R T : ℝ) (γ : ℝ → ℝ) (c : ℝ) : ℝ :=
  -(1 / (R * T)) * (c * deriv γ c)

/-- Szyszkowski equation `γ(c) = γ₀ - R T Γ_max ln(1 + K c)`. -/
noncomputable def szyszkowski (γ₀ R T Γmax K c : ℝ) : ℝ :=
  γ₀ - R * T * Γmax * Real.log (1 + K * c)

/-- **Interfacial Gibbs–Duhem relation at constant temperature** (SF-08.1). For an extensive,
differentiable surface excess energy `U(S^σ, A, n^σ)` of a two-component interface and a
differentiable composition path `c ↦ x c` of states of positive area whose intensive variables are
`(T₀, -γ c, μ · c)` near `c`, with `γ` and the `μᵢ` differentiable at `c`,
`dγ/dc = -Γ₀ dμ₀/dc - Γ₁ dμ₁/dc` with surface excesses `Γᵢ = nᵢ^σ / A`. -/
theorem interfacial_gibbs_duhem {U : State (Fin 2) → ℝ} {D : Set (State (Fin 2))}
    (hExt : ExtensiveOn U D) (hU : DifferentiableOn ℝ U D)
    {x : ℝ → State (Fin 2)} {γ : ℝ → ℝ} {μ : Fin 2 → ℝ → ℝ} {T₀ c : ℝ} {v : State (Fin 2)}
    {dμ : Fin 2 → ℝ}
    (hc : x c ∈ D) (hArea : 0 < (x c).2.1) (hx : HasDerivAt x v c)
    (hγ : DifferentiableAt ℝ γ c) (hμ : ∀ i, HasDerivAt (μ i) (dμ i) c)
    (hPath : ∀ᶠ c' in 𝓝 c, intensiveVariables U (x c') = (T₀, -γ c', fun i => μ i c')) :
    HasDerivAt γ (-((x c).2.2 0 / (x c).2.1 * dμ 0) - (x c).2.2 1 / (x c).2.1 * dμ 1) c := by
  set g := deriv γ c
  have hg : HasDerivAt γ g c := hγ.hasDerivAt
  have hpi : HasDerivAt (fun c' : ℝ => fun i : Fin 2 => μ i c') dμ c := by
    rw [hasDerivAt_pi]
    exact hμ
  have hq : HasDerivAt (intensiveVariables U ∘ x) ((0 : ℝ), -g, dμ) c := by
    have h := (hasDerivAt_const c T₀).prodMk (hg.neg.prodMk hpi)
    exact h.congr_of_eventuallyEq hPath
  have hGD := gibbsDuhem_differential hExt hU hc hx hq
  rw [Fin.sum_univ_two] at hGD
  have hA := hArea.ne'
  have : g = -((x c).2.2 0 / (x c).2.1 * dμ 0) - (x c).2.2 1 / (x c).2.1 * dμ 1 := by
    field_simp
    linear_combination hGD
  rwa [this] at hg

/-- **Gibbs adsorption isotherm** (SF-08.2). At constant temperature, if the interfacial tension
obeys the Gibbs adsorption equation `dγ/dc = -Γ₁ dμ₁/dc - Γ₂ dμ₂/dc` at a concentration `c > 0`
(`dμ₂` the derivative of the solute potential `μ₂` at `c`; `dμ₁`, the solvent's, may be any number
because it is multiplied by `Γ₁ = 0`), the dividing surface is placed so that the solvent excess vanishes (`Γ₁ = 0`), and the solute is
ideal-dilute (`μ₂ = μ° + R T ln c` near `c`), then
`Γ₂ = -(1 / R T) dγ / d ln c`: both as `Γ₂ = -(c / R T) dγ/dc` and as the derivative of
`u ↦ γ(eᵘ)` at `u = ln c` being `-R T Γ₂`. -/
theorem gibbs_adsorption_isotherm {γ μ₂ : ℝ → ℝ} {R T μ₀ c Γ₁ Γ₂ dμ₁ dμ₂ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hc : 0 < c) (hμ₂ : HasDerivAt μ₂ dμ₂ c)
    (hIdeal : ∀ᶠ c' in 𝓝 c, μ₂ c' = μ₀ + R * T * Real.log c')
    (hGD : HasDerivAt γ (-(Γ₁ * dμ₁) - Γ₂ * dμ₂) c) (hΓ₁ : Γ₁ = 0) :
    Γ₂ = gibbsExcess R T γ c ∧
      HasDerivAt (fun u => γ (Real.exp u)) (-(R * T * Γ₂)) (Real.log c) := by
  have hlog : HasDerivAt (fun c' => μ₀ + R * T * Real.log c') (R * T * c⁻¹) c :=
    ((Real.hasDerivAt_log hc.ne').const_mul (R * T)).const_add μ₀
  have hdμ₂ : dμ₂ = R * T * c⁻¹ := hμ₂.unique (hlog.congr_of_eventuallyEq hIdeal)
  subst hΓ₁ hdμ₂
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  have hc0 := hc.ne'
  refine ⟨?_, ?_⟩
  · unfold gibbsExcess
    rw [hGD.deriv]
    field_simp
    ring
  · have hγ' : HasDerivAt γ (-(0 * dμ₁) - Γ₂ * (R * T * c⁻¹)) (Real.exp (Real.log c)) := by
      rwa [Real.exp_log hc]
    have hcomp := hγ'.comp (Real.log c) (Real.hasDerivAt_exp (Real.log c))
    rw [Real.exp_log hc] at hcomp
    have hval : -(R * T * Γ₂) = (-(0 * dμ₁) - Γ₂ * (R * T * c⁻¹)) * c := by
      field_simp
      ring
    rw [hval]
    exact hcomp

/-- **The Szyszkowski equation has the Langmuir surface excess** (SF-08.3). For `K > 0`,
`R T ≠ 0` and `c > 0`, the Gibbs isotherm applied to `γ(c) = γ₀ - R T Γ_max ln(1 + K c)` gives
`Γ₂ = Γ_max K c / (1 + K c)`, FormalChem's Langmuir `adsorbedAmount` (SF-01). -/
theorem szyszkowski_gibbsExcess {γ₀ R T Γmax K c : ℝ} (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hc : 0 < c) :
    gibbsExcess R T (szyszkowski γ₀ R T Γmax K) c = adsorbedAmount Γmax K c := by
  have hpos : 0 < 1 + K * c := by positivity
  have hd : HasDerivAt (szyszkowski γ₀ R T Γmax K)
      (-(R * T * Γmax * (K / (1 + K * c)))) c := by
    have h1 : HasDerivAt (fun c' => 1 + K * c') K c := by
      simpa using ((hasDerivAt_id c).const_mul K).const_add 1
    have h2 := (h1.log hpos.ne').const_mul (R * T * Γmax)
    exact h2.const_sub γ₀
  unfold gibbsExcess adsorbedAmount coverage
  rw [hd.deriv]
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  field_simp

/-- **Langmuir adsorption integrates to the Szyszkowski equation** (SF-08.4). If the interfacial
tension `γ` is differentiable at every concentration `c > 0`, its Gibbs surface excess there is
the Langmuir amount `Γ_max K c / (1 + K c)` with `K > 0`, and `γ` is continuous from the right at
`c = 0` with the pure-solvent value `γ(0) = γ₀`, then `γ(c) = γ₀ - R T Γ_max ln(1 + K c)` for
every `c ≥ 0`. -/
theorem szyszkowski_of_langmuir {γ : ℝ → ℝ} {γ₀ R T Γmax K : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hK : 0 < K) (hdiff : ∀ c, 0 < c → DifferentiableAt ℝ γ c)
    (hLangmuir : ∀ c, 0 < c → gibbsExcess R T γ c = adsorbedAmount Γmax K c)
    (hcont : ContinuousWithinAt γ (Ici 0) 0) (hγ₀ : γ 0 = γ₀) :
    ∀ c, 0 ≤ c → γ c = szyszkowski γ₀ R T Γmax K c := by
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  -- derivative of `γ` at positive concentration
  have hγd : ∀ c, 0 < c → HasDerivAt γ (-(R * T * Γmax * (K / (1 + K * c)))) c := by
    intro c hc
    have h := hLangmuir c hc
    unfold gibbsExcess adsorbedAmount coverage at h
    have hpos : 0 < 1 + K * c := by positivity
    have : deriv γ c = -(R * T * Γmax * (K / (1 + K * c))) := by
      field_simp at h
      have h' : deriv γ c * (1 + K * c) = -(R * T * Γmax * K) := by linear_combination -h
      field_simp
      linear_combination h'
    exact this ▸ (hdiff c hc).hasDerivAt
  have hsd : ∀ c, 0 < c → HasDerivAt (szyszkowski γ₀ R T Γmax K)
      (-(R * T * Γmax * (K / (1 + K * c)))) c := by
    intro c hc
    have hpos : 0 < 1 + K * c := by positivity
    have h1 : HasDerivAt (fun c' => 1 + K * c') K c := by
      simpa using ((hasDerivAt_id c).const_mul K).const_add 1
    exact ((h1.log hpos.ne').const_mul (R * T * Γmax)).const_sub γ₀
  set f : ℝ → ℝ := fun c => γ c - szyszkowski γ₀ R T Γmax K c
  have hf : ∀ c, 0 < c → HasDerivAt f 0 c := by
    intro c hc
    convert (hγd c hc).sub (hsd c hc) using 1
    ring
  have hscont : ContinuousWithinAt (szyszkowski γ₀ R T Γmax K) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun c' : ℝ => 1 + K * c') 0 := by fun_prop
    exact continuousAt_const.sub (continuousAt_const.mul (h1.log (by simp)))
  intro c hc
  rcases hc.eq_or_lt with rfl | hc
  · simp [szyszkowski, hγ₀]
  have hcontf : ContinuousOn f (Icc 0 c) := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hy0
    · exact (hcont.sub hscont).mono Icc_subset_Ici_self
    · exact (hf y hy0).continuousAt.continuousWithinAt
  obtain ⟨d, hd, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hc hcontf
    (fun y hy => hf y hy.1)
  have hf0 : f 0 = 0 := by simp [f, szyszkowski, hγ₀]
  have : f c = 0 := by
    rw [hf0] at hslope
    field_simp at hslope
    linarith
  simp only [f] at this
  linarith

end Coelestis.Surface
