import ChemPaperLib.Thermodynamics.GibbsDuhem
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Field

/-!
# EC-19 · Lippmann electrocapillary equation

**Theory.** At an ideally polarizable electrode (mercury in a solution of inert electrolyte, say)
no charge crosses the interface, so the charge `q` on the metal is an independent extensive
variable of the interface, conjugate to the electrode potential `E`. The surface excess internal
energy is then `U^σ(S^σ, A, q, n^σ)` with fundamental differential
`dU^σ = T dS^σ + γ dA + E dq + Σᵢ μᵢ dnᵢ^σ`, and it is extensive (homogeneous of degree one).
The Euler relation and the Gibbs–Duhem equation (TH-03) give the interfacial Gibbs adsorption
equation `dγ = -s^σ dT - σ_M dE - Σᵢ Γᵢ dμᵢ`, with `s^σ = S^σ / A`, metal charge density
`σ_M = q / A` and surface excesses `Γᵢ = nᵢ^σ / A`. At constant temperature and constant
composition (all `μᵢ` fixed) this is **Lippmann's equation** `dγ/dE = -σ_M`. Consequences:
the differential capacitance `C_d = dσ_M/dE` equals `-d²γ/dE²`; the electrocapillary maximum
(`dγ/dE = 0`) lies at the potential of zero charge (`σ_M = 0`), and conversely a potential of
zero charge with `C_d > 0` is a local maximum of `γ`; with constant capacitance the
electrocapillary curve is the parabola `γ(E) = γ_pzc - (C/2)(E - E_pzc)²`.

**Setting.** We reuse the state space and Gibbs–Duhem theorem of FormalChem's
`ChemPaperLib.Thermodynamics.GibbsDuhem` (catalogue TH-03). A state `x : State (Option κ)` is
`(S^σ, A, n)` with `n none = q` the metal charge and `n (some i) = nᵢ^σ` the surface excess of
species `i : κ`. The second slot of that library is the volume, with intensive variable
`-∂U/∂V = p`; here it is the area, so the intensive variable is `-∂U/∂A = -γ`. Thus, with
`I := intensiveVariables U x`, one has `T = I.1`, `γ = -I.2.1`, `E = I.2.2 none` and
`μᵢ = I.2.2 (some i)`. The surface energy `U` is assumed extensive (`ExtensiveOn`) and
differentiable on an open domain `D` of states. Pressure is held fixed and does not appear as a
variable (Gibbs dividing surface with zero excess volume). `E` is measured against any fixed
reference electrode; only its differential matters.

Lippmann's equation is stated along a path `e ↦ x e` of interfacial equilibrium states
parametrized by the electrode potential `e`, on which the intensive variables are
`(T₀, -γ e, E = e, μ = μ₀)` near the potential of interest: this is the precise meaning of
"constant temperature and composition". The path and `γ` are assumed differentiable there.
The capacitance, maximum and parabola results take Lippmann's equation itself as hypothesis on
functions `γ σ : ℝ → ℝ` (interfacial tension and metal charge density against `E`).

**Not covered.** Electrodes that are not ideally polarizable (charge transfer, where `q` is not
an independent variable); variation of composition, hence specific adsorption and the
Esin–Markov coefficients; the choice of independent components in Parsons' or Gibbs'
convention and the relation of `μᵢ` to measurable salt activities; the existence of the
equilibrium path and the differentiability of `γ` (assumed, not derived from `U`); pressure
and temperature variations; any microscopic double-layer model (EC-07, EC-21).

**Proof sketch.** EC-19.1 is TH-03's `gibbsDuhem_differential` read in interfacial variables
and divided by `A > 0`. For EC-19.2 the hypothesis on the intensive variables gives their
derivative `(0, -γ', (1, 0))` along the path; EC-19.1 then yields `γ' = -q/A`. EC-19.3:
`deriv γ = -σ` near `E`, so `(deriv γ)' = -σ'`. EC-19.4: a local maximum has zero derivative.
EC-19.5: second-derivative test from Mathlib with `(deriv γ)' = -C < 0`. EC-19.6:
`γ + C/2 (E - E_pzc)²` has zero derivative, hence is constant.

Catalogue id EC-19 (propositions EC-19.1 to EC-19.6).
-/

namespace Coelestis.Electrochemistry

open Filter ChemPaperLib.Thermodynamics.GibbsDuhem
open scoped Topology

/-- **Interfacial Gibbs adsorption equation** (EC-19.1). For an extensive, differentiable surface
excess energy `U(S^σ, A, (q, n^σ))` of an ideally polarizable interface and a differentiable path
of states of positive area, with intensive variables `(T, -γ, (E, μ))` differentiable along it
with derivative `dq`, one has `dγ = -(S^σ/A) dT - (q/A) dE - Σᵢ (nᵢ^σ/A) dμᵢ`, where
`dγ = -dq.2.1`, `dT = dq.1`, `dE = dq.2.2 none`, `dμᵢ = dq.2.2 (some i)`. -/
theorem interfacial_gibbs_adsorption {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : State (Option κ) → ℝ} {D : Set (State (Option κ))}
    (hExt : ExtensiveOn U D) (hU : DifferentiableOn ℝ U D)
    {x : ℝ → State (Option κ)} {t : ℝ} {v dq : State (Option κ)}
    (ht : x t ∈ D) (hArea : 0 < (x t).2.1)
    (hx : HasDerivAt x v t) (hq : HasDerivAt (intensiveVariables U ∘ x) dq t) :
    -dq.2.1 = -((x t).1 / (x t).2.1) * dq.1 - ((x t).2.2 none / (x t).2.1) * dq.2.2 none
      - ∑ i : κ, ((x t).2.2 (some i) / (x t).2.1) * dq.2.2 (some i) := by
  have hGD := gibbsDuhem_differential hExt hU ht hx hq
  rw [Fintype.sum_option] at hGD
  have hA := hArea.ne'
  field_simp
  rw [← Finset.sum_div]
  field_simp
  linear_combination hGD

/-- **Lippmann's electrocapillary equation** (EC-19.2). Along a differentiable path `e ↦ x e` of
interfacial states, parametrized by the electrode potential `e`, on which (near `E`) the
temperature is `T₀`, the chemical potentials are `μ₀`, the potential is `e` and the interfacial
tension is `γ e`, the electrocapillary curve satisfies `dγ/dE = -σ_M` with `σ_M = q / A` the
charge density on the metal. -/
theorem lippmann_equation {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : State (Option κ) → ℝ} {D : Set (State (Option κ))}
    (hExt : ExtensiveOn U D) (hU : DifferentiableOn ℝ U D)
    {x : ℝ → State (Option κ)} {γ : ℝ → ℝ} {T₀ : ℝ} {μ₀ : κ → ℝ} {E : ℝ} {v : State (Option κ)}
    (hE : x E ∈ D) (hArea : 0 < (x E).2.1) (hx : HasDerivAt x v E)
    (hγ : DifferentiableAt ℝ γ E)
    (hPath : ∀ᶠ e in 𝓝 E, intensiveVariables U (x e) = (T₀, -γ e, fun o => o.elim e μ₀)) :
    HasDerivAt γ (-((x E).2.2 none / (x E).2.1)) E := by
  set g := deriv γ E
  have hg : HasDerivAt γ g E := hγ.hasDerivAt
  have hpi : HasDerivAt (fun e : ℝ => fun o : Option κ => o.elim e μ₀)
      (fun o : Option κ => o.elim (1 : ℝ) (fun _ => 0)) E := by
    rw [hasDerivAt_pi]
    intro o
    cases o with
    | none => exact hasDerivAt_id' E
    | some i => simpa using hasDerivAt_const E (μ₀ i)
  have hq : HasDerivAt (intensiveVariables U ∘ x)
      ((0 : ℝ), -g, fun o : Option κ => o.elim (1 : ℝ) (fun _ => 0)) E := by
    have h := (hasDerivAt_const E T₀).prodMk (hg.neg.prodMk hpi)
    exact h.congr_of_eventuallyEq hPath
  have hGD := gibbsDuhem_differential hExt hU hE hx hq
  rw [Fintype.sum_option] at hGD
  simp at hGD
  have hA := hArea.ne'
  have : g = -((x E).2.2 none / (x E).2.1) := by
    field_simp
    linear_combination hGD
  rwa [this] at hg

/-- **Differential capacitance from the electrocapillary curve** (EC-19.3). If Lippmann's equation
`dγ/dE = -σ` holds at every potential near `E` and the charge density has derivative
`C = dσ/dE` (the differential capacitance) at `E`, then `d²γ/dE² = -C` at `E`. -/
theorem capacitance_eq_neg_second_deriv {γ σ : ℝ → ℝ} {E C : ℝ}
    (hLip : ∀ᶠ e in 𝓝 E, HasDerivAt γ (-σ e) e) (hσ : HasDerivAt σ C E) :
    HasDerivAt (deriv γ) (-C) E := by
  have heq : deriv γ =ᶠ[𝓝 E] fun e => -σ e := hLip.mono fun e he => he.deriv
  exact hσ.neg.congr_of_eventuallyEq heq

/-- **The electrocapillary maximum lies at the potential of zero charge** (EC-19.4). If Lippmann's
equation `dγ/dE = -σ` holds at `E`, then `γ` is stationary at `E` exactly when `σ E = 0`, and in
particular a local maximum of the interfacial tension occurs only where the metal is
uncharged. -/
theorem electrocapillary_max_at_pzc {γ σ : ℝ → ℝ} {E : ℝ}
    (hLip : HasDerivAt γ (-σ E) E) :
    (deriv γ E = 0 ↔ σ E = 0) ∧ (IsLocalMax γ E → σ E = 0) := by
  refine ⟨?_, fun hMax => ?_⟩
  · rw [hLip.deriv, neg_eq_zero]
  · have := hMax.hasDerivAt_eq_zero hLip
    simpa using this

/-- **A potential of zero charge with positive capacitance is an electrocapillary maximum**
(EC-19.5). If Lippmann's equation `dγ/dE = -σ` holds near `E`, the metal is uncharged at `E`
(`σ E = 0`) and the differential capacitance `C = dσ/dE` at `E` is positive, then `γ` has a
local maximum at `E`. -/
theorem pzc_isLocalMax {γ σ : ℝ → ℝ} {E C : ℝ}
    (hLip : ∀ᶠ e in 𝓝 E, HasDerivAt γ (-σ e) e) (hσ : HasDerivAt σ C E)
    (hC : 0 < C) (hpzc : σ E = 0) :
    IsLocalMax γ E := by
  have hE := hLip.self_of_nhds
  refine isLocalMax_of_deriv_deriv_neg ?_ ?_ hE.continuousAt
  · rw [(capacitance_eq_neg_second_deriv hLip hσ).deriv]
    linarith
  · rw [hE.deriv, hpzc, neg_zero]

/-- **Parabolic electrocapillary curve for constant capacitance** (EC-19.6). If Lippmann's
equation holds at every potential with charge density `σ(E) = C (E - E_pzc)` (constant
differential capacitance `C`, zero charge at `E_pzc`), then
`γ(E) = γ(E_pzc) - (C/2)(E - E_pzc)²` for all `E`; for `C ≥ 0` the maximum of `γ` is at
`E_pzc`. -/
theorem parabolic_electrocapillary {γ : ℝ → ℝ} {C Epzc : ℝ}
    (hLip : ∀ e, HasDerivAt γ (-(C * (e - Epzc))) e) :
    (∀ e, γ e = γ Epzc - C / 2 * (e - Epzc) ^ 2) ∧ (0 ≤ C → ∀ e, γ e ≤ γ Epzc) := by
  have hpar : ∀ e, γ e = γ Epzc - C / 2 * (e - Epzc) ^ 2 := by
    let f : ℝ → ℝ := fun e => γ e + C / 2 * (e - Epzc) ^ 2
    have hf : ∀ e, HasDerivAt f 0 e := by
      intro e
      have h1 : HasDerivAt (fun e : ℝ => (e - Epzc) ^ 2) (2 * (e - Epzc)) e := by
        convert ((hasDerivAt_id' e).sub_const Epzc).pow 2 using 1; ring
      have h2 := (hLip e).add (h1.const_mul (C / 2))
      convert h2 using 1
      ring
    have hconst := is_const_of_deriv_eq_zero (fun e => (hf e).differentiableAt)
      (fun e => (hf e).deriv)
    intro e
    have := hconst e Epzc
    simp only [f, sub_self] at this
    linarith
  refine ⟨hpar, fun hC e => ?_⟩
  rw [hpar e]
  nlinarith [sq_nonneg (e - Epzc)]

end Coelestis.Electrochemistry
