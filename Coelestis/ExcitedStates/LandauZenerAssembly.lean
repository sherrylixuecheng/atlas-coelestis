import Coelestis.ExcitedStates.LandauZenerTwoLevel
import Coelestis.ExcitedStates.LandauZenerExact

/-!
# Landau–Zener transition: assembly (ES-09)

Theory. Landau (1932) and Zener (1932): for the linear two-level sweep
`iħ ċ₁ = (α t / 2) c₁ + V c₂`, `iħ ċ₂ = V c₁ − (α t / 2) c₂`, a system that starts in the first
diabatic state at `t → −∞` stays in it at `t → +∞` with probability `exp(−2π V² / (ħ |α|))`.

This module re-exposes, under one module, the results proved in
`Coelestis.ExcitedStates.LandauZenerTwoLevel` (norm conservation, uniqueness, interaction picture,
Duhamel equation, first-order weak-coupling limit) and `Coelestis.ExcitedStates.LandauZenerExact`
(structural symmetries, connection formula, explicit integral solution, its values at `t = 0`,
the exact survival probability, global existence and existence of the scattering solution).
Each theorem below is a wrapper with the hypotheses of the original intact.

Setting and inputs: `ħ`, the sweep rate `α ≠ 0` and the real coupling `V` are explicit
parameters; a solution is any pair of everywhere-differentiable amplitudes obeying the equations
(`IsLandauZenerSolution`). The incoming condition is encoded as normalization together with
`c₂(t) → 0` as `t → −∞`.

Not covered: the phases of the outgoing amplitudes (only moduli are claimed; the amplitudes carry
diabatic and logarithmic phases and have no limits), operator-theoretic scattering theory, and
other sweep profiles.

Catalogue id: ES-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate Real

/-- Unitarity: the total population `|c₁|² + |c₂|²` is conserved. -/
theorem lz_norm_conserved {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (s t : ℝ) :
    ‖c₁ t‖ ^ 2 + ‖c₂ t‖ ^ 2 = ‖c₁ s‖ ^ 2 + ‖c₂ s‖ ^ 2 :=
  landauZener_norm_conserved hSol s t

/-- Uniqueness: two solutions with the same amplitudes at one time coincide. -/
theorem lz_unique {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (t₀ : ℝ)
    (hInit₁ : c₁ t₀ = d₁ t₀) (hInit₂ : c₂ t₀ = d₂ t₀) :
    c₁ = d₁ ∧ c₂ = d₂ :=
  landauZener_unique hSolC hSolD t₀ hInit₁ hInit₂

/-- Interaction picture: removing the diabatic phases `e^{∓iθ}` leaves only the
coupling, multiplied by the oscillating factor `e^{±2iθ}`. -/
theorem lz_interaction_picture {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (t : ℝ) :
    HasDerivAt (fun s => cexp (I * lzPhase hbar alpha s) * c₁ s)
        (-(I * V / hbar) * (cexp (2 * I * lzPhase hbar alpha t) *
          (cexp (-(I * lzPhase hbar alpha t)) * c₂ t))) t ∧
    HasDerivAt (fun s => cexp (-(I * lzPhase hbar alpha s)) * c₂ s)
        (-(I * V / hbar) * (cexp (-(2 * I * lzPhase hbar alpha t)) *
          (cexp (I * lzPhase hbar alpha t) * c₁ t))) t :=
  landauZener_interactionPicture hSol t

/-- Duhamel form of the interaction-picture equation for the transition amplitude
`a₂ = e^{−iθ} c₂`; replacing `a₁` by `1` on the right is first-order perturbation theory. -/
theorem lz_duhamel {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (T₀ T : ℝ) :
    cexp (-(I * lzPhase hbar alpha T)) * c₂ T - cexp (-(I * lzPhase hbar alpha T₀)) * c₂ T₀ =
      -(I * V / hbar) * ∫ s in T₀..T,
        cexp (-(2 * I * lzPhase hbar alpha s)) * (cexp (I * lzPhase hbar alpha s) * c₁ s) :=
  landauZener_duhamel hSol T₀ T

/-- The Fresnel integral `∫ e^{−iαt²/(2ħ)} dt`, regularized by adiabatic switching
`e^{−εt²}`, equals a complex Gaussian integral for `ε > 0` and converges as `ε → 0⁺`
to `(π / (iα/(2ħ)))^{1/2}`. -/
theorem lz_fresnel_limit {hbar alpha : ℝ} (hHbar : 0 < hbar) (hAlpha : alpha ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ,
        cexp (-(ε : ℂ) * (t : ℂ) ^ 2) * cexp (-(2 * I * lzPhase hbar alpha t)))
      (𝓝[>] 0) (𝓝 (((π : ℂ) / (I * ((alpha / (2 * hbar) : ℝ) : ℂ))) ^ (1 / 2 : ℂ))) :=
  landauZener_fresnel_limit hHbar hAlpha

/-- Weak-coupling Landau–Zener: the first-order transition probability, with the adiabatic
switching removed (`ε → 0⁺`), equals `2πV²/(ħ|α|)`. -/
theorem lz_first_order_transition_probability {hbar alpha : ℝ} (hHbar : 0 < hbar)
    (hAlpha : alpha ≠ 0) (V : ℝ) :
    Tendsto (fun ε : ℝ => ‖lzFirstOrderAmplitude hbar alpha V ε‖ ^ 2) (𝓝[>] 0)
      (𝓝 (2 * π * V ^ 2 / (hbar * |alpha|))) :=
  landauZener_firstOrder_transitionProbability hHbar hAlpha V

/-- The Wronskian `c₁ d₂ − c₂ d₁` of two solutions is constant (`H(t)` is traceless). -/
theorem lz_wronskian_const {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (s t : ℝ) :
    c₁ t * d₂ t - c₂ t * d₁ t = c₁ s * d₂ s - c₂ s * d₁ s :=
  landauZener_wronskian_const hSolC hSolD s t

/-- Reflection symmetry: `t ↦ (c₁(−t), −c₂(−t))` is again a solution. -/
theorem lz_reflect {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) :
    IsLandauZenerSolution hbar alpha V (fun t => c₁ (-t)) (fun t => -c₂ (-t)) :=
  landauZener_reflect hSol

/-- Time rescaling `t ↦ κ t` maps solutions for `(α, V)` to solutions for `(α κ², V κ)`. -/
theorem lz_time_rescaling {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (κ : ℝ) :
    IsLandauZenerSolution hbar (alpha * κ ^ 2) (V * κ) (fun t => c₁ (κ * t))
      (fun t => c₂ (κ * t)) :=
  landauZener_comp_mul hSol κ

/-- Complex conjugation maps solutions for `(α, V)` to solutions for `(−α, −V)`. -/
theorem lz_conj {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) :
    IsLandauZenerSolution hbar (-alpha) (-V) (fun t => conj (c₁ t)) (fun t => conj (c₂ t)) :=
  landauZener_conj hSol

/-- Removing `ħ`: the equations for `(ħ, α, V)` are those for `(1, α/ħ, V/ħ)`. -/
theorem lz_hbar_removal {hbar alpha V : ℝ} (hHbar : hbar ≠ 0) {c₁ c₂ : ℝ → ℂ} :
    IsLandauZenerSolution hbar alpha V c₁ c₂ ↔
      IsLandauZenerSolution 1 (alpha / hbar) (V / hbar) c₁ c₂ :=
  landauZener_hbar_iff hHbar

/-- Linear combinations of solutions are solutions. -/
theorem lz_linear {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (a b : ℂ) :
    IsLandauZenerSolution hbar alpha V (fun t => a * c₁ t + b * d₁ t)
      (fun t => a * c₂ t + b * d₂ t) :=
  landauZener_linear hSolC hSolD a b

/-- Connection formula. For a normalized solution whose second amplitude vanishes as
`t → −∞`, the Wronskian with its reflection, evaluated at `t = 0` and as `t → +∞`, gives
`|c₁(+∞)|² = (|c₁(0)|² − |c₂(0)|²)²`. -/
theorem lz_connection {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 ((‖c₁ 0‖ ^ 2 - ‖c₂ 0‖ ^ 2) ^ 2)) :=
  landauZener_connection hSol hNorm hIn

/-- The explicit integrals solve the scaled Landau–Zener equations
`i ċ₁ = t c₁ + g c₂`, `i ċ₂ = g c₁ − t c₂` (`ħ = 1`, `α = 2`). -/
theorem lz_explicit_solution (g : ℝ) (hg : g ≠ 0) :
    IsLandauZenerSolution 1 2 g (lzExactSol₁ g) (lzExactSol₂ g) :=
  lzExact_isSolution g hg

/-- The second amplitude of the explicit solution vanishes as `t → −∞`
(it is bounded by `√2 / |t|`). -/
theorem lz_explicit_second_amplitude_tendsto_atBot (g : ℝ) : Tendsto (lzExactSol₂ g) atBot (𝓝 0) :=
  lzExactSol₂_tendsto_atBot g

/-- `|c₂(0)|² = π / cosh(πg²/4)` for the explicit solution. -/
theorem lz_explicit_second_amplitude_normSq_zero (g : ℝ) :
    ‖lzExactSol₂ g 0‖ ^ 2 = π / Real.cosh (π * g ^ 2 / 4) :=
  lzExactSol₂_normSq_zero g

/-- `|c₁(0)|² = π / sinh(πg²/4)` for the explicit solution. -/
theorem lz_explicit_first_amplitude_normSq_zero (g : ℝ) (hg : g ≠ 0) :
    ‖lzExactSol₁ g 0‖ ^ 2 = π / Real.sinh (π * g ^ 2 / 4) :=
  lzExactSol₁_normSq_zero g hg

/-- Exact Landau–Zener formula in scaled units (`ħ = 1`, `α = 2`, coupling `g ≠ 0`):
a normalized solution with `c₂(t) → 0` as `t → −∞` has `|c₁(t)|² → exp(−πg²)` as `t → +∞`. -/
theorem lz_survival_scaled {g : ℝ} (hg : g ≠ 0) {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution 1 2 g c₁ c₂) (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1)
    (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (Real.exp (-(π * g ^ 2)))) :=
  landauZener_survival_scaled hg hSol hNorm hIn

/-- Zero coupling: a normalized solution with `c₂(t) → 0` as `t → −∞` stays in the first
diabatic state, `|c₁(t)|² = 1`. -/
theorem lz_zero_coupling {hbar alpha : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha 0 c₁ c₂) (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1)
    (hIn : Tendsto c₂ atBot (𝓝 0)) (t : ℝ) : ‖c₁ t‖ ^ 2 = 1 :=
  landauZener_zeroCoupling hSol hNorm hIn t

/-- **Landau–Zener formula.** For `ħ > 0`, `α ≠ 0` and real `V`, every normalized solution of
`iħ ċ₁ = (αt/2) c₁ + V c₂`, `iħ ċ₂ = V c₁ − (αt/2) c₂` whose second amplitude vanishes as
`t → −∞` starts in the first diabatic state (`|c₁|² → 1` as `t → −∞`) and ends with
survival probability `|c₁(t)|² → exp(−2πV²/(ħ|α|))` as `t → +∞`. -/
theorem lz_survival_probability {hbar alpha V : ℝ} (hHbar : 0 < hbar) (hAlpha : alpha ≠ 0)
    {c₁ c₂ : ℝ → ℂ} (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atBot (𝓝 1) ∧
      Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop
        (𝓝 (Real.exp (-(2 * π * V ^ 2 / (hbar * |alpha|))))) :=
  landauZener_survival_exact hHbar hAlpha hSol hNorm hIn

/-- Global existence: for any data `(p, q)` at any finite time `t₀` there is a solution
on all of `ℝ` (unique by `landauZener_unique`). -/
theorem lz_exists_solution {hbar alpha V : ℝ} (hHbar : hbar ≠ 0) (hAlpha : alpha ≠ 0)
    (t₀ : ℝ) (p q : ℂ) :
    ∃ c₁ c₂ : ℝ → ℂ, IsLandauZenerSolution hbar alpha V c₁ c₂ ∧ c₁ t₀ = p ∧ c₂ t₀ = q :=
  landauZener_exists_solution hHbar hAlpha t₀ p q

/-- Existence of the scattering solution: a normalized solution with `c₂(t) → 0` as
`t → −∞` (so `|c₁(t)| → 1` there). -/
theorem lz_exists_scattering {hbar alpha V : ℝ} (hHbar : hbar ≠ 0)
    (hAlpha : alpha ≠ 0) :
    ∃ c₁ c₂ : ℝ → ℂ, IsLandauZenerSolution hbar alpha V c₁ c₂ ∧
      ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1 ∧ Tendsto c₂ atBot (𝓝 0) :=
  landauZener_exists_scattering hHbar hAlpha

end Coelestis.ExcitedStates
