import CoelestisStatements.ExcitedStates.LandauZenerTwoLevel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# ES-09 · Exact Landau–Zener formula

Setting. The diabatic two-level equations `iħ ċ₁ = (αt/2) c₁ + V c₂`,
`iħ ċ₂ = V c₁ − (αt/2) c₂` (`IsLandauZenerSolution`, from `LandauZenerTwoLevel`), with
`ħ > 0`, sweep rate `α ≠ 0` and real coupling `V` as explicit parameters.

Main result (`landauZener_survival_exact`). Every solution with `|c₁(0)|² + |c₂(0)|² = 1`
and `c₂(t) → 0` as `t → −∞` satisfies `|c₁(t)|² → 1` as `t → −∞` and
`|c₁(t)|² → exp(−2πV²/(ħ|α|))` as `t → +∞`. Such a scattering solution exists
(`landauZener_exists_scattering`), and every initial value problem at a finite time has a
global solution (`landauZener_exists_solution`; uniqueness is `landauZener_unique`).

Note on the limits. The amplitudes themselves have no limits as `t → ±∞` (they carry the
diabatic phase `e^{∓iαt²/(4ħ)}` and a logarithmic phase `|t|^{∓iV²/(ħ|α|)}`); the theorem is
about the moduli, which do converge.

Proof.
1. Structure: the Wronskian `c₁d₂ − c₂d₁` of two solutions is constant (`H(t)` is
   traceless), `t ↦ (c₁(−t), −c₂(−t))` is again a solution, and time rescaling, complex
   conjugation and `ħ`-removal reduce everything to the scaled system `ħ = 1`, `α = 2`,
   coupling `g`.
2. Connection formula (`landauZener_connection`): for a normalized solution with
   `c₂(−∞) = 0`, the Wronskian with its reflection, evaluated at `t = 0` and as `t → +∞`,
   gives `|c₁(+∞)|² = (|c₁(0)|² − |c₂(0)|²)²`. No asymptotic expansion is needed.
3. An explicit solution (`lzExact_isSolution`): with `ω = e^{iπ/4}`, `δ = g²/2` and
   `G(r) = r^{iδ} e^{−r²/4}`, the absolutely convergent integrals
   `U₂(t) = ∫₀^∞ e^{ωrt} G(r) dr` and
   `U₁(t) = −igω⁻¹ ∫₀^∞ (e^{ωrt} − 1) G(r)/r dr + (iω/g) ∫₀^∞ r G(r) dr`
   give the solution `c = e^{−it²/2} U` (Laplace-type representation; differentiation under
   the integral sign and one integration by parts in `r`).
4. `|c₂(t)| ≤ √2/|t|` for `t < 0`, so `c₂(−∞) = 0` (`lzExactSol₂_tendsto_atBot`).
5. At `t = 0` the integrals are Gamma functions; the reflection formula gives
   `|c₁(0)|² = π/sinh(πg²/4)` and `|c₂(0)|² = π/cosh(πg²/4)`.
6. Any normalized solution with `c₂(−∞) = 0` has vanishing Wronskian with the explicit one,
   hence the same ratio `|c₂(0)|²/|c₁(0)|² = tanh(πg²/4)`, and step 2 gives
   `((cosh − sinh)/(cosh + sinh))² = exp(−πg²) = exp(−2πV²/(ħ|α|))`.

Not covered: operator-theoretic scattering theory (wave operators, completeness), the
phases of the transition amplitudes, and other sweep profiles.

Catalogue id: ES-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate Real

/-! ### Structural lemmas for the Landau–Zener equations -/

/-- The Wronskian `c₁ d₂ − c₂ d₁` of two solutions is constant (`H(t)` is traceless). -/
theorem landauZener_wronskian_const {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (s t : ℝ) :
    c₁ t * d₂ t - c₂ t * d₁ t = c₁ s * d₂ s - c₂ s * d₁ s := by
  sorry

/-- Reflection symmetry: `t ↦ (c₁(−t), −c₂(−t))` is again a solution. -/
theorem landauZener_reflect {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) :
    IsLandauZenerSolution hbar alpha V (fun t => c₁ (-t)) (fun t => -c₂ (-t)) := by
  sorry

/-- Time rescaling `t ↦ κ t` maps solutions for `(α, V)` to solutions for `(α κ², V κ)`. -/
theorem landauZener_comp_mul {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (κ : ℝ) :
    IsLandauZenerSolution hbar (alpha * κ ^ 2) (V * κ) (fun t => c₁ (κ * t))
      (fun t => c₂ (κ * t)) := by
  sorry

/-- Complex conjugation maps solutions for `(α, V)` to solutions for `(−α, −V)`. -/
theorem landauZener_conj {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) :
    IsLandauZenerSolution hbar (-alpha) (-V) (fun t => conj (c₁ t)) (fun t => conj (c₂ t)) := by
  sorry

/-- Removing `ħ`: the equations for `(ħ, α, V)` are those for `(1, α/ħ, V/ħ)`. -/
theorem landauZener_hbar_iff {hbar alpha V : ℝ} (hHbar : hbar ≠ 0) {c₁ c₂ : ℝ → ℂ} :
    IsLandauZenerSolution hbar alpha V c₁ c₂ ↔
      IsLandauZenerSolution 1 (alpha / hbar) (V / hbar) c₁ c₂ := by
  sorry

/-- Linear combinations of solutions are solutions. -/
theorem landauZener_linear {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (a b : ℂ) :
    IsLandauZenerSolution hbar alpha V (fun t => a * c₁ t + b * d₁ t)
      (fun t => a * c₂ t + b * d₂ t) := by
  sorry

/-- Connection formula. For a normalized solution whose second amplitude vanishes as
`t → −∞`, the Wronskian with its reflection, evaluated at `t = 0` and as `t → +∞`, gives
`|c₁(+∞)|² = (|c₁(0)|² − |c₂(0)|²)²`. -/
theorem landauZener_connection {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 ((‖c₁ 0‖ ^ 2 - ‖c₂ 0‖ ^ 2) ^ 2)) := by
  sorry

/-! ### An explicit solution of the scaled equations (`ħ = 1`, `α = 2`) -/

/-- `ω = e^{iπ/4}` in Cartesian form. -/
noncomputable def lzOmega : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

/-- The kernel `G(r) = r^{iδ} e^{−r²/4}` with `δ = g²/2`. -/
noncomputable def lzKernel (g r : ℝ) : ℂ :=
  (r : ℂ) ^ (I * ((g ^ 2 / 2 : ℝ) : ℂ)) * cexp (-(r : ℂ) ^ 2 / 4)

/-- `∫₀^∞ e^{ωrt} G(r) dr`. -/
noncomputable def lzExactU₂ (g t : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cexp (lzOmega * r * t) * lzKernel g r

/-- `∫₀^∞ (e^{ωrt} − 1) G(r) / r dr`. -/
noncomputable def lzExactA (g t : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (cexp (lzOmega * r * t) - 1) * lzKernel g r / r

/-- `∫₀^∞ r G(r) dr`. -/
noncomputable def lzExactB (g : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) * lzKernel g r

/-- First amplitude in the gauge `u = e^{it²/2} c`. -/
noncomputable def lzExactU₁ (g t : ℝ) : ℂ :=
  -(I * g * lzOmega⁻¹) * lzExactA g t + I * lzOmega / g * lzExactB g

/-- The explicit solution of the scaled Landau–Zener equations, first amplitude. -/
noncomputable def lzExactSol₁ (g t : ℝ) : ℂ :=
  cexp (-(I * (t : ℂ) ^ 2 / 2)) * lzExactU₁ g t

/-- The explicit solution of the scaled Landau–Zener equations, second amplitude. -/
noncomputable def lzExactSol₂ (g t : ℝ) : ℂ :=
  cexp (-(I * (t : ℂ) ^ 2 / 2)) * lzExactU₂ g t

/-- The explicit integrals solve the scaled Landau–Zener equations
`i ċ₁ = t c₁ + g c₂`, `i ċ₂ = g c₁ − t c₂` (`ħ = 1`, `α = 2`). -/
theorem lzExact_isSolution (g : ℝ) (hg : g ≠ 0) :
    IsLandauZenerSolution 1 2 g (lzExactSol₁ g) (lzExactSol₂ g) := by
  sorry

/-! ### Asymptotics as `t → −∞` and values at `t = 0` -/

/-- The second amplitude of the explicit solution vanishes as `t → −∞`
(it is bounded by `√2 / |t|`). -/
theorem lzExactSol₂_tendsto_atBot (g : ℝ) : Tendsto (lzExactSol₂ g) atBot (𝓝 0) := by
  sorry

/-- `|c₂(0)|² = π / cosh(πg²/4)` for the explicit solution. -/
theorem lzExactSol₂_normSq_zero (g : ℝ) :
    ‖lzExactSol₂ g 0‖ ^ 2 = π / Real.cosh (π * g ^ 2 / 4) := by
  sorry

/-- `|c₁(0)|² = π / sinh(πg²/4)` for the explicit solution. -/
theorem lzExactSol₁_normSq_zero (g : ℝ) (hg : g ≠ 0) :
    ‖lzExactSol₁ g 0‖ ^ 2 = π / Real.sinh (π * g ^ 2 / 4) := by
  sorry

/-! ### The exact Landau–Zener formula -/

/-- Exact Landau–Zener formula in scaled units (`ħ = 1`, `α = 2`, coupling `g ≠ 0`):
a normalized solution with `c₂(t) → 0` as `t → −∞` has `|c₁(t)|² → exp(−πg²)` as `t → +∞`. -/
theorem landauZener_survival_scaled {g : ℝ} (hg : g ≠ 0) {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution 1 2 g c₁ c₂) (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1)
    (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (Real.exp (-(π * g ^ 2)))) := by
  sorry

/-- Zero coupling: a normalized solution with `c₂(t) → 0` as `t → −∞` stays in the first
diabatic state, `|c₁(t)|² = 1`. -/
theorem landauZener_zeroCoupling {hbar alpha : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha 0 c₁ c₂) (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1)
    (hIn : Tendsto c₂ atBot (𝓝 0)) (t : ℝ) : ‖c₁ t‖ ^ 2 = 1 := by
  sorry

/-- **Landau–Zener formula.** For `ħ > 0`, `α ≠ 0` and real `V`, every normalized solution of
`iħ ċ₁ = (αt/2) c₁ + V c₂`, `iħ ċ₂ = V c₁ − (αt/2) c₂` whose second amplitude vanishes as
`t → −∞` starts in the first diabatic state (`|c₁|² → 1` as `t → −∞`) and ends with
survival probability `|c₁(t)|² → exp(−2πV²/(ħ|α|))` as `t → +∞`. -/
theorem landauZener_survival_exact {hbar alpha V : ℝ} (hHbar : 0 < hbar) (hAlpha : alpha ≠ 0)
    {c₁ c₂ : ℝ → ℂ} (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atBot (𝓝 1) ∧
      Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop
        (𝓝 (Real.exp (-(2 * π * V ^ 2 / (hbar * |alpha|))))) := by
  sorry

/-! ### Existence of solutions -/

/-- Global existence: for any data `(p, q)` at any finite time `t₀` there is a solution
on all of `ℝ` (unique by `landauZener_unique`). -/
theorem landauZener_exists_solution {hbar alpha V : ℝ} (hHbar : hbar ≠ 0) (hAlpha : alpha ≠ 0)
    (t₀ : ℝ) (p q : ℂ) :
    ∃ c₁ c₂ : ℝ → ℂ, IsLandauZenerSolution hbar alpha V c₁ c₂ ∧ c₁ t₀ = p ∧ c₂ t₀ = q := by
  sorry

/-- Existence of the scattering solution: a normalized solution with `c₂(t) → 0` as
`t → −∞` (so `|c₁(t)| → 1` there). -/
theorem landauZener_exists_scattering {hbar alpha V : ℝ} (hHbar : hbar ≠ 0)
    (hAlpha : alpha ≠ 0) :
    ∃ c₁ c₂ : ℝ → ℂ, IsLandauZenerSolution hbar alpha V c₁ c₂ ∧
      ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1 ∧ Tendsto c₂ atBot (𝓝 0) := by
  sorry

end Coelestis.ExcitedStates
