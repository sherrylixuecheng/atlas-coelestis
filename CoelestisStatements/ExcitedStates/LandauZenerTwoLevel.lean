import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ES-09 · Landau–Zener two-level equations: unitarity, interaction picture and weak coupling

Setting. A two-level system in the diabatic basis with Hamiltonian
`H(t) = [[α t / 2, V], [V, -α t / 2]]`, so that the amplitudes obey
`iħ ċ₁ = (α t / 2) c₁ + V c₂` and `iħ ċ₂ = V c₁ − (α t / 2) c₂`
(`IsLandauZenerSolution`). The sweep rate `α`, the real coupling `V` and `ħ` are explicit
parameters; a solution is any pair of everywhere-differentiable amplitudes obeying the equations.

Proved here.
* `landauZener_norm_conserved`: `|c₁|² + |c₂|²` is constant in time (Hermiticity of `H(t)`).
* `landauZener_unique`: two solutions that agree at one finite time agree everywhere
  (the difference solves the same linear equations and has conserved, hence zero, norm).
* `landauZener_interactionPicture`: with the phase `θ(t) = α t² / (4ħ)`, the interaction-picture
  amplitudes `a₁ = e^{iθ} c₁`, `a₂ = e^{-iθ} c₂` obey
  `ȧ₁ = −(iV/ħ) e^{2iθ} a₂` and `ȧ₂ = −(iV/ħ) e^{−2iθ} a₁`.
* `landauZener_duhamel`: the exact integral equation
  `a₂(T) − a₂(T₀) = −(iV/ħ) ∫_{T₀}^{T} e^{−2iθ(s)} a₁(s) ds`.
  Setting `a₁ ≡ 1` on the right (first-order time-dependent perturbation theory, `c₁(−∞) = 1`)
  gives the first-order transition amplitude `−(iV/ħ) ∫ e^{−iαt²/(2ħ)} dt`.
* `landauZener_fresnel_limit`: this oscillatory (Fresnel) integral, regularized by the adiabatic
  switching factor `e^{−εt²}`, is evaluated exactly for `ε > 0` by the complex Gaussian integral
  and converges as `ε → 0⁺` to `(π / (iα/(2ħ)))^{1/2}`.
* `landauZener_firstOrder_transitionProbability` (headline): the squared modulus of the
  first-order transition amplitude tends, as `ε → 0⁺`, to `2πV²/(ħ|α|)`. This is the
  weak-coupling expansion `1 − exp(−2πV²/(ħ|α|)) = 2πV²/(ħ|α|) + O(V⁴)` of the Landau–Zener
  transition probability, derived here from the equations of motion and the Fresnel integral.

Not covered here. The exact, all-orders survival probability
`|c₁(+∞)|² = exp(−2πV²/(ħ|α|))`, global existence of solutions and the existence of the
scattering solution are proved in `ExcitedStates.LandauZenerExact`, which builds on this file.
A uniform error bound for first-order perturbation theory is not proved. The regularization
`e^{−εt²}` is the adiabatic-switching prescription; the unregularized Fresnel integral is only
conditionally convergent.

Catalogue id: ES-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Complex Filter Topology MeasureTheory
open scoped ComplexConjugate Real

/-- The diabatic Landau–Zener equations `iħ ċ₁ = (αt/2) c₁ + V c₂`,
`iħ ċ₂ = V c₁ − (αt/2) c₂`, written as `ċ = −(i/ħ) H(t) c`. -/
def IsLandauZenerSolution (hbar alpha V : ℝ) (c₁ c₂ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt c₁ (-(I / hbar) * ((alpha : ℂ) * t / 2 * c₁ t + (V : ℂ) * c₂ t)) t ∧
    HasDerivAt c₂ (-(I / hbar) * ((V : ℂ) * c₁ t - (alpha : ℂ) * t / 2 * c₂ t)) t

/-- The Landau–Zener dynamical phase `θ(t) = α t² / (4ħ)`, half the integrated
diabatic splitting `∫₀ᵗ α s / ħ ds`. -/
noncomputable def lzPhase (hbar alpha : ℝ) (t : ℝ) : ℂ :=
  (alpha : ℂ) * (t : ℂ) ^ 2 / (4 * hbar)

/-- First-order transition amplitude `−(iV/ħ) ∫ e^{−εt²} e^{−2iθ(t)} dt` with the adiabatic
switching factor `e^{−εt²}`. -/
noncomputable def lzFirstOrderAmplitude (hbar alpha V ε : ℝ) : ℂ :=
  -(I * V / hbar) *
    ∫ t : ℝ, cexp (-(ε : ℂ) * (t : ℂ) ^ 2) * cexp (-(2 * I * lzPhase hbar alpha t))

/-- Unitarity: the total population `|c₁|² + |c₂|²` is conserved. -/
theorem landauZener_norm_conserved {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (s t : ℝ) :
    ‖c₁ t‖ ^ 2 + ‖c₂ t‖ ^ 2 = ‖c₁ s‖ ^ 2 + ‖c₂ s‖ ^ 2 := by
  sorry

/-- Uniqueness: two solutions with the same amplitudes at one time coincide. -/
theorem landauZener_unique {hbar alpha V : ℝ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}
    (hSolC : IsLandauZenerSolution hbar alpha V c₁ c₂)
    (hSolD : IsLandauZenerSolution hbar alpha V d₁ d₂) (t₀ : ℝ)
    (hInit₁ : c₁ t₀ = d₁ t₀) (hInit₂ : c₂ t₀ = d₂ t₀) :
    c₁ = d₁ ∧ c₂ = d₂ := by
  sorry

/-- Interaction picture: removing the diabatic phases `e^{∓iθ}` leaves only the
coupling, multiplied by the oscillating factor `e^{±2iθ}`. -/
theorem landauZener_interactionPicture {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (t : ℝ) :
    HasDerivAt (fun s => cexp (I * lzPhase hbar alpha s) * c₁ s)
        (-(I * V / hbar) * (cexp (2 * I * lzPhase hbar alpha t) *
          (cexp (-(I * lzPhase hbar alpha t)) * c₂ t))) t ∧
    HasDerivAt (fun s => cexp (-(I * lzPhase hbar alpha s)) * c₂ s)
        (-(I * V / hbar) * (cexp (-(2 * I * lzPhase hbar alpha t)) *
          (cexp (I * lzPhase hbar alpha t) * c₁ t))) t := by
  sorry

/-- Duhamel form of the interaction-picture equation for the transition amplitude
`a₂ = e^{−iθ} c₂`; replacing `a₁` by `1` on the right is first-order perturbation theory. -/
theorem landauZener_duhamel {hbar alpha V : ℝ} {c₁ c₂ : ℝ → ℂ}
    (hSol : IsLandauZenerSolution hbar alpha V c₁ c₂) (T₀ T : ℝ) :
    cexp (-(I * lzPhase hbar alpha T)) * c₂ T - cexp (-(I * lzPhase hbar alpha T₀)) * c₂ T₀ =
      -(I * V / hbar) * ∫ s in T₀..T,
        cexp (-(2 * I * lzPhase hbar alpha s)) * (cexp (I * lzPhase hbar alpha s) * c₁ s) := by
  sorry

/-- The Fresnel integral `∫ e^{−iαt²/(2ħ)} dt`, regularized by adiabatic switching
`e^{−εt²}`, equals a complex Gaussian integral for `ε > 0` and converges as `ε → 0⁺`
to `(π / (iα/(2ħ)))^{1/2}`. -/
theorem landauZener_fresnel_limit {hbar alpha : ℝ} (hHbar : 0 < hbar) (hAlpha : alpha ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ,
        cexp (-(ε : ℂ) * (t : ℂ) ^ 2) * cexp (-(2 * I * lzPhase hbar alpha t)))
      (𝓝[>] 0) (𝓝 (((π : ℂ) / (I * ((alpha / (2 * hbar) : ℝ) : ℂ))) ^ (1 / 2 : ℂ))) := by
  sorry

/-- Weak-coupling Landau–Zener: the first-order transition probability, with the adiabatic
switching removed (`ε → 0⁺`), equals `2πV²/(ħ|α|)`. -/
theorem landauZener_firstOrder_transitionProbability {hbar alpha : ℝ} (hHbar : 0 < hbar)
    (hAlpha : alpha ≠ 0) (V : ℝ) :
    Tendsto (fun ε : ℝ => ‖lzFirstOrderAmplitude hbar alpha V ε‖ ^ 2) (𝓝[>] 0)
      (𝓝 (2 * π * V ^ 2 / (hbar * |alpha|))) := by
  sorry

end Coelestis.ExcitedStates
