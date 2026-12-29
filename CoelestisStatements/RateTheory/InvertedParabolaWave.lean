import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import CoelestisStatements.RateTheory.WignerBell

/-!
# RT-12 · The inverted-parabola transmission law from scattering, and Bell's factor

Derives the transmission probability of the ideal inverted parabolic barrier from the
Schrödinger equation, and with it Bell's tunnelling factor and Wigner's correction without the
`hTransmission` hypothesis of `Coelestis.RateTheory.WignerBell`.

Setting. The full inverted parabola `V(x) = -m ω² x²/2` on the whole line, `m, ħ, ω > 0`, energy
`E ∈ ℝ` measured from the barrier top. In `ξ = x/ℓ`, `ℓ = √(ħ/(2mω))`, the equation
`-(ħ²/2m) ψ'' + V ψ = E ψ` becomes `ψ'' + (ξ²/4 + ε) ψ = 0` with `ε = E/(ħω)`
(`invertedParabolaWave_schrodinger`).

Definition of the transmission probability (`IsIHOScattering`, `ihoTransmission`). With the
phase `θ(ξ) = ξ²/4 + ε log|ξ|`, a scattering solution with amplitudes `τ, ρ` is a solution
with `√|ξ| ψ(ξ) - (e^{-iθ} + ρ e^{iθ}) → 0` as `ξ → -∞` (unit incident wave moving right,
reflected wave moving left) and `√|ξ| ψ(ξ) - τ e^{iθ} → 0` as `ξ → +∞` (transmitted wave). The
waves `|ξ|^{-1/2} e^{±iθ}` carry equal asymptotic current, so `T = |τ|²` is the ratio of
transmitted to incident current. The scattering solution exists and is unique
(`isIHOScattering_existsUnique`), and `T(ε) = 1/(1 + e^{-2πε})` (`ihoTransmission_eq`).
The physical `invertedParabolaTransmission ħ ω E` is `ihoTransmission (E/(ħω))`.

Results: `thermalTunnellingCorrection_invertedParabola` (Bell's `x/sin x` above crossover) and
`thermalTunnellingCorrection_invertedParabola_sub_wigner_bounds` (Wigner's term with the
quartic remainder), both for the derived transmission.

Proof sketch.
1. Exact solution: with `κ = (1-i)/√2` (`κ² = -i`) and `β = -1/2 - iε`,
   `ψ(ξ) = e^{iξ²/4} ∫_0^∞ t^β e^{-κξt - t²/2} dt` (parabolic-cylinder function, DLMF 12.5.1);
   differentiation under the integral and an integration by parts give the equation.
2. `ξ → +∞`: rescaling `t = s/ξ` and dominated convergence give
   `√ξ ψ(ξ) - C e^{iθ(ξ)} → 0`, `C = ∫_0^∞ s^β e^{-κs} ds`.
3. `ξ → -∞`: `ψ(-ξ)` and `ψ̄(ξ)` solve the same equation; uniqueness for the initial-value
   problem gives `ψ(-ξ) = A ψ(ξ) + B ψ̄(ξ)` with `A, B` from `a = ψ(0)`, `b = ψ'(0)`.
4. `a, b` are Mellin integrals `2^{p} Γ(p)/2`; Euler's reflection formula gives
   `b = c ((cosh u - sinh u) - (cosh u + sinh u) i) a`, `u = πε/2`, `c ∈ ℝ \ {0}`, hence
   `|B|² = 1 + e^{-2πε}`. The constant current `Im(ψ̄ψ')` tends to `|C|²/2`, so `C ≠ 0`.
5. Asymptotic independence of `e^{±iθ}` (intermediate value theorem) fixes `τ = C/(B C̄)`
   for every scattering solution, so `T = 1/|B|²`.

Not covered: truncated or anharmonic barriers and Wigner's `ħ²` correction for a general smooth
barrier. Catalogue id: RT-12.
-/

namespace Coelestis.RateTheory

open MeasureTheory Set Filter Topology Complex

/-- The rotation `κ = e^{-iπ/4} = (1 - i)/√2`; it satisfies `κ² = -i`. -/
noncomputable def ihoRotation : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) * (1 - I)

/-- The power `β = -1/2 - i ε` in the Laplace integral, for dimensionless energy `ε`. -/
noncomputable def ihoExponent (ε : ℝ) : ℂ := -(1 / 2 : ℂ) - ε * I

/-- The Laplace-type integral `∫_0^∞ t^β e^{-κ ξ t - t²/2} dt`. -/
noncomputable def ihoLaplace (β : ℂ) (ξ : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ β * cexp (-(ihoRotation * ξ * t) - (t : ℂ) ^ 2 / 2)

/-- The dimensionless inverted-parabola wave function `e^{i ξ²/4} ∫_0^∞ t^β e^{-κ ξ t - t²/2} dt`,
a solution of `ψ'' + (ξ²/4 + ε) ψ = 0`. -/
noncomputable def ihoWave (ε ξ : ℝ) : ℂ :=
  cexp (I * (ξ : ℂ) ^ 2 / 4) * ihoLaplace (ihoExponent ε) ξ

/-- The inverted-parabola wave function in physical units: `ψ(x) = ihoWave (E/(ħω)) (x/ℓ)` with
`ℓ = √(ħ / (2 m ω))`. -/
noncomputable def invertedParabolaWave (m hbar ω E x : ℝ) : ℂ :=
  ihoWave (E / (hbar * ω)) (x / Real.sqrt (hbar / (2 * m * ω)))

/-- The derivative of the dimensionless wave function. -/
noncomputable def ihoWaveDeriv (ε ξ : ℝ) : ℂ :=
  cexp (I * (ξ : ℂ) ^ 2 / 4) * (I * ξ / 2 * ihoLaplace (ihoExponent ε) ξ -
    ihoRotation * ihoLaplace (ihoExponent ε + 1) ξ)

/-- The phase `θ(ξ) = ξ²/4 + ε log|ξ|` of the asymptotic waves `|ξ|^{-1/2} e^{±iθ(ξ)}` of the
dimensionless inverted parabola (energy `ε`). -/
noncomputable def ihoPhase (ε ξ : ℝ) : ℝ := ξ ^ 2 / 4 + ε * Real.log |ξ|

/-- The coefficient `∫_0^∞ s^β e^{-κ s} ds`, `β = -1/2 - iε`, of the transmitted wave of `ihoWave`. -/
noncomputable def ihoTransmittedCoeff (ε : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ ihoExponent ε * cexp (-(ihoRotation * s))

/-- **The scattering problem.** `ψ` is a scattering solution of the dimensionless inverted
parabola `ψ'' + (ξ²/4 + ε) ψ = 0` with transmitted amplitude `τ` and reflected amplitude `ρ`:
it is twice differentiable and solves the equation; as `ξ → -∞`,
`√|ξ| ψ(ξ) - (e^{-iθ(ξ)} + ρ e^{iθ(ξ)}) → 0` (unit incident wave moving right and reflected
wave moving left); as `ξ → +∞`, `√|ξ| ψ(ξ) - τ e^{iθ(ξ)} → 0` (transmitted wave moving right),
with `θ(ξ) = ξ²/4 + ε log|ξ|`. The three waves `|ξ|^{-1/2} e^{±iθ}` carry the same
asymptotic probability current, so `|τ|²` is the ratio of transmitted to incident current. -/
def IsIHOScattering (ε : ℝ) (ψ : ℝ → ℂ) (τ ρ : ℂ) : Prop :=
  (∃ ψ' : ℝ → ℂ, ∀ ξ : ℝ, HasDerivAt ψ (ψ' ξ) ξ ∧
      HasDerivAt ψ' (-((ξ : ℂ) ^ 2 / 4 + ε) * ψ ξ) ξ) ∧
    Tendsto (fun ξ : ℝ => ((Real.sqrt |ξ| : ℝ) : ℂ) * ψ ξ -
      (cexp (-(I * (ihoPhase ε ξ : ℂ))) + ρ * cexp (I * (ihoPhase ε ξ : ℂ)))) atBot (𝓝 0) ∧
    Tendsto (fun ξ : ℝ => ((Real.sqrt |ξ| : ℝ) : ℂ) * ψ ξ -
      τ * cexp (I * (ihoPhase ε ξ : ℂ))) atTop (𝓝 0)

/-- The transmission probability `|τ|²` of the dimensionless inverted parabola at energy `ε`,
where `τ` is the transmitted amplitude of a scattering solution (`IsIHOScattering`). The
amplitude exists and is unique (`isIHOScattering_existsUnique`), so the choice is immaterial. -/
noncomputable def ihoTransmission (ε : ℝ) : ℝ :=
  ‖Classical.epsilon (fun τ : ℂ => ∃ ψ : ℝ → ℂ, ∃ ρ : ℂ, IsIHOScattering ε ψ τ ρ)‖ ^ 2

/-- The transmission probability of the inverted parabolic barrier
`V(x) = -m ω² x² / 2` at energy `E` (measured from the barrier top). In the variable
`ξ = x/ℓ`, `ℓ = √(ħ/(2mω))`, the Schrödinger equation `-(ħ²/2m) ψ'' + V ψ = E ψ` is
`ψ'' + (ξ²/4 + ε) ψ = 0` with `ε = E/(ħω)` (the chain rule of
`invertedParabolaWave_schrodinger`); the transmission probability is a ratio of currents and
does not depend on `m` or on the unit of length. -/
noncomputable def invertedParabolaTransmission (hbar ω E : ℝ) : ℝ :=
  ihoTransmission (E / (hbar * ω))

/-- `|Γ(1/2 + i y)|² = π / cosh(π y)`, from Euler's reflection formula. -/
theorem norm_Gamma_half_add_mul_I_sq (y : ℝ) :
    ‖Complex.Gamma (1 / 2 + y * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  sorry

/-- `ihoWaveDeriv` is the derivative of `ihoWave`. -/
theorem ihoWave_hasDerivAt (ε ξ : ℝ) : HasDerivAt (ihoWave ε) (ihoWaveDeriv ε ξ) ξ := by
  sorry

/-- The dimensionless inverted-parabola equation `ψ'' = -(ξ²/4 + ε) ψ`. -/
theorem ihoWaveDeriv_hasDerivAt (ε ξ : ℝ) :
    HasDerivAt (ihoWaveDeriv ε) (-((ξ : ℂ) ^ 2 / 4 + ε) * ihoWave ε ξ) ξ := by
  sorry

/-- The wave function does not vanish at the barrier top, so it is a nontrivial solution. -/
theorem ihoWave_zero_ne_zero (ε : ℝ) : ihoWave ε 0 ≠ 0 := by
  sorry

/-- **Exact inverted-parabola wave function.** For `m, ħ, ω > 0` and every real energy `E`, the
function `invertedParabolaWave m ħ ω E` is twice differentiable on `ℝ` and solves
`-(ħ²/2m) ψ'' - (m ω² x²/2) ψ = E ψ`. -/
theorem invertedParabolaWave_schrodinger {m hbar ω E : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hω : 0 < ω) :
    ∃ ψ' ψ'' : ℝ → ℂ, ∀ x : ℝ,
      HasDerivAt (invertedParabolaWave m hbar ω E) (ψ' x) x ∧ HasDerivAt ψ' (ψ'' x) x ∧
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' x -
          ((m * ω ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) * invertedParabolaWave m hbar ω E x =
        (E : ℂ) * invertedParabolaWave m hbar ω E x := by
  sorry

/-- **Transmitted wave.** As `ξ → +∞`, `√ξ · ψ(ξ) - C e^{iθ(ξ)} → 0`, with
`C = ihoTransmittedCoeff ε`: `ihoWave` is purely outgoing to the right. -/
theorem ihoWave_tendsto_atTop (ε : ℝ) :
    Tendsto (fun ξ : ℝ => ((Real.sqrt ξ : ℝ) : ℂ) * ihoWave ε ξ -
      ihoTransmittedCoeff ε * cexp (I * (ihoPhase ε ξ : ℂ))) atTop (𝓝 0) := by
  sorry

/-- **Existence and uniqueness of the scattering solution.** For every energy `ε` there is a
scattering solution, and any two have the same transmitted and reflected amplitudes and agree. -/
theorem isIHOScattering_existsUnique (ε : ℝ) :
    (∃ ψ : ℝ → ℂ, ∃ τ ρ : ℂ, IsIHOScattering ε ψ τ ρ) ∧
      ∀ ψ₁ ψ₂ : ℝ → ℂ, ∀ τ₁ τ₂ ρ₁ ρ₂ : ℂ, IsIHOScattering ε ψ₁ τ₁ ρ₁ →
        IsIHOScattering ε ψ₂ τ₂ ρ₂ → τ₁ = τ₂ ∧ ρ₁ = ρ₂ ∧ ψ₁ = ψ₂ := by
  sorry

/-- **The inverted-parabola transmission law (Kemble).** The transmission probability of the
dimensionless inverted parabola is logistic: `T(ε) = 1 / (1 + e^{-2πε})`. -/
theorem ihoTransmission_eq (ε : ℝ) :
    ihoTransmission ε = 1 / (1 + Real.exp (-(2 * Real.pi * ε))) := by
  sorry

/-- The inverted-parabola transmission law in physical units:
`T(E) = 1 / (1 + e^{-2π E/(ħ ω)})`. -/
theorem invertedParabolaTransmission_eq (hbar ω E : ℝ) :
    invertedParabolaTransmission hbar ω E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ω)))) := by
  sorry

/-- **Bell's factor from the derived transmission.** Above the crossover temperature, the
thermally averaged transmission of the inverted parabolic barrier, with the transmission
probability defined by the scattering problem, equals `x / sin x`, `x = β ħ ω_b / 2`. -/
theorem thermalTunnellingCorrection_invertedParabola {β hbar ωBarrier : ℝ} (hβ : 0 < β)
    (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hCrossover : β * hbar * ωBarrier < 2 * Real.pi) :
    thermalTunnellingCorrection β (invertedParabolaTransmission hbar ωBarrier) =
      bellParabolicFactor (β * hbar * ωBarrier / 2) := by
  sorry

/-- **Wigner's term for the derived transmission.** For `β ħ ω_b ≤ 2` the thermal correction of
the inverted parabolic barrier exceeds `1 + (β ħ ω_b)²/24` by a positive amount at most `x⁴/30`. -/
theorem thermalTunnellingCorrection_invertedParabola_sub_wigner_bounds {β hbar ωBarrier : ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hHighTemperature : β * hbar * ωBarrier ≤ 2) :
    0 < thermalTunnellingCorrection β (invertedParabolaTransmission hbar ωBarrier) -
        wignerParabolicFactor (β * hbar * ωBarrier / 2) ∧
      thermalTunnellingCorrection β (invertedParabolaTransmission hbar ωBarrier) -
          wignerParabolicFactor (β * hbar * ωBarrier / 2) ≤
        (β * hbar * ωBarrier / 2) ^ 4 / 30 := by
  sorry

/-- The physical wave function is nontrivial: it does not vanish at the barrier top. -/
theorem invertedParabolaWave_zero_ne_zero (m hbar ω E : ℝ) :
    invertedParabolaWave m hbar ω E 0 ≠ 0 := by
  sorry

end Coelestis.RateTheory
