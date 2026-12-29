import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# AM-21 · Steady state and decay modes of the resonantly driven optical Bloch system

A two-level atom in a resonant rotating frame is modeled by the affine optical Bloch
equations with Rabi frequency `Ω`, spontaneous emission rate `Γ > 0`, and no pure
dephasing. The transverse decay rate is `Γ/2`. We use inversion `z = ρee - ρgg`
and the quadrature convention `y' = -Γ y/2 - Ω z`. The stationary equations are
solved by elimination. Expanding the determinant of the homogeneous part gives one
real root and an underdamped conjugate pair. Rationalizing the square root bounds the
difference between the sideband mode frequency and the Rabi frequency.

**Spectrum by quantum regression (AM-21.5–AM-21.7, appended 2026-12-25).** By the quantum
regression theorem the fluctuation correlations `(x, y, z)(τ) = ⟨δσᵢ(τ) δσ₋(0)⟩` obey the
homogeneous resonant Bloch equations for `τ > 0`; this is the hypothesis
`IsResonantBlochCorrelation` (it is the model's input, not derived from an operator master
equation here). From it we prove: the energy `‖x‖² + ‖y‖² + ‖z‖²` decays at least like
`exp (-Γ τ)`; the one-sided Fourier transforms `∫₀^∞ e^{iωτ} (·) dτ` exist and solve the resolvent
system `(s - M)(X, Y, Z) = (x 0, y 0, z 0)` with `s = -iω`; and in the underdamped regime every
such transform of a linear combination of correlations is a sum of three simple poles in `ω`, a
central line of half-width `Γ/2` at `ω = 0` and two sidebands of half-width `3Γ/4` at
`ω = ∓√(Ω² − Γ²/16)`, with residues independent of `ω` (the Mollow triplet structure).

**Incoherent spectrum with explicit weights (AM-21.8–AM-21.10, appended 2026-12-26).** The
starting values `(x, y, z)(0) = ⟨δσᵢ δσ₋⟩` are computed as traces against the steady-state density
matrix `(1 + y σ_y + z σ_z)/2` built from the stationary Bloch vector of AM-21.1. With these values
the transform of `⟨δσ₊(τ) δσ₋(0)⟩ = (x + i y)/2` has the explicit central coefficient
`Ω²/(2(Γ² + 2Ω²))` and conjugate sideband coefficients, which are nonzero for `Ω² > Γ²/16`.

Not covered: the derivation of quantum regression from the Lindblad master equation, the
strong-drive limit of the line weights (heights 1:3:1), detuned driving and pure dephasing.
-/

namespace Coelestis.AMOPhysics

open Matrix

/-- Resonant Bloch equations on the Cartesian vector `(x, y, z)`. -/
def IsResonantBlochSteady (Γ Ω x y z : ℝ) : Prop :=
  -Γ / 2 * x = 0 ∧ -Γ / 2 * y - Ω * z = 0 ∧ Ω * y - Γ * (z + 1) = 0

/-- The radiatively damped resonant Bloch system has one stationary vector. -/
theorem resonant_bloch_steady_iff (Γ Ω x y z : ℝ) (hΓ : 0 < Γ) :
    IsResonantBlochSteady Γ Ω x y z ↔
      x = 0 ∧ y = 2 * Ω * Γ / (Γ ^ 2 + 2 * Ω ^ 2) ∧
        z = -Γ ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) := by
  sorry

/-- The homogeneous Bloch generator, acting on complexified deviations from steady state. -/
noncomputable def resonantBlochGenerator (Γ Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-(Γ : ℂ) / 2, 0, 0;
    0, -(Γ : ℂ) / 2, -(Ω : ℂ);
    0, (Ω : ℂ), -(Γ : ℂ)]

/-- In the underdamped regime the characteristic roots are the central decay mode and
a conjugate pair with decay rate `3Γ/4` and angular frequency `√(Ω² − Γ²/16)`. -/
theorem resonant_bloch_modes (Γ Ω : ℝ) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) (s : ℂ) :
    (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - resonantBlochGenerator Γ Ω).det = 0 ↔
      s = -(Γ : ℂ) / 2 ∨
      s = -(3 * (Γ : ℂ) / 4) + (Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℂ) * Complex.I ∨
      s = -(3 * (Γ : ℂ) / 4) - (Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℂ) * Complex.I := by
  sorry

/-- For positive Rabi frequency in the underdamped regime, the Rabi frequency
overestimates the sideband mode frequency by at most `Γ²/(16 Ω)`. -/
theorem resonant_bloch_sideband_shift (Γ Ω : ℝ) (hΩ : 0 < Ω) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) :
    0 ≤ Ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) ∧
    Ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) ≤ Γ ^ 2 / (16 * Ω) := by
  sorry

-- ==== appended: R-LEDGER-E (Claude Opus 5.5 medium, 2026-12-25) ====

section QuantumRegression

open MeasureTheory Set Filter Topology Complex

/-- Quantum-regression hypothesis for the resonant Bloch model: the correlation vector
`(x, y, z)(τ)` obeys the homogeneous resonant Bloch equations for `τ > 0` and is
continuous at `τ = 0` from the right. -/
def IsResonantBlochCorrelation (Γ Ω : ℝ) (x y z : ℝ → ℂ) : Prop :=
  ContinuousWithinAt x (Ici 0) 0 ∧ ContinuousWithinAt y (Ici 0) 0 ∧
    ContinuousWithinAt z (Ici 0) 0 ∧
    ∀ t, 0 < t → HasDerivAt x (-(Γ : ℂ) / 2 * x t) t ∧
      HasDerivAt y (-(Γ : ℂ) / 2 * y t - Ω * z t) t ∧
      HasDerivAt z (Ω * y t - Γ * z t) t

/-- Energy decay of the regression solution: `‖x‖² + ‖y‖² + ‖z‖²` decays at least like
`exp (-Γ τ)`. -/
theorem resonantBlochCorrelation_energy_le {Γ Ω : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (h : IsResonantBlochCorrelation Γ Ω x y z) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ^ 2 + ‖y t‖ ^ 2 + ‖z t‖ ^ 2 ≤
      (‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 + ‖z 0‖ ^ 2) * Real.exp (-Γ * t) := by
  sorry

/-- **Resolvent form.** The one-sided Fourier transforms `X, Y, Z` of the regression correlations
solve `(s - M) (X, Y, Z) = (x 0, y 0, z 0)` with `s = -iω` and `M` the resonant Bloch generator. -/
theorem resonantBlochCorrelation_resolvent {Γ Ω : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (h : IsResonantBlochCorrelation Γ Ω x y z) (ω : ℝ) :
    let X := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * x t
    let Y := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * y t
    let Z := ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * z t
    ((Γ : ℂ) / 2 - ω * I) * X = x 0 ∧
      ((Γ : ℂ) / 2 - ω * I) * Y + Ω * Z = y 0 ∧
      -(Ω : ℂ) * Y + ((Γ : ℂ) - ω * I) * Z = z 0 := by
  sorry

/-- **Mollow triplet structure.** In the underdamped regime every one-sided Fourier transform of a
linear combination of the regression correlations is a sum of three simple poles in `ω`: a
central line `A₀ / (Γ/2 - iω)` of half-width `Γ/2` and two sidebands at `ω = ∓μ`,
`μ = √(Ω² - Γ²/16)`, of half-width `3Γ/4`. The residues do not depend on `ω`. -/
theorem resonantBlochCorrelation_triplet {Γ Ω : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) (h : IsResonantBlochCorrelation Γ Ω x y z) (a b c : ℂ) :
    ∃ A₀ Ap Am : ℂ, ∀ ω : ℝ,
      ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * (a * x t + b * y t + c * z t) =
        A₀ / ((Γ : ℂ) / 2 - ω * I) +
        Ap / (3 * (Γ : ℂ) / 4 - (ω + Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℝ) * I) +
        Am / (3 * (Γ : ℂ) / 4 - (ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℝ) * I) := by
  sorry

end QuantumRegression

-- ==== appended: R-AM21 (Claude Opus 5.5 medium, 2026-12-26) ====

section IncoherentSpectrum

open MeasureTheory Set Complex

/-- Pauli matrix `σₓ` in the basis `(e, g)` (index 0 is the excited state). -/
noncomputable def mollowSigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ_y = -i (σ₊ - σ₋)` in the basis `(e, g)`. -/
noncomputable def mollowSigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Pauli matrix `σ_z = |e⟩⟨e| - |g⟩⟨g|`. -/
noncomputable def mollowSigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Lowering operator `σ₋ = |g⟩⟨e|`. -/
noncomputable def mollowSigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Density matrix `(1 + x σₓ + y σ_y + z σ_z) / 2` with Bloch vector `(x, y, z)`. -/
noncomputable def blochDensity (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (x : ℂ) • mollowSigmaX + (y : ℂ) • mollowSigmaY + (z : ℂ) • mollowSigmaZ)

/-- Equal-time fluctuation correlation `⟨δA δσ₋⟩ = tr (ρ A σ₋) - tr (ρ A) tr (ρ σ₋)`. -/
noncomputable def blochFluctuation (x y z : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (blochDensity x y z * A * mollowSigmaMinus).trace -
    (blochDensity x y z * A).trace * (blochDensity x y z * mollowSigmaMinus).trace

/-- Central-line coefficient `Ω² / (2 (Γ² + 2Ω²))` of the incoherent spectrum. -/
noncomputable def mollowCentralCoeff (Γ Ω : ℝ) : ℝ := Ω ^ 2 / (2 * (Γ ^ 2 + 2 * Ω ^ 2))

/-- Real part `Ω² (2Ω² - Γ²) / (4 (Γ² + 2Ω²)²)` of the sideband coefficients. -/
noncomputable def mollowSidebandRe (Γ Ω : ℝ) : ℝ :=
  Ω ^ 2 * (2 * Ω ^ 2 - Γ ^ 2) / (4 * (Γ ^ 2 + 2 * Ω ^ 2) ^ 2)

/-- Imaginary part `Ω² Γ (10Ω² - Γ²) / (16 (Γ² + 2Ω²)² μ)` of the sideband coefficients,
`μ = √(Ω² - Γ²/16)`. -/
noncomputable def mollowSidebandIm (Γ Ω : ℝ) : ℝ :=
  Ω ^ 2 * Γ * (10 * Ω ^ 2 - Γ ^ 2) /
    (16 * (Γ ^ 2 + 2 * Ω ^ 2) ^ 2 * Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2))

/-- **Initial correlations from the steady state.** For the stationary Bloch vector of
AM-21.1, the equal-time fluctuation correlations `⟨δσᵢ δσ₋⟩` are
`Ω²/D`, `-i Ω² (2Ω² - Γ²)/D²` and `2 i Ω³ Γ / D²`, with `D = Γ² + 2Ω²`. -/
theorem mollow_initial_correlations {Γ Ω xs ys zs : ℝ} (hΓ : 0 < Γ)
    (hs : IsResonantBlochSteady Γ Ω xs ys zs) :
    blochFluctuation xs ys zs mollowSigmaX = ((Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) : ℝ) : ℂ) ∧
    blochFluctuation xs ys zs mollowSigmaY =
      -I * ((Ω ^ 2 * (2 * Ω ^ 2 - Γ ^ 2) / (Γ ^ 2 + 2 * Ω ^ 2) ^ 2 : ℝ) : ℂ) ∧
    blochFluctuation xs ys zs mollowSigmaZ =
      I * ((2 * Ω ^ 3 * Γ / (Γ ^ 2 + 2 * Ω ^ 2) ^ 2 : ℝ) : ℂ) := by
  sorry

/-- **Incoherent Mollow spectrum with explicit coefficients.** If the regression correlations
start at the steady-state fluctuation values, the one-sided transform of
`⟨δσ₊(τ) δσ₋(0)⟩ = (x + i y) / 2` is the central line `A₀ / (Γ/2 - iω)` with `A₀ = Ω²/(2D)` plus
two sidebands with conjugate coefficients `R ∓ i J` (`mollowSidebandRe`, `mollowSidebandIm`). -/
theorem mollow_incoherent_spectrum {Γ Ω xs ys zs : ℝ} {x y z : ℝ → ℂ} (hΓ : 0 < Γ)
    (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) (h : IsResonantBlochCorrelation Γ Ω x y z)
    (hs : IsResonantBlochSteady Γ Ω xs ys zs)
    (hx0 : x 0 = blochFluctuation xs ys zs mollowSigmaX)
    (hy0 : y 0 = blochFluctuation xs ys zs mollowSigmaY)
    (hz0 : z 0 = blochFluctuation xs ys zs mollowSigmaZ) (ω : ℝ) :
    ∫ t in Ioi (0:ℝ), cexp (ω * I * t) * ((x t + I * y t) / 2) =
      (mollowCentralCoeff Γ Ω : ℂ) / ((Γ : ℂ) / 2 - ω * I) +
      ((mollowSidebandRe Γ Ω : ℂ) - I * mollowSidebandIm Γ Ω) /
        (3 * (Γ : ℂ) / 4 - (ω + Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℝ) * I) +
      ((mollowSidebandRe Γ Ω : ℂ) + I * mollowSidebandIm Γ Ω) /
        (3 * (Γ : ℂ) / 4 - (ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℝ) * I) := by
  sorry

/-- **Nonzero sidebands.** In the underdamped (strong-drive) regime `Ω² > Γ²/16` the central
coefficient is positive and both sideband coefficients `R ∓ i J` are nonzero. -/
theorem mollow_sideband_coeff_ne_zero {Γ Ω : ℝ} (hΓ : 0 < Γ) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) :
    0 < mollowCentralCoeff Γ Ω ∧
      ((mollowSidebandRe Γ Ω : ℂ) - I * mollowSidebandIm Γ Ω) ≠ 0 ∧
      ((mollowSidebandRe Γ Ω : ℂ) + I * mollowSidebandIm Γ Ω) ≠ 0 := by
  sorry

end IncoherentSpectrum

end Coelestis.AMOPhysics
