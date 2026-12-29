import CoelestisStatements.Spectroscopy.FermiGoldenRule
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# SP-13 · Quantum dipole line shape for a finite-dimensional system (statement)

**Theory.** In linear response the absorption line shape is the Fourier transform of the thermal
dipole autocorrelation `C(t) = Tr(ρ μ(t) μ)`, with `ρ = e^{-βH}/Z` and the Heisenberg dipole
`μ(t) = e^{iHt} μ e^{-iHt}` (ħ = 1). For a finite-dimensional system the spectrum is a finite set
of delta lines at the Bohr frequencies, the weak-drive (first-order, rotating-wave) absorption
rate is the spectral weight of `C` (Fermi's golden rule), and the line weights obey detailed
balance `S(-ω) = e^{-βω} S(ω)` (the KMS condition).

**Setting and assumptions.** `n` is a finite index type; `H` is given with a unitary
diagonalization `H = U diag(E) Uᴴ` (every Hermitian matrix has one, Mathlib's
`Matrix.IsHermitian.spectral_theorem`); `μ` is Hermitian; `β` is any real number. The matrix
exponential is Mathlib's `NormedSpace.exp`. The drive is the rotating-wave absorption term
`V(s) = F e^{-iωs} μ`, treated to first order in the Dyson series; the operator `K(T)` is that
first-order term, and the transition probability is `Tr(ρ K(T)ᴴ K(T))`.

**Which version.** Spectrum: a finite measure `S` (SP-13.16), whose atoms are the line weights
(`dipoleSpectralMeasure_singleton`); the Fourier transform of `C` at `ω` in the almost-periodic sense (long-time average,
SP-13.17). Golden rule: the rate per unit time averaged against a probe profile `φ` of the drive
frequency (SP-13.20). The unaveraged rate at an exactly resonant discrete line grows like `T`
and has no finite limit, so a window (or broadening) is necessary. Detailed balance: `dipoleLineWeight_kms`/SP-13.18.

**Not covered.** Infinite-dimensional or continuous-spectrum Hamiltonians, the derivation of the
first-order Dyson term from the Schrödinger equation (SP-05.1 does this for bounded operators),
non-rotating-wave terms, saturation, and the time-domain KMS identity `C(t - iβ) = C(-t)`.

**Proof sketch (in the proof file).** Conjugating by `U` turns every exponential into a diagonal matrix
(`Matrix.exp_conj`, `Matrix.exp_diagonal`); the trace then expands into the Bohr sum, and
`M_ba = conj M_ab` gives `|M_ab|²`. Integrating the Bohr sum against Diracs gives the measure;
uniqueness is `Measure.ext_of_charFun`. Each phase integral `∫₀ᵀ e^{iΔt} dt` is `T` at `Δ = 0` and
bounded by `2/|Δ|` otherwise. Detailed balance reindexes `(a,b) ↦ (b,a)` and uses
`p_b = e^{-β(E_b - E_a)} p_a`. The golden rule reduces each line to SP-05.6
(`tendsto_transitionRate_frequency`) after the substitution `ω ↦ (E_b - E_a) - ω`.

Catalogue id SP-13 (propositions SP-13.15–SP-13.20).
-/

set_option autoImplicit false

open MeasureTheory Filter Matrix
open scoped Topology ComplexConjugate

namespace Coelestis.Spectroscopy

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def heisenbergDipole (H μ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * μ *
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

noncomputable def gibbsState (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (trace (NormedSpace.exp ((-(β : ℂ)) • H)))⁻¹ • NormedSpace.exp ((-(β : ℂ)) • H)

noncomputable def thermalDipoleCorrelation (β : ℝ) (H μ : Matrix n n ℂ) (t : ℝ) : ℂ :=
  trace (gibbsState β H * heisenbergDipole H μ t * μ)

noncomputable def boltzmannWeight (β : ℝ) (E : n → ℝ) (a : n) : ℝ :=
  Real.exp (-β * E a) / ∑ c, Real.exp (-β * E c)

noncomputable def dipoleLineWeight (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (ω : ℝ) : ℝ :=
  ∑ a, ∑ b, if E b - E a = ω then boltzmannWeight β E a * ‖M a b‖ ^ 2 else 0

noncomputable def dipoleSpectralMeasure (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) : Measure ℝ :=
  ∑ a, ∑ b, (boltzmannWeight β E a * ‖M a b‖ ^ 2).toNNReal • Measure.dirac (E b - E a)

/-- First-order Dyson operator for the rotating-wave drive `V(s) = F e^{-iωs} μ`:
`K(T) = -i F ∫₀ᵀ e^{-iωs} μ(s) ds` (ħ = 1), defined entrywise. -/
noncomputable def firstOrderDysonOperator (H μ : Matrix n n ℂ) (F : ℂ) (ω T : ℝ) :
    Matrix n n ℂ :=
  Matrix.of fun i j => -Complex.I * F *
    ∫ s in (0 : ℝ)..T, Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j

/-- Thermally averaged first-order transition probability `Tr(ρ K(T)ᴴ K(T))`. -/
noncomputable def thermalAbsorptionProbability (β : ℝ) (H μ : Matrix n n ℂ) (F : ℂ)
    (ω T : ℝ) : ℝ :=
  (trace (gibbsState β H * (firstOrderDysonOperator H μ F ω T)ᴴ *
    firstOrderDysonOperator H μ F ω T)).re

section
variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)
include hU hH

/-- **SP-13.15 · Thermal dipole correlation as a sum of Bohr lines.** For `H = U diag(E) Uᴴ`
with `U` unitary and a Hermitian dipole `μ`, write `M = Uᴴ μ U` (dipole in the energy basis) and
`p_a = e^{-βE_a}/Z`. Then `C(t) = Tr(ρ μ(t) μ) = Σ_{a,b} p_a |M_ab|² e^{-i(E_b - E_a)t}`. -/
theorem thermalDipoleCorrelation_eq_sum (hμ : μ.IsHermitian) (t : ℝ) :
    thermalDipoleCorrelation β H μ t =
      ∑ a, ∑ b, ((boltzmannWeight β E a * ‖(Uᴴ * μ * U) a b‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((t : ℂ) * ((E b - E a : ℝ) : ℂ) * Complex.I)) := by
  sorry

end

omit [DecidableEq n] in
/-- **Line weights.** The atom of `S` at a frequency `ω` is the line weight
`Σ_{a,b : E_b - E_a = ω} p_a |M_ab|²`. -/
theorem dipoleSpectralMeasure_singleton (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (ω : ℝ) :
    dipoleSpectralMeasure β E M {ω} = ENNReal.ofReal (dipoleLineWeight β E M ω) := by
  sorry

omit [DecidableEq n] in
/-- **Detailed balance (KMS) for the line weights.** For a Hermitian `M`, the weight
at `-ω` is `e^{-βω}` times the weight at `ω`. -/
theorem dipoleLineWeight_kms (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (ω : ℝ) :
    dipoleLineWeight β E M (-ω) = Real.exp (-β * ω) * dipoleLineWeight β E M ω := by
  sorry

omit [DecidableEq n] in
/-- **SP-13.18 · Detailed balance (KMS) for the spectral measure.**
`S{-ω} = e^{-βω} S{ω}` for every real `ω`. -/
theorem dipoleSpectralMeasure_kms (β : ℝ) (E : n → ℝ) (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (ω : ℝ) :
    dipoleSpectralMeasure β E M {-ω} =
      ENNReal.ofReal (Real.exp (-β * ω)) * dipoleSpectralMeasure β E M {ω} := by
  sorry

section
variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)
include hU hH

/-- **SP-13.16 · The spectrum of `C` is a finite sum of delta lines, and it is unique.**
`C(t) = ∫ e^{-itν} dS(ν)` with `S = Σ_{a,b} p_a |M_ab|² δ_{E_b - E_a}`, and any finite measure
with the same representation of `C` equals `S` (so `S` does not depend on the diagonalization). -/
theorem thermalDipoleCorrelation_spectralMeasure (hμ : μ.IsHermitian) :
    (∀ t : ℝ, thermalDipoleCorrelation β H μ t =
      ∫ ν, Complex.exp (-((t : ℂ) * (ν : ℂ) * Complex.I))
        ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U))) ∧
    ∀ S : Measure ℝ, IsFiniteMeasure S →
      (∀ t : ℝ, thermalDipoleCorrelation β H μ t =
        ∫ ν, Complex.exp (-((t : ℂ) * (ν : ℂ) * Complex.I)) ∂S) →
      S = dipoleSpectralMeasure β E (Uᴴ * μ * U) := by
  sorry

/-- **SP-13.17 · The Fourier transform of `C` at `ω`, as a long-time average.**
`T⁻¹ ∫₀ᵀ e^{iωt} C(t) dt → Σ_{a,b : E_b - E_a = ω} p_a |M_ab|²` as `T → ∞`, for every real `ω`. -/
theorem thermalDipoleCorrelation_windowAverage (hμ : μ.IsHermitian) (ω : ℝ) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..T, Complex.exp ((ω : ℂ) * t * Complex.I) * thermalDipoleCorrelation β H μ t)
      atTop (𝓝 (dipoleLineWeight β E (Uᴴ * μ * U) ω : ℂ)) := by
  sorry

end

section
variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)
include hU hH

/-- **SP-13.19 · First-order Dyson transition probability in the energy basis.** With
`K(T) = -iF ∫₀ᵀ e^{-iωs} μ(s) ds`, `Tr(ρ K(T)ᴴ K(T)) = Σ_{a,b} p_a |c_{b←a}(T)|²`, where
`c_{b←a}` is SP-05's first-order amplitude for the matrix element `F M_ba` and detuning
`E_b - E_a - ω` (ħ = 1). -/
theorem thermalAbsorptionProbability_eq_sum (F : ℂ) (ω T : ℝ) :
    thermalAbsorptionProbability β H μ F ω T =
      ∑ a, ∑ b, boltzmannWeight β E a *
        ‖firstOrderAmplitude 1 (F * (Uᴴ * μ * U) b a) (E b - E a - ω) T‖ ^ 2 := by
  sorry

/-- **SP-13.20 · Golden-rule identification of the absorption rate with the spectrum of `C`.**
For a nonnegative, integrable, continuous probe profile `φ` of the drive frequency,
`T⁻¹ ∫ φ(ω) P(ω,T) dω → 2π |F|² ∫ φ dS` as `T → ∞`. The weak-drive absorption rate, averaged
over the probe window, therefore converges to `2π|F|²` times the spectral weight of `C` in that
window. -/
theorem thermalAbsorption_goldenRule (hμ : μ.IsHermitian) (F : ℂ) (φ : ℝ → ℝ)
    (hφ : Integrable φ) (hφc : Continuous φ) (hφ0 : ∀ ω, 0 ≤ φ ω) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ ω, φ ω * thermalAbsorptionProbability β H μ F ω T)
      atTop (𝓝 (2 * Real.pi * ‖F‖ ^ 2 *
        ∫ ν, φ ν ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U)))) := by
  sorry

end

end Coelestis.Spectroscopy
