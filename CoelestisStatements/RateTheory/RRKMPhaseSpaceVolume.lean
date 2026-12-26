import CoelestisStatements.RateTheory.RRKMFluxDerivation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# RT-07 · Classical harmonic state counts as phase-space volumes

**What changes against RT-07.** `RateTheory.RRKM` takes the classical harmonic sum of states
`N(E) = Eⁿ/(n! Π hνᵢ)` as a formula, and `RateTheory.RRKMFluxDerivation` derives the RRKM rate
from the microcanonical transition-state flux for a given count. Here the classical count is
derived: it is the phase-space volume of the region of energy at most `E`, in units of `hⁿ`.

**Setting.** `n` independent classical harmonic oscillators with masses `μᵢ > 0` and
frequencies `νᵢ > 0` (angular frequencies `2πνᵢ`). The phase space is
`(Fin n → ℝ) × (Fin n → ℝ)` (positions `q`, momenta `p`) with Lebesgue measure, and the
Hamiltonian is `H(q, p) = Σ (pᵢ²/(2μᵢ) + μᵢ(2πνᵢ)² qᵢ²/2)` (`harmonicHamiltonian`). The
classical sum of states is the phase-space volume of `{H ≤ E}` divided by `hⁿ`, one state per
cell of volume `hⁿ` (`phaseSpaceSumStates`); `h > 0` is Planck's constant.

**Results.**
* `harmonic_phaseVolume`: for `E ≥ 0`, `vol{H ≤ E} = Eⁿ/(n! Π νᵢ)`.
* `phaseSpaceSumStates_eq_classical`: so the phase-space count is RT-07's classical count
  `Eⁿ/(n! Π hνᵢ)` for `E ≥ 0`; `phaseSpaceSumStates_eq_classical_max`: for `n ≥ 1` it is that
  count evaluated at `max E 0` at every energy (the region is empty for `E < 0`).
* `phaseSpaceSumStates_hasDerivAt`: the reactant density of states, the energy derivative of the
  phase-space count of `n + 1` oscillators, is RT-07's classical density `Eⁿ/(n! Π hνᵢ)` at
  every `E > 0`.
* `tstMicrocanonicalRate_phaseSpace_eq_kassel`: microcanonical TST with the phase-space count of
  `n ≥ 1` transition-state oscillators and the derivative of the phase-space count of `n + 1`
  reactant oscillators as density gives the Kassel rate `ν̄ (1 − E₀/E)ⁿ` at every energy.

**Proof sketch.** Identify the phase space with `Fin n ⊕ Fin n → ℝ` (measure-preserving
`sumPiEquivProdPi`). The diagonal linear map with entries `2πνᵢμᵢ/√(2μᵢ)` on positions and
`1/√(2μᵢ)` on momenta turns `{H ≤ E}` into the preimage of the Euclidean ball of radius `√E` in
`2n` dimensions; its determinant is `Π πνᵢ`. Mathlib's ball volume
(`volume_sum_rpow_le` with `p = 2`) gives `π^n Eⁿ/n!`, and the Haar change of variables under a
linear map (`addHaar_preimage_linearMap`) divides by the determinant.

**Not covered.** Quantum state counting (Beyer–Swinehart, Whitten–Rabinovitch); anharmonicity
and coupling between modes; angular momentum; the statistical assumptions of RRKM theory
(see `RateTheory.RRKMFluxDerivation`).

Catalogue id: RT-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set Filter Topology

/-- Hamiltonian of `n` independent harmonic oscillators with masses `μ` and frequencies `ν`,
`H(q, p) = Σ (pᵢ²/(2μᵢ) + μᵢ (2πνᵢ)² qᵢ²/2)`, on the phase space `(q, p)`. -/
noncomputable def harmonicHamiltonian {n : ℕ} (μ ν : Fin n → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ i, ((z.2 i) ^ 2 / (2 * μ i) + μ i * (2 * Real.pi * ν i) ^ 2 * (z.1 i) ^ 2 / 2)

/-- Classical sum of states: the phase-space volume of `{H ≤ E}` in units of `hⁿ`. -/
noncomputable def phaseSpaceSumStates {n : ℕ} (h : ℝ) (μ ν : Fin n → ℝ) (E : ℝ) : ℝ :=
  (volume {z : (Fin n → ℝ) × (Fin n → ℝ) | harmonicHamiltonian μ ν z ≤ E}).toReal / h ^ n

/-- **Phase-space volume of the harmonic energy shell.** For `E ≥ 0` the region `H ≤ E` of `n`
harmonic oscillators has volume `Eⁿ/(n! Π νᵢ)`. -/
theorem harmonic_phaseVolume {n : ℕ} (μ ν : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    (hν : ∀ i, 0 < ν i) (E : ℝ) (hE : 0 ≤ E) :
    volume {z : (Fin n → ℝ) × (Fin n → ℝ) | harmonicHamiltonian μ ν z ≤ E} =
      ENNReal.ofReal (E ^ n / ((n.factorial : ℝ) * ∏ i, ν i)) := by
  sorry

/-- **Classical harmonic count.** The phase-space volume of `{H ≤ E}` in units of `hⁿ` is
`Eⁿ/(n! Π hνᵢ)` for `E ≥ 0`. -/
theorem phaseSpaceSumStates_eq_classical {n : ℕ} (h : ℝ) (μ ν : Fin n → ℝ) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (E : ℝ) (hE : 0 ≤ E) :
    phaseSpaceSumStates h μ ν E = classicalSumStates h ν E := by
  sorry

/-- For `n ≥ 1` oscillators the phase-space count is the classical count at `max E 0`, at every
energy. -/
theorem phaseSpaceSumStates_eq_classical_max {n : ℕ} (hn : 0 < n) (h : ℝ)
    (μ ν : Fin n → ℝ) (hh : 0 < h) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    phaseSpaceSumStates h μ ν = fun E => classicalSumStates h ν (max E 0) := by
  sorry

/-- **Classical density of states.** The energy derivative of the phase-space count of `n + 1`
oscillators is `Eⁿ/(n! Π hνᵢ)` at every `E > 0`. -/
theorem phaseSpaceSumStates_hasDerivAt {n : ℕ} (h : ℝ) (μ ν : Fin (n + 1) → ℝ) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (E : ℝ) (hE : 0 < E) :
    HasDerivAt (phaseSpaceSumStates h μ ν) (classicalDensity h ν E) E := by
  sorry

/-- **Kassel rate from phase-space counts.** Microcanonical TST with the phase-space count of
`n ≥ 1` transition-state oscillators and, as reactant density, the energy derivative of the
phase-space count of `n + 1` reactant oscillators is the Kassel rate `ν̄ (1 − E₀/E)ⁿ`. -/
theorem tstMicrocanonicalRate_phaseSpace_eq_kassel {n : ℕ} (hn : 0 < n) (m h : ℝ)
    (μ ν : Fin (n + 1) → ℝ) (μts νts : Fin n → ℝ) (E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (hμts : ∀ i, 0 < μts i) (hνts : ∀ i, 0 < νts i)
    (hE₀ : 0 < E₀) (E : ℝ) :
    tstMicrocanonicalRate m h E₀ (phaseSpaceSumStates h μts νts)
        (deriv (phaseSpaceSumStates h μ ν)) E =
      kasselRate ν νts E₀ E := by
  sorry

end Coelestis.RateTheory
