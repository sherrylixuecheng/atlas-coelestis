import CoelestisStatements.RateTheory.RRKMPhaseSpaceFlux

/-!
# RT-07 · The RRKM rate with the reactant density as the derivative of a phase-space volume (statements)

**What changes against RT-07.** `RateTheory.RRKMPhaseSpaceFlux` derives the RRKM formula
`k(E) = N‡(E − E₀)/(h ρ(E))` from a phase-space flux over an arbitrary transition-state
Hamiltonian `H‡`, but the reactant density of states `ρ` is still an input function there. Only the
harmonic corollary takes `ρ` as the energy derivative of a reactant phase-space count. Here the
reactant is an arbitrary Hamiltonian `H_A` of `k` degrees of freedom, and the density is the
energy derivative of its phase-space count, `ρ(E) = d/dE [vol{H_A ≤ E}/hᵏ]`.

**Setting.** Transition state as in `RRKMPhaseSpaceFlux`: `n` degrees of freedom with
Hamiltonian `H‡`, a reaction coordinate of mass `m > 0` and threshold `E₀`. Reactant: phase-space
points `z ∈ (Fin k → ℝ) × (Fin k → ℝ)` and Hamiltonian `H_A(z)`; the reactant density at energy `E`
is `deriv (phaseSpaceCount h H_A) E`.

**Explicit assumptions.** On `H‡`, those of `tsPhaseSpaceRate_eq_rrkmRate` (measurable,
nonnegative, every energy region of finite volume, count continuous at `E − E₀`). On `H_A`, one
assumption only, and only above threshold: the reactant phase-space volume
`ε ↦ vol{H_A ≤ ε}` (as a real number) is differentiable at `E` with derivative `ω`. It is
assumed, not derived, because for a general Hamiltonian it can fail (a flat piece of `H_A` of
positive volume gives a jump in the volume).

**Model inputs (not derived).** As in `RRKMFluxDerivation` and `RRKMPhaseSpaceFlux`:
microcanonical equilibrium of the reactant at every energy, no recrossing and a classical
reaction coordinate.

**Results.**
* `tsPhaseSpaceRate_reactantVolume_eq`: with the reactant density taken as the derivative of the
  reactant phase-space count, the rate at `E > E₀` is
  `[vol{H‡ ≤ E − E₀}/hⁿ] / (h · ω/hᵏ)`, and `0` at and below threshold. Both the transition-state
  count and the reactant density are phase-space volumes; neither is an input function.
* `harmonic_reactantVolume_hasDerivAt` (auxiliary): for `n + 1` harmonic reactant oscillators the
  differentiability assumption holds at every `E > 0`, with `ω = h^{n+1} ρ_classical(E)`.
* `tsPhaseSpaceRate_harmonic_eq_kassel_of_reactantVolume`: the harmonic Kassel corollary as a
  special case of the general theorem. Its statement is that of `tsPhaseSpaceRate_harmonic_eq_kassel`
  (`RRKMPhaseSpaceFlux`), with the density written through the general `phaseSpaceCount` (equal by
  `rfl` to `phaseSpaceSumStates`); the proof goes through `tsPhaseSpaceRate_reactantVolume_eq`.

**Proof sketch.** `tsPhaseSpaceRate_eq_rrkmRate` gives `rrkmRate`; dividing the volume derivative
by `hᵏ` gives the derivative of the count, and `HasDerivAt.deriv` replaces `ρ(E)`. In the harmonic
case the derivative comes from `phaseSpaceSumStates_hasDerivAt` multiplied by `h^{n+1}`, and the
transition-state count from `phaseSpaceSumStates_eq_classical`; `rrkm_classical_eq_kassel` closes.

**Not covered.** Differentiability of the reactant volume for a general `H_A` (for example by a
coarea formula); the statistical assumptions; curved dividing surfaces and coupling between the
reaction coordinate and the transverse modes.

Statements only; the proofs are in `Coelestis/RateTheory/RRKMReactantDensity.lean`.

Catalogue id: RT-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set Filter Topology

/-- **RRKM rate with the reactant density from a phase-space volume.** Under the hypotheses of
`tsPhaseSpaceRate_eq_rrkmRate` on the transition-state Hamiltonian `H‡`, and if above threshold
the reactant phase-space volume `ε ↦ vol{H_A ≤ ε}` has derivative `ω` at `E`, the microcanonical
rate with reactant density `ρ = d/dE [vol{H_A ≤ E}/hᵏ]` is
`[vol{H‡ ≤ E − E₀}/hⁿ] / (h · ω/hᵏ)` for `E > E₀`, and `0` for `E ≤ E₀`. -/
theorem tsPhaseSpaceRate_reactantVolume_eq {n k : ℕ} (m h E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (Hts : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (hmeas : Measurable Hts)
    (hnonneg : ∀ z, 0 ≤ Hts z)
    (hfin : ∀ ε, volume {z : (Fin n → ℝ) × (Fin n → ℝ) | Hts z ≤ ε} ≠ ⊤)
    (HA : (Fin k → ℝ) × (Fin k → ℝ) → ℝ) (E ω : ℝ)
    (hcont : ContinuousAt (phaseSpaceCount h Hts) (E - E₀))
    (hdiff : E₀ < E → HasDerivAt
      (fun ε => (volume {z : (Fin k → ℝ) × (Fin k → ℝ) | HA z ≤ ε}).toReal) ω E) :
    tsPhaseSpaceRate m h E₀ Hts (deriv (phaseSpaceCount h HA)) E =
      if E ≤ E₀ then 0 else
        (volume {z : (Fin n → ℝ) × (Fin n → ℝ) | Hts z ≤ E - E₀}).toReal / h ^ n /
          (h * (ω / h ^ k)) := by
  sorry

/-- For `n + 1` harmonic reactant oscillators the phase-space volume `ε ↦ vol{H_A ≤ ε}` has
derivative `h^{n+1} ρ_classical(E)` at every `E > 0` (for any `h > 0`). -/
theorem harmonic_reactantVolume_hasDerivAt {n : ℕ} (h : ℝ) (μ ν : Fin (n + 1) → ℝ) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (E : ℝ) (hE : 0 < E) :
    HasDerivAt
      (fun ε => (volume {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) |
        harmonicHamiltonian μ ν z ≤ ε}).toReal)
      (h ^ (n + 1) * classicalDensity h ν E) E := by
  sorry

/-- **Kassel rate as a special case.** With a harmonic transition state of `n ≥ 1` oscillators
and a harmonic reactant of `n + 1` oscillators whose density is the energy derivative of its
phase-space count, the general theorem `tsPhaseSpaceRate_reactantVolume_eq` gives the Kassel
rate `ν̄ (1 − E₀/E)ⁿ` at every energy. -/
theorem tsPhaseSpaceRate_harmonic_eq_kassel_of_reactantVolume {n : ℕ} (hn : 0 < n) (m h : ℝ)
    (μ ν : Fin (n + 1) → ℝ) (μts νts : Fin n → ℝ) (E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (hμts : ∀ i, 0 < μts i) (hνts : ∀ i, 0 < νts i)
    (hE₀ : 0 < E₀) (E : ℝ) :
    tsPhaseSpaceRate m h E₀ (harmonicHamiltonian μts νts)
        (deriv (phaseSpaceCount h (harmonicHamiltonian μ ν))) E =
      kasselRate ν νts E₀ E := by
  sorry

end Coelestis.RateTheory
