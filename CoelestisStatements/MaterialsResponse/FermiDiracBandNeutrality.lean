import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Topology.Order.IntermediateValue

/-!
# MR-13 · Neutral Fermi level for degenerate bands of finite capacity

Theory: conduction and valence bands are finite measures `νc`, `νv` on the energy axis (density of
states times energy element, arbitrary shape). At inverse temperature `β > 0` the electron density
is `∫ f dνc` and the hole density is `∫ (1 - f) dνv` with the Fermi–Dirac factor
`f = 1/(1 + e^{β(E-μ)})`; no Boltzmann approximation is made.

Result: for nonzero bands, the equation `n(μ) - p(μ) = N` with net ionized doping `N` has exactly
one solution if `-νv(ℝ) < N < νc(ℝ)` and no solution otherwise. The capacity condition is necessary
as well as sufficient.

Proof idea: `n` is continuous and strictly increasing with limits `0` and `νc(ℝ)` by dominated
convergence with the constant bound `1`; `p(μ) = νv(ℝ) - ∫ f dνv`; intermediate value theorem.
Catalogue id: MR-13. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Coelestis.MaterialsResponse

/-- Fermi–Dirac occupation of the energy `E` at chemical potential `μ`. -/
noncomputable def fermiDiracOccupation (β μ E : ℝ) : ℝ := 1 / (1 + Real.exp (β * (E - μ)))

/-- Electron density of a band with density-of-states measure `ν`. -/
noncomputable def bandElectronDensity (ν : Measure ℝ) (β μ : ℝ) : ℝ :=
  ∫ E, fermiDiracOccupation β μ E ∂ν

/-- Hole density of a band with density-of-states measure `ν`. -/
noncomputable def bandHoleDensity (ν : Measure ℝ) (β μ : ℝ) : ℝ :=
  ∫ E, (1 - fermiDiracOccupation β μ E) ∂ν

/-- The hole density is the band capacity minus the electron content. -/
theorem bandHoleDensity_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (β μ : ℝ) :
    bandHoleDensity ν β μ = ν.real Set.univ - bandElectronDensity ν β μ := by
  sorry

/-- A nonzero band holds a strictly positive number of electrons, below its capacity. -/
theorem bandElectronDensity_mem_Ioo {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0) (β μ : ℝ) :
    0 < bandElectronDensity ν β μ ∧ bandElectronDensity ν β μ < ν.real Set.univ := by
  sorry

/-- The electron density increases strictly with the chemical potential. -/
theorem bandElectronDensity_strictMono {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0) {β : ℝ}
    (hβ : 0 < β) : StrictMono (bandElectronDensity ν β) := by
  sorry

/-- The electron density is continuous in the chemical potential. -/
theorem bandElectronDensity_continuous (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) :
    Continuous (bandElectronDensity ν β) := by
  sorry

/-- The band empties as the chemical potential goes to `-∞`. -/
theorem bandElectronDensity_tendsto_atBot (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 < β) : Tendsto (bandElectronDensity ν β) atBot (𝓝 0) := by
  sorry

/-- The band fills to its capacity as the chemical potential goes to `+∞`. -/
theorem bandElectronDensity_tendsto_atTop (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 < β) : Tendsto (bandElectronDensity ν β) atTop (𝓝 (ν.real Set.univ)) := by
  sorry

/-- **Neutral Fermi level for degenerate bands.** Charge neutrality `n - p = N` has a unique
solution exactly when the net doping lies strictly between the two band capacities. -/
theorem fermiDirac_neutrality_existsUnique_iff {νc νv : Measure ℝ} [IsFiniteMeasure νc]
    [IsFiniteMeasure νv] (hc : νc ≠ 0) (hv : νv ≠ 0) {β : ℝ} (hβ : 0 < β) (N : ℝ) :
    (∃! μ : ℝ, bandElectronDensity νc β μ - bandHoleDensity νv β μ = N) ↔
      -νv.real Set.univ < N ∧ N < νc.real Set.univ := by
  sorry

/-- Net doping at or above the conduction-band capacity leaves no neutral Fermi level. -/
theorem fermiDirac_neutrality_no_solution {νc νv : Measure ℝ} [IsFiniteMeasure νc]
    [IsFiniteMeasure νv] (hc : νc ≠ 0) (hv : νv ≠ 0) {β N : ℝ} (hN : νc.real Set.univ ≤ N) :
    ¬ ∃ μ : ℝ, bandElectronDensity νc β μ - bandHoleDensity νv β μ = N := by
  sorry

end Coelestis.MaterialsResponse
