import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

/-!
# SM-101 · Equilibrium constant from molecular partition functions

**Theory.** In an ideal mixture of molecules, the reaction `∑ᵢ νᵢ Aᵢ = 0` is in chemical
equilibrium, `∑ᵢ νᵢ μᵢ = 0`, exactly when the law of mass action holds with
`∏ᵢ (Nᵢ/V)^{νᵢ} = ∏ᵢ (qᵢ/V)^{νᵢ} · exp(−β ΔE₀)`, where `ΔE₀ = ∑ᵢ νᵢ E₀ᵢ`.

**Model choice.**
* Species `i ∈ ι` (finite). Each species has finitely many internal levels `L i` (nonempty)
  with energies `εᵢ(ℓ)` measured from the species' reference (ground) energy `E₀ᵢ`.
* Molecular partition function `qᵢ = V τᵢ zᵢ`, with `zᵢ = ∑ₗ exp(−β εᵢ(ℓ))`. The translational
  factor is not derived. It enters as a positive number `τᵢ` per unit volume, such as `Λᵢ⁻³`.
* Canonical ensemble of indistinguishable, non-interacting molecules with Maxwell–Boltzmann
  counting: `Z = ∏ᵢ (qᵢ e^{−βE₀ᵢ})^{Nᵢ} / Nᵢ!`. This is the dilute classical limit, not exact
  Bose or Fermi statistics.
* The chemical potential is the exact finite difference `F(Nᵢ) − F(Nᵢ − 1)`. It equals
  `E₀ᵢ − β⁻¹ log (qᵢ/Nᵢ)` with no Stirling approximation (`idealSpeciesFreeEnergy_succ_sub`,
  `idealMixtureFreeEnergy_update_succ_sub`). The mass-action theorems use this form with real
  positive populations `Nᵢ`.
* `β > 0`, `V > 0`, `τᵢ > 0`, `Nᵢ > 0` are explicit hypotheses. Stoichiometric numbers are
  integers `νᵢ`.

**Not covered.** Derivation of the translational factor from a continuum or box spectrum,
interactions and non-ideality, quantum statistics, how the equilibrium is reached (Gibbs
minimization, see the thermodynamic law of mass action), and the existence and uniqueness of
equilibrium populations for given element totals.

Catalogue id SM-101 (proposed).
-/

namespace Coelestis.StatMech

open scoped BigOperators

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Fintype (L i)]

/-- Internal partition function `zᵢ = ∑ₗ exp(−β εᵢ(ℓ))` of species `i`, with its finitely many
internal levels `εᵢ(ℓ)` measured from the species' own reference energy `E₀ᵢ`. -/
noncomputable def internalPartition (β : ℝ) (ε : ∀ i, L i → ℝ) (i : ι) : ℝ :=
  ∑ l, Real.exp (-β * ε i l)

/-- Molecular partition function `qᵢ = V τᵢ zᵢ`: a translational factor proportional to the
volume (`τᵢ > 0`, for instance `Λᵢ⁻³`, supplied as data) times the internal partition function.
Energies are measured from `E₀ᵢ`. -/
noncomputable def molecularPartition (β V : ℝ) (τ : ι → ℝ) (ε : ∀ i, L i → ℝ) (i : ι) : ℝ :=
  V * τ i * internalPartition β ε i

/-- Chemical potential of an ideal species, `μ = E₀ − β⁻¹ log (q / N)`. -/
noncomputable def idealChemicalPotential (β E0 q N : ℝ) : ℝ :=
  E0 - β⁻¹ * Real.log (q / N)

/-- Canonical Helmholtz free energy of `n` indistinguishable independent molecules with
Maxwell–Boltzmann counting, `Z = (q e^{−βE₀})ⁿ / n!`, so `F = n E₀ − β⁻¹ log (qⁿ / n!)`. -/
noncomputable def idealSpeciesFreeEnergy (β E0 q : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * E0 - β⁻¹ * Real.log (q ^ n / (n.factorial : ℝ))

/-- Free energy of the ideal mixture: the canonical partition function factorizes over species. -/
noncomputable def idealMixtureFreeEnergy (β : ℝ) (E0 q : ι → ℝ) (n : ι → ℕ) : ℝ :=
  ∑ i, idealSpeciesFreeEnergy β (E0 i) (q i) (n i)

/-- Chemical equilibrium `∑ᵢ νᵢ μᵢ = 0` of the reaction with stoichiometric numbers `νᵢ`
(negative for reactants, positive for products) in the finite-level ideal mixture with
populations `Nᵢ` in volume `V`. -/
def chemicalEquilibrium (β V : ℝ) (τ : ι → ℝ) (ε : ∀ i, L i → ℝ) (E0 : ι → ℝ) (ν : ι → ℤ)
    (N : ι → ℝ) : Prop :=
  ∑ i, (ν i : ℝ) * idealChemicalPotential β (E0 i) (molecularPartition β V τ ε i) (N i) = 0

/-- Concentration equilibrium constant `K = ∏ᵢ (τᵢ zᵢ)^{νᵢ} · exp(−β ΔE₀)`,
`ΔE₀ = ∑ᵢ νᵢ E₀ᵢ`. It does not depend on the volume. -/
noncomputable def equilibriumConstant (β : ℝ) (τ : ι → ℝ) (ε : ∀ i, L i → ℝ) (E0 : ι → ℝ)
    (ν : ι → ℤ) : ℝ :=
  (∏ i, (τ i * internalPartition β ε i) ^ ν i) * Real.exp (-β * ∑ i, (ν i : ℝ) * E0 i)

/-- **Exact chemical potential (no Stirling).** Adding one molecule to `n` changes the canonical
free energy by `E₀ − β⁻¹ log (q/(n+1))`. -/
theorem idealSpeciesFreeEnergy_succ_sub (β E0 : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    idealSpeciesFreeEnergy β E0 q (n + 1) - idealSpeciesFreeEnergy β E0 q n =
      idealChemicalPotential β E0 q ((n + 1 : ℕ) : ℝ) := by
  sorry

/-- In the ideal mixture, the chemical potential of species `i` is the same exact finite
difference: the other species do not contribute. -/
theorem idealMixtureFreeEnergy_update_succ_sub [DecidableEq ι] (β : ℝ) (E0 : ι → ℝ)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) (n : ι → ℕ) (i : ι) :
    idealMixtureFreeEnergy β E0 q (Function.update n i (n i + 1)) -
        idealMixtureFreeEnergy β E0 q n =
      idealChemicalPotential β (E0 i) (q i) ((n i + 1 : ℕ) : ℝ) := by
  sorry

/-- **Law of mass action from chemical potentials.** For positive molecular partition
functions `qᵢ` and populations `Nᵢ`, `∑ᵢ νᵢ μᵢ = 0` holds exactly when
`∏ᵢ (Nᵢ/V)^{νᵢ} = ∏ᵢ (qᵢ/V)^{νᵢ} · exp(−β ∑ᵢ νᵢ E₀ᵢ)`. -/
theorem massAction_iff_chemicalEquilibrium {β V : ℝ} {E0 q N : ι → ℝ} (ν : ι → ℤ)
    (hβ : 0 < β) (hV : 0 < V) (hq : ∀ i, 0 < q i) (hN : ∀ i, 0 < N i) :
    ∑ i, (ν i : ℝ) * idealChemicalPotential β (E0 i) (q i) (N i) = 0 ↔
      ∏ i, (N i / V) ^ ν i =
        (∏ i, (q i / V) ^ ν i) * Real.exp (-β * ∑ i, (ν i : ℝ) * E0 i) := by
  sorry

/-- `qᵢ / V = τᵢ zᵢ` does not depend on the volume. -/
theorem molecularPartition_div_volume {β V : ℝ} (hV : 0 < V) (τ : ι → ℝ)
    (ε : ∀ i, L i → ℝ) (i : ι) :
    molecularPartition β V τ ε i / V = τ i * internalPartition β ε i := by
  sorry

/-- **Equilibrium constant from molecular partition functions.** In the finite-level ideal
mixture, chemical equilibrium holds exactly when `∏ᵢ (Nᵢ/V)^{νᵢ}` equals the
volume-independent constant `K = ∏ᵢ (τᵢ zᵢ)^{νᵢ} exp(−β ΔE₀)`. -/
theorem chemicalEquilibrium_iff_massAction [∀ i, Nonempty (L i)] {β V : ℝ} {τ : ι → ℝ}
    {ε : ∀ i, L i → ℝ} {E0 N : ι → ℝ} (ν : ι → ℤ) (hβ : 0 < β) (hV : 0 < V)
    (hTrans : ∀ i, 0 < τ i) (hN : ∀ i, 0 < N i) :
    chemicalEquilibrium β V τ ε E0 ν N ↔
      ∏ i, (N i / V) ^ ν i = equilibriumConstant β τ ε E0 ν := by
  sorry

end Coelestis.StatMech
