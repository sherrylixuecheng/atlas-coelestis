import CoelestisStatements.Intermolecular.LongRangePerturbation
import QM.ManyBody.Symmetrizer
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# IM-06 · Symmetry-adapted perturbation theory (symmetrized Rayleigh–Schrödinger) (statement)

**Theory.** In symmetry-adapted perturbation theory (SAPT) the dimer Hamiltonian is split as
`H = H₀ + V` with `H₀ = H_A + H_B`. The unperturbed state `Φ₀ = Φ_A Φ_B` is a product of monomer
states and is not antisymmetric with respect to exchanges of electrons between the monomers. The
full Hamiltonian commutes with the antisymmetrizer `𝒜`, but `H₀` and `V` separately do not. The
symmetrized Rayleigh–Schrödinger (SRS) method of Jeziorski, Moszynski and Szalewicz keeps the
Rayleigh–Schrödinger *polarization* wave function `Φ_pol(λ) = Φ₀ + λ Φ₁ + …` of `H₀ + λ V` and
computes the energy from the symmetrized formula

  `E_SRS(λ) = λ ⟨Φ₀|V 𝒜 Φ_pol(λ)⟩ / ⟨Φ₀|𝒜 Φ_pol(λ)⟩`.

This file proves, in a finite basis:

* **IM-06.1** In the product eigenbasis of IM-02, the first-order Rayleigh–Schrödinger
  (polarization) energy is `E_pol⁽¹⁾ = ⟨Φ₀|V Φ₀⟩` with `Φ₀` the product ground basis vector.
* **IM-06.2** The exact symmetrized energy formula: if `Ψ` is an eigenvector of `H₀ + V` with
  eigenvalue `E`, `H₀` is Hermitian with `H₀ Φ₀ = E₀ Φ₀`, `𝒜` commutes with `H₀ + V` and
  `⟨Φ₀|𝒜 Ψ⟩ ≠ 0`, then `E − E₀ = ⟨Φ₀|V 𝒜 Ψ⟩ / ⟨Φ₀|𝒜 Ψ⟩`.
* **Exchange split** `E⁽¹⁾ = ⟨Φ₀|V𝒜Φ₀⟩/⟨Φ₀|𝒜Φ₀⟩` splits as `E_pol⁽¹⁾ + E_exch⁽¹⁾` with
  `E_exch⁽¹⁾ = (⟨Φ₀|V𝒜Φ₀⟩ − E_pol⁽¹⁾⟨Φ₀|𝒜Φ₀⟩)/⟨Φ₀|𝒜Φ₀⟩`.
* **IM-06.4** `E⁽¹⁾` is the derivative of `E_SRS` at `λ = 0` for any polarization function
  continuous at `0` with `Φ_pol(0) = Φ₀`.
* **IM-06.5** If `Φ_pol` has derivative `Φ₁` at `0`, then
  `E_SRS(λ) = λ E⁽¹⁾ + λ² E⁽²⁾ + o(λ²)` with the SRS second-order energy
  `E⁽²⁾ = (⟨Φ₀|V𝒜Φ₁⟩ − E⁽¹⁾⟨Φ₀|𝒜Φ₁⟩)/⟨Φ₀|𝒜Φ₀⟩`.
* **IM-06.6** If `𝒜 Φ₀ = c Φ₀` with real `c ≠ 0` and `Φ₀` normalized, the first-order exchange
  energy vanishes and `E⁽¹⁾ = E_pol⁽¹⁾`. If moreover `𝒜` is Hermitian, commutes with `V` and
  `⟨Φ₀|Φ₁⟩ = 0`, then `E⁽²⁾ = ⟨Φ₀|V Φ₁⟩`, the Rayleigh–Schrödinger second-order energy.
* **IM-06.7** The antisymmetrizer of QM-13 (lean_dft `QM.ManyBody.anti`), written as a matrix
  on `N`-electron configurations, is idempotent and Hermitian.

**Version.** Finite basis, a single coupling parameter `λ` (real), an arbitrary operator `𝒜`
commuting with `H₀ + V` for IM-06.2 (the antisymmetrizer is the intended case), and a polarization
function given as a hypothesis (its existence is IM-02 / QM-06).

**Not covered.** Convergence or asymptotic character of the SAPT series; the many-electron
Coulomb Hamiltonian and its permutation symmetry (commutation is a hypothesis); Hartree–Fock-based
SAPT(0) formulas, single-exchange (S²) approximations, intramonomer correlation, and higher orders;
the identification of the second-order pieces as exchange-induction and exchange-dispersion.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Intermolecular/SAPT.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
Catalogue id IM-06 (propositions IM-06.1 to IM-06.7).
-/

namespace Coelestis.Intermolecular

open Matrix Filter Asymptotics Topology

variable {ι : Type*} [Fintype ι]

/-- First-order polarization (Rayleigh–Schrödinger) energy `⟨Φ₀|V Φ₀⟩`. -/
def polarizationEnergy1 (V : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) : ℂ :=
  star Φ₀ ⬝ᵥ (V *ᵥ Φ₀)

/-- The exchange overlap `⟨Φ₀|𝒜 Φ₀⟩`. -/
def exchangeOverlap (𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) : ℂ :=
  star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φ₀)

/-- First-order SRS energy `⟨Φ₀|V 𝒜 Φ₀⟩ / ⟨Φ₀|𝒜 Φ₀⟩`. -/
noncomputable def srsEnergy1 (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) : ℂ :=
  star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φ₀)) / exchangeOverlap 𝒜 Φ₀

/-- First-order exchange energy
`(⟨Φ₀|V 𝒜 Φ₀⟩ − E_pol⁽¹⁾ ⟨Φ₀|𝒜 Φ₀⟩) / ⟨Φ₀|𝒜 Φ₀⟩`. -/
noncomputable def exchangeEnergy1 (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) : ℂ :=
  (star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φ₀)) - polarizationEnergy1 V Φ₀ * exchangeOverlap 𝒜 Φ₀) /
    exchangeOverlap 𝒜 Φ₀

/-- Second-order SRS energy `(⟨Φ₀|V 𝒜 Φ₁⟩ − E⁽¹⁾ ⟨Φ₀|𝒜 Φ₁⟩) / ⟨Φ₀|𝒜 Φ₀⟩`. -/
noncomputable def srsEnergy2 (V 𝒜 : Matrix ι ι ℂ) (Φ₀ Φ₁ : ι → ℂ) : ℂ :=
  (star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φ₁)) - srsEnergy1 V 𝒜 Φ₀ * (star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φ₁))) /
    exchangeOverlap 𝒜 Φ₀

/-- The SRS energy at coupling `λ` built from a polarization function `Φ_pol`:
`λ ⟨Φ₀|V 𝒜 Φ_pol(λ)⟩ / ⟨Φ₀|𝒜 Φ_pol(λ)⟩`. -/
noncomputable def srsEnergy (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) (Φpol : ℝ → ι → ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * (star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φpol t))) / (star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φpol t))

/-- The antisymmetrizer of QM-13 as a matrix on configurations `Fin N → X`. -/
noncomputable def antisymmetrizerMatrix (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) :
    Matrix (Fin N → X) (Fin N → X) ℂ :=
  LinearMap.toMatrix' (QM.ManyBody.anti : ((Fin N → X) → ℂ) →ₗ[ℂ] ((Fin N → X) → ℂ))

/-! ### IM-06.1 · polarization energy from IM-02 -/

/-- **IM-06.1.** In the product eigenbasis of IM-02, every solution of the Rayleigh–Schrödinger
coefficient equations has first-order energy equal to the polarization energy `⟨Φ₀|V Φ₀⟩` of the
product ground basis vector `Φ₀`. -/
theorem polarizationEnergy1_eq_rs {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (eA : α → ℝ) (eB : β → ℝ) (V : Matrix (α × β) (α × β) ℂ) (gA : α) (gB : β)
    (hGroundA : ∀ a, a ≠ gA → eA gA < eA a) (hGroundB : ∀ b, b ≠ gB → eB gB < eB b)
    (hHerm : V.IsHermitian) (a b : α × β → ℂ) (E₁ E₂ : ℂ)
    (hCoeff : FQChem.StatePrep.PerturbationTheory.CoefficientEquations
      (productEnergy eA eB) V (gA, gB) a b E₁ E₂) :
    E₁ = polarizationEnergy1 V (Pi.single (gA, gB) 1) := by
  sorry

/-! ### IM-06.2 · exact symmetrized energy formula -/

/-- **IM-06.2.** Exact symmetrized energy formula. If `Ψ` is an eigenvector of `H₀ + V` with
eigenvalue `E`, `H₀` is Hermitian with eigenvector `Φ₀` and real eigenvalue `E₀`, `𝒜` commutes
with `H₀ + V`, and `⟨Φ₀|𝒜 Ψ⟩ ≠ 0`, then `E − E₀ = ⟨Φ₀|V 𝒜 Ψ⟩ / ⟨Φ₀|𝒜 Ψ⟩`. -/
theorem symmetrized_energy_exact (H₀ V 𝒜 : Matrix ι ι ℂ) (Φ₀ Ψ : ι → ℂ) (E₀ : ℝ) (E : ℂ)
    (hHerm : H₀.IsHermitian) (hΦ₀ : H₀ *ᵥ Φ₀ = (E₀ : ℂ) • Φ₀)
    (hComm : 𝒜 * (H₀ + V) = (H₀ + V) * 𝒜) (hΨ : (H₀ + V) *ᵥ Ψ = E • Ψ)
    (hOverlap : star Φ₀ ⬝ᵥ (𝒜 *ᵥ Ψ) ≠ 0) :
    E - E₀ = star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Ψ)) / star Φ₀ ⬝ᵥ (𝒜 *ᵥ Ψ) := by
  sorry

/-! ### Polarization plus exchange (definitional, not a numbered proposition) -/

/-- The first-order SRS energy is the polarization energy plus the first-order
exchange energy, provided the exchange overlap `⟨Φ₀|𝒜 Φ₀⟩` is nonzero. -/
theorem srsEnergy1_eq_pol_add_exch (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ)
    (hOverlap : exchangeOverlap 𝒜 Φ₀ ≠ 0) :
    srsEnergy1 V 𝒜 Φ₀ = polarizationEnergy1 V Φ₀ + exchangeEnergy1 V 𝒜 Φ₀ := by
  sorry

/-! ### IM-06.4 · first order as a derivative -/

/-- **IM-06.4.** For a polarization function continuous at `λ = 0` with `Φ_pol(0) = Φ₀` and
nonzero exchange overlap, the SRS energy has derivative `E⁽¹⁾` at `λ = 0`. -/
theorem hasDerivAt_srsEnergy (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) (Φpol : ℝ → ι → ℂ)
    (hCont : ContinuousAt Φpol 0) (hZero : Φpol 0 = Φ₀) (hOverlap : exchangeOverlap 𝒜 Φ₀ ≠ 0) :
    HasDerivAt (srsEnergy V 𝒜 Φ₀ Φpol) (srsEnergy1 V 𝒜 Φ₀) 0 := by
  sorry

/-! ### IM-06.5 · second order -/

/-- **IM-06.5.** If the polarization function has derivative `Φ₁` at `λ = 0`, `Φ_pol(0) = Φ₀` and
the exchange overlap is nonzero, then `E_SRS(λ) = λ E⁽¹⁾ + λ² E⁽²⁾ + o(λ²)` with the SRS
second-order energy `E⁽²⁾ = (⟨Φ₀|V𝒜Φ₁⟩ − E⁽¹⁾⟨Φ₀|𝒜Φ₁⟩)/⟨Φ₀|𝒜Φ₀⟩`. -/
theorem srsEnergy_second_order (V 𝒜 : Matrix ι ι ℂ) (Φ₀ Φ₁ : ι → ℂ) (Φpol : ℝ → ι → ℂ)
    (hDeriv : HasDerivAt Φpol Φ₁ 0) (hZero : Φpol 0 = Φ₀)
    (hOverlap : exchangeOverlap 𝒜 Φ₀ ≠ 0) :
    (fun t : ℝ ↦ srsEnergy V 𝒜 Φ₀ Φpol t - (t : ℂ) * srsEnergy1 V 𝒜 Φ₀ -
      (t : ℂ) ^ 2 * srsEnergy2 V 𝒜 Φ₀ Φ₁) =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  sorry

/-! ### IM-06.6 · vanishing exchange -/

/-- **IM-06.6.** If `Φ₀` is normalized and already an eigenvector of `𝒜` with real eigenvalue
`c ≠ 0` (no exchange correction needed), the first-order exchange energy vanishes and the SRS
first-order energy is the polarization energy. If moreover `𝒜` is Hermitian and commutes with `V`
and `Φ₁` is orthogonal to `Φ₀` (intermediate normalization), the SRS second-order energy is the
Rayleigh–Schrödinger expression `⟨Φ₀|V Φ₁⟩`. -/
theorem sapt_reduces_to_rs (V 𝒜 : Matrix ι ι ℂ) (Φ₀ Φ₁ : ι → ℂ) (c : ℝ)
    (hNorm : star Φ₀ ⬝ᵥ Φ₀ = 1) (hEig : 𝒜 *ᵥ Φ₀ = (c : ℂ) • Φ₀) (hc : c ≠ 0) :
    exchangeEnergy1 V 𝒜 Φ₀ = 0 ∧ srsEnergy1 V 𝒜 Φ₀ = polarizationEnergy1 V Φ₀ ∧
      (𝒜.IsHermitian → 𝒜 * V = V * 𝒜 → star Φ₀ ⬝ᵥ Φ₁ = 0 →
        srsEnergy2 V 𝒜 Φ₀ Φ₁ = star Φ₀ ⬝ᵥ (V *ᵥ Φ₁)) := by
  sorry

/-! ### IM-06.7 · the QM-13 antisymmetrizer satisfies the hypotheses -/

/-- **IM-06.7.** The antisymmetrizer of QM-13 (lean_dft `QM.ManyBody.anti`), as a matrix on
`N`-electron configurations in the orbitals `X`, is idempotent and Hermitian. -/
theorem antisymmetrizerMatrix_idem_herm (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) :
    antisymmetrizerMatrix X N * antisymmetrizerMatrix X N = antisymmetrizerMatrix X N ∧
      (antisymmetrizerMatrix X N).IsHermitian := by
  sorry

end Coelestis.Intermolecular
