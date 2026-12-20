import CoelestisStatements.QuantumFoundations.WignerTwoNPlusOne
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Additivity of Rayleigh–Schrödinger coefficients for non-interacting subsystems (statement)

QM-30 · extension of QM-08 (relates to QM-06, CR-07).

**Theory.** Two subsystems `A` and `B` that do not interact have the composite Hamiltonian
`H(λ) = (H_A + λV_A) ⊗ 1 + 1 ⊗ (H_B + λV_B)`. If the composite reference level
`E_A⁽⁰⁾ + E_B⁽⁰⁾` is simple, its Rayleigh–Schrödinger corrections in intermediate normalization
are the Cauchy products of the factors' corrections,
`ψ⁽ⁿ⁾ = Σ_{i+j=n} ψ_A⁽ⁱ⁾ ⊗ ψ_B⁽ʲ⁾`, and the energy corrections add order by order,
`E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` for every `n`. In particular the order-`n` energy of the composite has
no cross term between `V_A` and `V_B` (size extensivity order by order).

**Setting.** Finite-dimensional, in the orthonormal eigenbasis of the unperturbed Hamiltonians,
using the all-order equations `RSEquations` and the recursive solution `rsState`, `rsEnergy` of
QM-08. Subsystem `A` has basis index `ιA`, `H_A = diagonal eA` with real `eA`, perturbation
`VA` and reference state `gA`; likewise for `B`. The composite has basis `ιA × ιB` (the Kronecker
ordering of `Matrix.kroneckerMap`), unperturbed energies `pairEnergy eA eB (i, j) = eA i + eB j`,
perturbation `pairPerturbation VA VB = VA ⊗ₖ 1 + 1 ⊗ₖ VB` and reference state `(gA, gB)`.
`pairHamiltonian_eq` checks that `diagonal (pairEnergy eA eB) + λ • pairPerturbation VA VB` is
the Kronecker form of `H(λ)` above.

**Assumptions.** Each is an explicit hypothesis where it is used.
* `hnd : Nondegenerate (pairEnergy eA eB) (gA, gB)`: the composite reference level is simple.
  This is not implied by simplicity of the two factor levels (for example `eA = (0, 1)`,
  `eB = (0, 1)`, reference `(1, 0)` is degenerate with `(0, 1)`). It implies simplicity of both
  factor levels.
* Hermiticity is not needed for the additivity statements; they hold for any complex `VA`, `VB`.
  `pairPerturbation_isHermitian` records that Hermitian `VA`, `VB` give a Hermitian composite
  perturbation, so the Hermitian results of QM-08 (reality of `E⁽ⁿ⁾`, the 2n+1 rule) apply to the
  composite.
* `rsEquations_productState` assumes only that the factor sequences solve their own
  `RSEquations`; no gap condition is needed for the product ansatz to be a solution.

**Statements.**
* `pairHamiltonian_eq`: the composite `H(λ)` is `(H_A + λV_A) ⊗ 1 + 1 ⊗ (H_B + λV_B)`.
* `pairPerturbation_isHermitian`: Hermitian factors give a Hermitian composite perturbation.
* `rsEquations_productState`: the product ansatz `productState ψA ψB` with energies
  `EA n + EB n` solves the composite all-order equations.
* `rsEquations_pair_unique`: for a simple composite level every solution of the composite
  equations is the product ansatz, with `E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` for all `n`.
* `rsState_pair`: the recursive composite corrections are the Cauchy products of the factor
  corrections, and `rsEnergy` is additive.
* `rsEnergy_pair_no_cross`: for `n ≥ 1`, the composite energy with both perturbations equals the
  sum of the composite energies with only `V_A` and with only `V_B` switched on.

**Not covered here.** Interacting subsystems (`V` not of the form `V_A ⊗ 1 + 1 ⊗ V_B`);
degenerate composite levels; size extensivity of truncated or approximate methods (for example
truncated configuration interaction or the linked-diagram theorem of many-body perturbation
theory); convergence of the series; infinite-dimensional Hamiltonians; more than two subsystems
(it follows by iteration but is not stated). Textbook source to be checked.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumFoundations/RSAdditivity.lean` under the same names.
Catalogue id: QM-30 (extension of QM-08). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.QuantumFoundations

open Matrix FQChem.StatePrep.PerturbationTheory
open scoped Kronecker

/-- Unperturbed energies of the composite system: `e(i, j) = eA i + eB j`. -/
noncomputable def pairEnergy {ιA ιB : Type*} (eA : ιA → ℝ) (eB : ιB → ℝ) : ιA × ιB → ℝ :=
  fun x => eA x.1 + eB x.2

/-- Perturbation of two non-interacting subsystems: `V_A ⊗ 1 + 1 ⊗ V_B`. -/
noncomputable def pairPerturbation {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    (VA : Matrix ιA ιA ℂ) (VB : Matrix ιB ιB ℂ) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  VA ⊗ₖ (1 : Matrix ιB ιB ℂ) + (1 : Matrix ιA ιA ℂ) ⊗ₖ VB

/-- The product ansatz: the Cauchy product `ψ⁽ⁿ⁾ = Σ_{p=0}^{n} ψ_A⁽ᵖ⁾ ⊗ ψ_B⁽ⁿ⁻ᵖ⁾`, componentwise
`ψ⁽ⁿ⁾(i, j) = Σ_{p=0}^{n} ψ_A⁽ᵖ⁾ᵢ ψ_B⁽ⁿ⁻ᵖ⁾ⱼ`. -/
noncomputable def productState {ιA ιB : Type*} (ψA : ℕ → ιA → ℂ) (ψB : ℕ → ιB → ℂ) :
    ℕ → ιA × ιB → ℂ :=
  fun n x => ∑ p ∈ Finset.range (n + 1), ψA p x.1 * ψB (n - p) x.2

/-- The composite Hamiltonian `diagonal (pairEnergy eA eB) + λ • pairPerturbation VA VB` is
`(H_A + λV_A) ⊗ 1 + 1 ⊗ (H_B + λV_B)` with `H_A = diagonal eA`, `H_B = diagonal eB`. -/
theorem pairHamiltonian_eq {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (eB : ιB → ℝ) (VB : Matrix ιB ιB ℂ) (t : ℂ) :
    diagonal (fun x => ((pairEnergy eA eB x : ℝ) : ℂ)) + t • pairPerturbation VA VB =
      (diagonal (fun i => (eA i : ℂ)) + t • VA) ⊗ₖ (1 : Matrix ιB ιB ℂ) +
        (1 : Matrix ιA ιA ℂ) ⊗ₖ (diagonal (fun j => (eB j : ℂ)) + t • VB) := by
  sorry

/-- Hermitian factor perturbations give a Hermitian composite perturbation. -/
theorem pairPerturbation_isHermitian {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    (VA : Matrix ιA ιA ℂ) (VB : Matrix ιB ιB ℂ) (hVA : VA.IsHermitian) (hVB : VB.IsHermitian) :
    (pairPerturbation VA VB).IsHermitian := by
  sorry

/-- **The product ansatz solves the composite Rayleigh–Schrödinger equations.** If `(ψA, EA)`
and `(ψB, EB)` solve the all-order equations of the two subsystems, then the Cauchy product
`productState ψA ψB` with energies `EA n + EB n` solves those of the composite. No gap and no
Hermiticity are assumed. -/
theorem rsEquations_productState {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (gA : ιA) (ψA : ℕ → ιA → ℂ)
    (EA : ℕ → ℂ) (eB : ιB → ℝ) (VB : Matrix ιB ιB ℂ) (gB : ιB) (ψB : ℕ → ιB → ℂ) (EB : ℕ → ℂ)
    (hA : RSEquations eA VA gA ψA EA) (hB : RSEquations eB VB gB ψB EB) :
    RSEquations (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) (productState ψA ψB)
      (fun n => EA n + EB n) := by
  sorry

/-- **Additivity of the energy corrections, for any solution.** For a simple composite level
(`hnd`), every solution `(ψ, E)` of the composite all-order equations is the product ansatz
built from any solutions of the factor equations, and `E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` for all `n`. -/
theorem rsEquations_pair_unique {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (gA : ιA) (ψA : ℕ → ιA → ℂ)
    (EA : ℕ → ℂ) (eB : ιB → ℝ) (VB : Matrix ιB ιB ℂ) (gB : ιB) (ψB : ℕ → ιB → ℂ) (EB : ℕ → ℂ)
    (hnd : Nondegenerate (pairEnergy eA eB) (gA, gB))
    (hA : RSEquations eA VA gA ψA EA) (hB : RSEquations eB VB gB ψB EB)
    (ψ : ℕ → ιA × ιB → ℂ) (E : ℕ → ℂ)
    (h : RSEquations (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) ψ E) :
    ψ = productState ψA ψB ∧ E = fun n => EA n + EB n := by
  sorry

/-- **The recursive corrections of the composite.** For a simple composite level, the
recursive state corrections of the composite are the Cauchy products of those of the factors,
and the recursive energy corrections add: `E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` for every `n`. -/
theorem rsState_pair {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (gA : ιA) (eB : ιB → ℝ)
    (VB : Matrix ιB ιB ℂ) (gB : ιB) (hnd : Nondegenerate (pairEnergy eA eB) (gA, gB)) :
    rsState (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) =
        productState (rsState eA VA gA) (rsState eB VB gB) ∧
      rsEnergy (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) =
        fun n => rsEnergy eA VA gA n + rsEnergy eB VB gB n := by
  sorry

/-- **No cross terms (size extensivity order by order).** For a simple composite level and
every order `n + 1 ≥ 1`, the composite energy correction with both perturbations switched on is
the sum of the composite corrections with only `V_A` and with only `V_B` switched on. -/
theorem rsEnergy_pair_no_cross {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (eA : ιA → ℝ) (VA : Matrix ιA ιA ℂ) (gA : ιA) (eB : ιB → ℝ)
    (VB : Matrix ιB ιB ℂ) (gB : ιB) (hnd : Nondegenerate (pairEnergy eA eB) (gA, gB)) (n : ℕ) :
    rsEnergy (pairEnergy eA eB) (pairPerturbation VA VB) (gA, gB) (n + 1) =
      rsEnergy (pairEnergy eA eB) (pairPerturbation VA 0) (gA, gB) (n + 1) +
        rsEnergy (pairEnergy eA eB) (pairPerturbation 0 VB) (gA, gB) (n + 1) := by
  sorry

end Coelestis.QuantumFoundations
