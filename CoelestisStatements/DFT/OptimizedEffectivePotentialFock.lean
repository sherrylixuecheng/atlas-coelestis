import CoelestisStatements.DFT.OptimizedEffectivePotentialResponse
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# DF-20 · Exchange-only OEP equation from the Hartree–Fock energy expression (statement)

**Theory.** In the exchange-only optimized-effective-potential method (Sharp and Horton 1953;
Talman and Shadwick 1976) the local potential is chosen to minimize the Hartree–Fock energy
expression evaluated on the Kohn–Sham orbitals of that potential. DF-20.4 still assumed the
directional derivative of this energy (`henergy`). Here the energy is the explicit Hartree–Fock
expression and its derivative is computed: the chain rule through the orbitals gives
`dE = 2 Σ_i ⟨δφ_i, F φ_i⟩` with `F = H₀ + v_H − K` the Fock operator; the occupied–occupied
rotations cancel because the orbitals stay orthonormal and `F` is symmetric; the remaining
occupied–virtual components give the contraction with `⟨a|F|i⟩ = ⟨a|v_H − K|i⟩ − ⟨a|v|i⟩`.

**Setting.** One real spin channel on a finite lattice `S` with counting measure. `H₀` is the
symmetric one-body Hamiltonian (kinetic and external), `U` a symmetric two-body interaction. For
real orbitals `φ_i` with density matrix `P(x,y) = Σ_i φ_i(x) φ_i(y)` the energy is
`Σ_i ⟨φ_i, H₀ φ_i⟩ + ½ Σ_{x,y} U(x,y) (P(x,x) P(y,y) − P(x,y)²)` (Hartree plus exact exchange).
The Kohn–Sham Hamiltonian of a local potential `v` (Hartree plus exchange part) is `H₀ + diag v`.

**Assumptions (explicit hypotheses).**
* `hSym`, `hUSym`: `H₀` and `U` are symmetric.
* `hvirt`: virtual orbitals `ψ_a` are eigenvectors of `H₀ + diag v`.
* `hbranch`, `hortho`: the selected occupied orbitals `Φ v'` and energies `Λ v'` of nearby
  potentials `v' = v + t w` solve the eigenvalue equation and are orthonormal.
* `hcomplete`: at `v` the occupied and virtual orbitals resolve the identity.
* `hφ`, `hε`: the orbitals and energies are differentiable along each line through `v`.
* `hmin`: `v` is a local minimizer of the energy of the selected orbitals.
* `hgap`: nonzero occupied–virtual gaps.

**Version.** Finite lattice, real orbitals, one spin channel; the eigenpair branch is assumed.

**Not covered.** Existence and differentiability of the eigenpair branch (simple-eigenvalue
perturbation theory), existence and uniqueness of a minimizing potential, the continuum integral
equation and spin-unpolarized systems.

Catalogue id: DF-20 (proposed DF-20.5). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open scoped BigOperators Topology

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

/-- Occupied one-particle density matrix `P(x,y) = Σ_i φ_i(x) φ_i(y)` of real orbitals. -/
def oepDensityMatrix (φ : O → S → ℝ) (x y : S) : ℝ :=
  ∑ i, φ i x * φ i y

/-- Hartree–Fock energy expression of real orbitals in one spin channel on a lattice:
one-body energy plus Hartree minus exchange. -/
noncomputable def oepFockEnergy (H₀ U : S → S → ℝ) (φ : O → S → ℝ) : ℝ :=
  (∑ i, ∑ x, φ i x * ∑ y, H₀ x y * φ i y) +
    (1 / 2 : ℝ) * ∑ x, ∑ y, U x y *
      (oepDensityMatrix φ x x * oepDensityMatrix φ y y - oepDensityMatrix φ x y ^ 2)

/-- Action of the Hartree plus nonlocal exchange part of the Fock operator on `f`. -/
def oepHxAction (U : S → S → ℝ) (φ : O → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  (∑ y, U x y * oepDensityMatrix φ y y) * f x - ∑ y, U x y * oepDensityMatrix φ x y * f y

/-- Occupied-to-virtual matrix element `⟨ψ_a| v_H − K |φ_i⟩`. -/
def oepHxElement (U : S → S → ℝ) (φ : O → S → ℝ) (ψ : A → S → ℝ) (a : A) (i : O) : ℝ :=
  ∑ x, ψ a x * oepHxAction U φ (φ i) x

/-- **DF-20.5 · Exchange-only lattice OEP equation from the Hartree–Fock energy expression.** If a
local potential `v` locally minimizes the Hartree–Fock energy of the selected occupied Kohn–Sham
orbitals of `H₀ + diag v`, then `v` satisfies the lattice OEP equation with source
`⟨a|v_H − K|i⟩`. Compared with DF-20.4, the energy-derivative hypothesis `henergy` is derived from
the explicit energy, orthonormality of the orbitals along each line and completeness at `v`. -/
theorem oep_equation_of_fockEnergy [DecidableEq S] [DecidableEq O] (H₀ U : S → S → ℝ)
    (hSym : ∀ x y, H₀ x y = H₀ y x) (hUSym : ∀ x y, U x y = U y x) (v : S → ℝ)
    (ψ : A → S → ℝ) (εvirt : A → ℝ)
    (hvirt : ∀ a x, (∑ y, H₀ x y * ψ a y) + v x * ψ a x = εvirt a * ψ a x)
    (Φ : (S → ℝ) → O → S → ℝ) (Λ : (S → ℝ) → O → ℝ)
    (φ' : (S → ℝ) → O → S → ℝ) (ε' : (S → ℝ) → O → ℝ)
    (hbranch : ∀ w, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i x,
      (∑ y, H₀ x y * Φ (v + t • w) i y) + (v + t • w) x * Φ (v + t • w) i x =
        Λ (v + t • w) i * Φ (v + t • w) i x)
    (hortho : ∀ w, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j,
      ∑ x, Φ (v + t • w) i x * Φ (v + t • w) j x = if i = j then 1 else 0)
    (hcomplete : ∀ x y,
      (∑ j, Φ v j x * Φ v j y) + (∑ a, ψ a x * ψ a y) = if x = y then 1 else 0)
    (hφ : ∀ w i x, HasDerivAt (fun t : ℝ => Φ (v + t • w) i x) (φ' w i x) 0)
    (hε : ∀ w i, HasDerivAt (fun t : ℝ => Λ (v + t • w) i) (ε' w i) 0)
    (hmin : IsLocalMin (fun v' => oepFockEnergy H₀ U (Φ v')) v)
    (hgap : ∀ i a, Λ v i - εvirt a ≠ 0) :
    ∀ x, ∑ y, oepKernel (fun i a x => Φ v i x * ψ a x) (Λ v) εvirt x y * v y =
      oepExchangeSource (fun i a x => Φ v i x * ψ a x) (Λ v) εvirt
        (oepHxElement U (Φ v) ψ) x := by
  sorry

end Coelestis.DFT
