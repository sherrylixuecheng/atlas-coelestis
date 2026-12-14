import Mathlib

/-!
# RS-08 · Coupled-perturbed Hartree–Fock equations (statement)

**Theory.** A closed-shell Hartree–Fock (RHF) calculation is perturbed by a one-electron operator
`λ V` (an electric field, a nuclear displacement in a fixed basis, …). The Fock matrix
`F(λ, D) = h + λ V + G(D)` depends on the perturbation directly and through the density matrix,
so the first-order change of the orbitals is not given by uncoupled perturbation theory but by the
*coupled-perturbed Hartree–Fock* (CPHF) equations (Stevens, Pitzer and Lipscomb 1963; Gerratt and
Mills 1968). In canonical molecular orbitals of the unperturbed problem, with occupied `i, j`,
virtual `a, b`, orbital energies `ε` and the first-order occupied–virtual orbital mixing
coefficients `U_ai`,

  `(ε_a − ε_i) U_ai + Σ_bj [4 (ai|bj) − (ab|ij) − (aj|ib)] U_bj = −V_ai`,

that is `(A + B) U = −V_vo`, where `A + B` is the real (singlet) orbital Hessian, the RPA matrix
sum of RS-09 and the real stability matrix of MF-07. The first derivative of the energy needs no
orbital response (Hellmann–Feynman theorem for a variational wave function, the first case of
Wigner's `2n + 1` rule): `dE/dλ = 2 Σ_pq D_pq V_pq`.

**Setting.** Real, finite, orthonormal one-electron basis (a finite type `n`), real symmetric
matrices. Two-electron integrals `eri p q r s = (pq|rs)` in chemists' notation are an arbitrary
real tensor with the permutational symmetries of real orbitals, `(pq|rs) = (qp|rs) = (rs|pq)`
(`IsRealERI`; positivity is not assumed). For a spin-summed closed-shell description, `D` is the
density matrix of one spin, `D = C_occ C_occᵀ`, and

* `rhfTwoElectron eri D = G(D)`, `G(D)_pq = Σ_rs D_rs (2 (pq|rs) − (pr|qs))` (Coulomb minus
  exchange);
* `rhfFock h V eri λ D = h + λ V + G(D)`, the Fock matrix of the perturbed problem;
* `rhfEnergy h V eri λ D = Σ_pq D_pq (2 (h + λ V)_pq + G(D)_pq)`, the RHF electronic energy
  `2 tr(h_λ D) + tr(G(D) D)`;
* `IsRHFSolution F D N`: `D` is a symmetric idempotent matrix of trace `N` commuting with `F`,
  the density-matrix form of the HF equations (`D² = D`, `tr D = N`, `[F, D] = 0`).

For the CPHF equations the basis is the canonical MO basis of the unperturbed problem, indexed by
`o ⊕ v` (occupied orbitals `o`, virtual orbitals `v`): the unperturbed density is
`occProj = diag(1_o, 0_v)` and the unperturbed Fock matrix is `diagonal ε`. The response is
parametrized by occupied–virtual rotations: `ovDensity U` is the symmetric matrix with
`vo` block `U_ai`, `ov` block `U_ai` (transposed) and zero diagonal blocks, which is
`dD = [κ, D]`-type for the antisymmetric rotation generator with `κ_ai = U_ai`. `voBlock X` reads
off `X_ai`. `cphfMatrix ε eri` is the orbital Hessian
`(A + B)_{ai,bj} = δ_ab δ_ij (ε_a − ε_i) + 4 (ai|bj) − (ab|ij) − (aj|ib)`.

The HF family is a function `λ ↦ D(λ)`, differentiable at `0` entry by entry with derivative
`D'`, such that `D(λ)` solves the HF equations for `F(λ, D(λ))` for all `λ` near `0`. This is
assumed, not derived: its existence near `λ = 0` follows from the implicit function theorem when
the Hessian is nonsingular, which is not formalized here.

**Statements.**
* RS-08.1 `linearizedRHF_iff_cphf`: for a symmetric `X`, the HF conditions linearized at the
  reference (`X = X D₀ + D₀ X` from `D² = D`, and `[V + G(X), D₀] + [F₀, X] = 0` from
  `[F, D] = 0`) hold iff `X = ovDensity (voBlock X)` and `(A + B) (voBlock X) = −voBlock V`.
  The CPHF system is exactly the first-order HF equation.
* RS-08.2 `rhf_density_derivative_cphf`: the derivative `D'` of a differentiable family of RHF
  solutions through the canonical reference satisfies the CPHF equations: `D'` has only
  occupied–virtual blocks, and `U = voBlock D'` solves `(A + B) U = −V_vo`.
* RS-08.3 `cphf_solution_unique`: if the orbital Hessian is nonsingular, the CPHF system has the
  unique solution `U = −(A + B)⁻¹ V_vo`.
* RS-08.4 `rhf_density_derivative_eq`: consequently, for a nonsingular Hessian the first-order
  density response of every such family is `ovDensity (−(A + B)⁻¹ V_vo)`; it is determined by the
  unperturbed solution alone.
* RS-08.5 `hasDerivAt_rhfEnergy`: Hellmann–Feynman / first-order `2n + 1` rule: along any
  differentiable family of symmetric idempotents `D(λ)` that satisfies `[F, D] = 0` at `λ₀`,
  `dE(λ, D(λ))/dλ = 2 Σ_pq D(λ₀)_pq V_pq` at `λ₀`; the orbital response `D'` drops out.

**Hypotheses.** `IsRealERI` (needed for the symmetric form `4 (ai|bj) − …`, for the symmetry of
`G(X)` and for the energy derivative); `V` symmetric (RS-08.1, .2, .4); canonical reference
(`D(0) = occProj`, `F(0, occProj) = diagonal ε`; RS-08.2, .4). No orbital-energy gap is assumed:
uniqueness is stated under the weaker hypothesis that `A + B` is nonsingular, which holds in
particular when `A + B` is positive definite (strict real stability, MF-07), e.g. when the gap
`ε_a − ε_i` dominates the two-electron terms. RS-08.5 needs no canonical basis, trace condition or
symmetry of `V`.

**Not covered.** Existence of a differentiable family of HF solutions (implicit function theorem);
complex or magnetic (imaginary) perturbations, where the response involves `A − B`; open-shell
and UHF; triplet perturbations; non-orthogonal and perturbation-dependent basis sets (no overlap
derivative, no Pulay terms; for geometric derivatives the basis is held fixed); higher-order CPHF
equations and the `2n + 1` rule beyond first order; DFT (coupled-perturbed Kohn–Sham). RS-04 (an
exact eigenvalue in a finite-field) is not reused: its setting is the exact ground state, not a
Hartree–Fock energy.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Response/CoupledPerturbedHF.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id RS-08
(propositions RS-08.1–RS-08.5).
-/

namespace Coelestis.Response

open Matrix Filter
open scoped Topology

section General

variable {n : Type*} [Fintype n]

/-- Real two-electron integrals `eri p q r s = (pq|rs)` with the permutational symmetries of real
orbitals, `(pq|rs) = (qp|rs)` and `(pq|rs) = (rs|pq)`. -/
def IsRealERI (eri : n → n → n → n → ℝ) : Prop :=
  ∀ p q r s, eri p q r s = eri q p r s ∧ eri p q r s = eri r s p q

/-- The closed-shell two-electron Fock matrix `G(D)_pq = Σ_rs D_rs (2 (pq|rs) − (pr|qs))`. -/
def rhfTwoElectron (eri : n → n → n → n → ℝ) (D : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun p q => ∑ r, ∑ s, D r s * (2 * eri p q r s - eri p r q s)

/-- The Fock matrix of the perturbed problem, `F(λ, D) = h + λ V + G(D)`. -/
def rhfFock (h V : Matrix n n ℝ) (eri : n → n → n → n → ℝ) (t : ℝ) (D : Matrix n n ℝ) :
    Matrix n n ℝ :=
  h + t • V + rhfTwoElectron eri D

/-- The closed-shell HF energy `E(λ, D) = Σ_pq D_pq (2 (h + λ V)_pq + G(D)_pq)`. -/
def rhfEnergy (h V : Matrix n n ℝ) (eri : n → n → n → n → ℝ) (t : ℝ) (D : Matrix n n ℝ) : ℝ :=
  ∑ p, ∑ q, D p q * (2 * (h + t • V) p q + rhfTwoElectron eri D p q)

/-- `D` solves the closed-shell HF equations for the Fock matrix `F` with `N` doubly occupied
orbitals: `D` is symmetric, `D² = D`, `tr D = N` and `F D = D F`. -/
structure IsRHFSolution (F D : Matrix n n ℝ) (N : ℕ) : Prop where
  symm : D.IsSymm
  idem : D * D = D
  trace_eq : D.trace = N
  comm : F * D = D * F

end General

section Blocks

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The unperturbed density in its canonical MO basis, `diag(1_o, 0_v)`. -/
def occProj : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  Matrix.fromBlocks 1 0 0 0

/-- The virtual–occupied block `X_ai` of a matrix in the MO basis. -/
def voBlock (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) : v × o → ℝ :=
  fun ai => X (Sum.inr ai.1) (Sum.inl ai.2)

/-- The symmetric density response of the occupied–virtual rotation `U`: `vo` block `U_ai`,
`ov` block its transpose, zero `oo` and `vv` blocks. -/
def ovDensity (U : v × o → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun i a => U (a, i)) (Matrix.of fun a i => U (a, i)) 0

/-- The real (singlet) orbital Hessian of closed-shell HF,
`(A + B)_{ai,bj} = δ_ab δ_ij (ε_a − ε_i) + 4 (ai|bj) − (ab|ij) − (aj|ib)`. -/
def cphfMatrix (ε : o ⊕ v → ℝ) (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix (v × o) (v × o) ℝ :=
  Matrix.diagonal (fun ai => ε (Sum.inr ai.1) - ε (Sum.inl ai.2)) +
    Matrix.of fun ai bj =>
      4 * eri (Sum.inr ai.1) (Sum.inl ai.2) (Sum.inr bj.1) (Sum.inl bj.2) -
        eri (Sum.inr ai.1) (Sum.inr bj.1) (Sum.inl ai.2) (Sum.inl bj.2) -
        eri (Sum.inr ai.1) (Sum.inl bj.2) (Sum.inl ai.2) (Sum.inr bj.1)

/-- **RS-08.1 · CPHF equations are the linearized HF equations.** In the canonical MO basis of
the reference (`D₀ = occProj`, `F₀ = diagonal ε`), a symmetric first-order density `X` satisfies
the linearized idempotency `X = X D₀ + D₀ X` and the linearized commutator equation
`[V + G(X), D₀] + [F₀, X] = 0` iff it is a pure occupied–virtual rotation whose amplitudes
`U = voBlock X` solve `(A + B) U = −V_vo`. -/
theorem linearizedRHF_iff_cphf (ε : o ⊕ v → ℝ) (V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hERI : IsRealERI eri) (hV : V.IsSymm)
    (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) (hX : X.IsSymm) :
    (X = X * occProj + occProj * X ∧
        (V + rhfTwoElectron eri X) * occProj - occProj * (V + rhfTwoElectron eri X) +
          (diagonal ε * X - X * diagonal ε) = 0) ↔
      (X = ovDensity (voBlock X) ∧ cphfMatrix ε eri *ᵥ voBlock X = -voBlock V) := by
  sorry

/-- **RS-08.2 · Differentiating the HF equations gives the CPHF equations.** Let `λ ↦ D(λ)` be
differentiable at `0` (entrywise, derivative `D'`), with `D(λ)` an RHF solution of
`F(λ, D(λ)) = h + λ V + G(D(λ))` for all `λ` near `0`, through the canonical reference
(`D(0) = occProj`, `F(0, occProj) = diagonal ε`). Then `D'` is a pure occupied–virtual rotation
and `U = voBlock D'` solves `(ε_a − ε_i) U_ai + Σ_bj [4 (ai|bj) − (ab|ij) − (aj|ib)] U_bj = −V_ai`.
-/
theorem rhf_density_derivative_cphf (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (N : ℕ)
    (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ) (D' : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (hERI : IsRealERI eri) (hV : V.IsSymm)
    (hDiff : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) 0)
    (hHF : ∀ᶠ t in 𝓝 0, IsRHFSolution (rhfFock h V eri t (D t)) (D t) N)
    (hRef : D 0 = occProj) (hCanon : rhfFock h V eri 0 occProj = diagonal ε) :
    D' = ovDensity (voBlock D') ∧ cphfMatrix ε eri *ᵥ voBlock D' = -voBlock V := by
  sorry

/-- **RS-08.3 · Unique solution of the CPHF system.** If the orbital Hessian `A + B` is
nonsingular, `U` solves `(A + B) U = −V_vo` iff `U = −(A + B)⁻¹ V_vo`. -/
theorem cphf_solution_unique (ε : o ⊕ v → ℝ) (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (hDet : (cphfMatrix ε eri).det ≠ 0) (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (U : v × o → ℝ) :
    cphfMatrix ε eri *ᵥ U = -voBlock V ↔ U = -((cphfMatrix ε eri)⁻¹ *ᵥ voBlock V) := by
  sorry

/-- **RS-08.4 · The first-order density response is determined by the reference.** Under the
hypotheses of RS-08.2 and a nonsingular orbital Hessian, the derivative of the density of every
differentiable family of RHF solutions is `D' = ovDensity (−(A + B)⁻¹ V_vo)`. -/
theorem rhf_density_derivative_eq (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (N : ℕ)
    (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ) (D' : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (hERI : IsRealERI eri) (hV : V.IsSymm)
    (hDiff : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) 0)
    (hHF : ∀ᶠ t in 𝓝 0, IsRHFSolution (rhfFock h V eri t (D t)) (D t) N)
    (hRef : D 0 = occProj) (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (hDet : (cphfMatrix ε eri).det ≠ 0) :
    D' = ovDensity (-((cphfMatrix ε eri)⁻¹ *ᵥ voBlock V)) := by
  sorry

end Blocks

/-- **RS-08.5 · First energy derivative without orbital response (Hellmann–Feynman).** Let
`λ ↦ D(λ)` be differentiable at `λ₀` (entrywise, derivative `D'`), symmetric and idempotent for
all `λ` near `λ₀`, and let `D(λ₀)` commute with its Fock matrix `F(λ₀, D(λ₀))`. Then the HF energy
along the family has derivative `dE/dλ (λ₀) = 2 Σ_pq D(λ₀)_pq V_pq`, which does not involve `D'`.
-/
theorem hasDerivAt_rhfEnergy {n : Type*} [Fintype n] (h V : Matrix n n ℝ)
    (eri : n → n → n → n → ℝ) (hERI : IsRealERI eri)
    (D : ℝ → Matrix n n ℝ) (D' : Matrix n n ℝ) (t₀ : ℝ)
    (hDiff : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) t₀)
    (hProj : ∀ᶠ t in 𝓝 t₀, (D t).IsSymm ∧ D t * D t = D t)
    (hComm : rhfFock h V eri t₀ (D t₀) * D t₀ = D t₀ * rhfFock h V eri t₀ (D t₀)) :
    HasDerivAt (fun t => rhfEnergy h V eri t (D t)) (2 * ∑ p, ∑ q, D t₀ p q * V p q) t₀ := by
  sorry

end Coelestis.Response
