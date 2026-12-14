import CoelestisStatements.QuantumDynamics.DiracFrenkel
import QM.ManyBody.HartreeFockAufbau
import QM.ManyBody.QuasiFree

/-!
# QD-06 · Time-dependent Hartree–Fock as Dirac–Frenkel on the Slater manifold (statement)

**Theory (Dirac 1930).** Restrict the time-dependent many-electron state to single Slater
determinants and choose its velocity by the Dirac–Frenkel principle (QD-04): the velocity lies in
the tangent space of the determinant manifold and the residual `i Ψ̇ − H Ψ` is orthogonal to that
tangent space. Then the one-particle density matrix of the determinant obeys the time-dependent
Hartree–Fock (TDHF) equation `i Ṗ = [F(P), P]`, where `P` is the orthogonal projector onto the
occupied orbitals and `F` the Fock matrix. The reason is short. The tangent space at a determinant
`Ψ` consists of the one-body excitations `Σ_ij X_ij c_i† c_j Ψ`; the density-matrix entries
`⟨Ψ, c_i† c_j Ψ⟩` see the velocity only through its overlaps with such excitations; so projecting
the exact velocity `−i H Ψ` onto the tangent space does not change the instantaneous density-matrix
velocity. The exact velocity of the density matrix is given by the first BBGKY equation, which
involves the two-body density matrix; at a determinant that factorizes (Wick), and the BBGKY
equation becomes `i Ṗ = [F(P), P]`.

**Setting.** A finite basis of `M` orthonormal spin orbitals, second quantization of the vendored
`lean_dft` library (as in MB-02, MB-03, MB-07, MF-02), `ħ = 1`.

* States lie in the fermionic Fock space `QM.ManyBody.Fock M`; `c_i† c_j` acts as
  `QM.ManyBody.creOp i ∘ QM.ManyBody.annOp j`.
* The Hamiltonian is `QM.ManyBody.ham h V = Σ_ij h_ij c_i† c_j + ½ Σ V_{ij,kl} c_i† c_j† c_l c_k`,
  assumed Hermitian as a matrix on the Fock space (hypothesis `(ham h V).IsHermitian`, as in
  lean_dft). No symmetry of the two-electron integrals beyond this is assumed.
* An `N`-electron determinant (`IsSlaterDet N Ψ`) is MB-07's form
  `Ψ = c · c†(φ₀) ⋯ c†(φ_{N-1})|vac⟩` with orthonormal orbitals `φ_a` and a phase `|c| = 1`.
* The tangent space `slaterTangent Ψ` is the complex span of the one-body excitations `c_i† c_j Ψ`.
  QD-06.1 and QD-06.2 show that at a determinant it is exactly the set of velocities of
  differentiable curves `t ↦ c(t) · c†(φ₀(t)) ⋯ c†(φ_{N-1}(t))|vac⟩` (the manifold of all, not
  necessarily normalized, determinants, a complex manifold), parametrized orthonormally at the base
  point.
* The density matrix is `γ = QM.ManyBody.rdm1 Ψ` with `γ_ij = ⟨Ψ, c_i† c_j Ψ⟩` (lean_dft
  convention); the projector onto the occupied orbitals is `P = γᵀ` (MB-07.1). The Fock matrix is
  lean_dft's `QM.ManyBody.fockMat h V γ`,
  `F_ab = h_ab + ½ Σ_ik (V_{ia,kb} + V_{ai,bk} − V_{ia,bk} − V_{ai,kb}) γ_ik`, the same matrix as in
  the stationary Hartree–Fock equation `[F, γᵀ] = 0` (MF-02.8), and the Hartree–Fock energy is
  `QM.ManyBody.hfEnergy h V γ`.
* `IsTDHFSolution h V a b γ`: on `[a, b]` every entry of `P(t) = γ(t)ᵀ` has derivative
  `Ṗ = −i (F(γ) P − P F(γ))`, that is `i Ṗ = [F(P), P]`.
* Dirac–Frenkel solutions are QD-04's `IsDiracFrenkelSolution` with tangent map `slaterTangent` and
  `H = ham h V` as a linear operator on the Fock space.

**Which formulation.** QD-06.3 is the projection form: for any complex subspace containing the
one-body excitations of `Ψ`, the Dirac–Frenkel velocity and the exact velocity `−i H Ψ` give the
same density-matrix velocity `γ̇_ij = ⟨Ψ̇, c_i† c_j Ψ⟩ + ⟨Ψ, c_i† c_j Ψ̇⟩` (`rdm1Velocity`). QD-06.4
is the BBGKY equation at a determinant. QD-06.5 is the main statement: a Dirac–Frenkel solution on
the Slater manifold that stays on it (a hypothesis) has a density matrix solving TDHF.

**Statements.**
* QD-06.1 `velocity_mem_slaterTangent`: for `N ≥ 1`, the velocity at `t₀` of a differentiable curve
  of determinants with orthonormal orbitals and nonzero prefactor at `t₀` lies in `slaterTangent`.
* QD-06.2 `exists_curve_of_mem_slaterTangent`: every vector of `slaterTangent` at a determinant is
  the velocity of a curve of determinants (orbitals `φ_k + t X φ_k`).
* QD-06.3 `rdm1Velocity_diracFrenkel`: the Dirac–Frenkel velocity reproduces the exact
  density-matrix velocity.
* QD-06.4 `exact_rdm1Velocity_slater`: at a determinant, the exact Schrödinger velocity moves
  `P = γᵀ` by `−i [F(γ), P]`.
* QD-06.5 `tdhf_of_diracFrenkel`: Dirac–Frenkel on the Slater manifold gives TDHF.
* QD-06.6 `diracFrenkel_slater_conserved`: along such a solution the Hartree–Fock energy
  `E_HF(γ(t))` is constant, and `γ(t)` stays a Hermitian idempotent of rank `N`.
* QD-06.7 `projector_tangent_iff`: for an idempotent `P`, `P δ + δ P = δ` iff `δ = [X, P]` for some
  `X` (the tangent space of the projector manifold; the TDHF velocity `[−i F, P]` is of this form).
* QD-06.8 `projector_tangent_hermitian`: for Hermitian `P` and Hermitian tangent `δ`, `X` can be
  chosen anti-Hermitian.
* QD-06.9 `tdhf_conserved`: any differentiable solution of the TDHF matrix equation conserves
  `E_HF(γ)` and `tr γ`.

**Not covered here.** Existence or uniqueness of TDHF or Dirac–Frenkel solutions; that a
Dirac–Frenkel solution starting at a determinant stays a determinant (assumed in QD-06.5 and
QD-06.6); preservation of idempotency, Hermiticity and rank by the bare TDHF matrix equation (in
QD-06.6 they come from the determinant hypothesis); the converse (a determinant curve whose density
matrix solves TDHF is a Dirac–Frenkel solution: it holds only up to a time-dependent phase);
spin-restricted TDHF; time-dependent external fields; linear response (TDHF/RPA, RS-09);
infinite-dimensional one-particle spaces; first-quantized wavefunctions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/QuantumDynamics/TDHartreeFock.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.

Catalogue id QD-06 (propositions QD-06.1–QD-06.9).
-/

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace
open Matrix QM.ManyBody Set

variable {M : ℕ}

/-- An `N`-electron Slater determinant in MB-07's form: `Ψ = c · c†(φ₀) ⋯ c†(φ_{N-1})|vac⟩` with
orthonormal orbitals `φ_a` and a phase `|c| = 1`. -/
def IsSlaterDet (N : ℕ) (Ψ : Fock M) : Prop :=
  ∃ Φ : Fin N → Fin M → ℂ, (∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ Ψ = c • WithLp.toLp 2 (strV Φ)

/-- The tangent space of the Slater manifold at `Ψ`: the complex span of the one-body excitations
`c_i† c_j Ψ`. -/
noncomputable def slaterTangent (Ψ : Fock M) : Submodule ℂ (Fock M) :=
  Submodule.span ℂ (Set.range fun p : Fin M × Fin M => creOp p.1 (annOp p.2 Ψ))

/-- The Hamiltonian `ham h V` as a linear operator on the Fock space. -/
noncomputable def hamLin (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : Fock M →ₗ[ℂ] Fock M :=
  ((toFockCLM (ham h V) : Fock M →L[ℂ] Fock M) : Fock M →ₗ[ℂ] Fock M)

/-- The velocity of the density matrix `γ_ij = ⟨Ψ, c_i† c_j Ψ⟩` when the state moves with velocity
`v`: `γ̇_ij = ⟨v, c_i† c_j Ψ⟩ + ⟨Ψ, c_i† c_j v⟩`. -/
noncomputable def rdm1Velocity (Ψ v : Fock M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => ⟪v, creOp i (annOp j Ψ)⟫_ℂ + ⟪Ψ, creOp i (annOp j v)⟫_ℂ

/-- **TDHF equation.** On `[a, b]` the transpose `P = γᵀ` (the projector onto the occupied
orbitals in lean_dft's convention) has entrywise derivative `Ṗ = −i (F(γ) P − P F(γ))`, i.e.
`i Ṗ = [F, P]`. -/
def IsTDHFSolution (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b : ℝ) (γ : ℝ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => (γ s)ᵀ i j)
    ((-(Complex.I • (fockMat h V (γ t) * (γ t)ᵀ - (γ t)ᵀ * fockMat h V (γ t)))) i j) (Icc a b) t

/-- **QD-06.1 (velocities of determinant curves are tangent).** Let `t ↦ c(t)` and the orbitals
`t ↦ φ_k(t)` be differentiable at `t₀`, with `φ_k(t₀)` orthonormal, `c(t₀) ≠ 0` and `N ≥ 1`. If
the curve of determinants `c(t) · c†(φ₀(t)) ⋯ c†(φ_{N-1}(t))|vac⟩` has velocity `v` at `t₀`, then
`v` lies in the span of the one-body excitations of the determinant at `t₀`. -/
theorem velocity_mem_slaterTangent {N : ℕ} (hN : 0 < N) {Φ : ℝ → Fin N → Fin M → ℂ}
    {Φ' : Fin N → Fin M → ℂ} {c : ℝ → ℂ} {c' : ℂ} {t₀ : ℝ}
    (hΦ : ∀ k j, HasDerivAt (fun t => Φ t k j) (Φ' k j) t₀) (hc : HasDerivAt c c' t₀)
    (hc0 : c t₀ ≠ 0) (hOrth : ∀ a b, star (Φ t₀ a) ⬝ᵥ Φ t₀ b = if a = b then 1 else 0) {v : Fock M}
    (hv : HasDerivAt (fun t => c t • WithLp.toLp 2 (strV (Φ t))) v t₀) :
    v ∈ slaterTangent (c t₀ • WithLp.toLp 2 (strV (Φ t₀))) := by
  sorry

/-- **QD-06.2 (every tangent vector is a velocity).** For any orbitals `φ_k` and any `c`, every
`w` in the span of the one-body excitations of `Ψ = c · c†(φ₀) ⋯ c†(φ_{N-1})|vac⟩` is the
velocity at `t = 0` of a curve of determinants `c · c†(φ₀(t)) ⋯ c†(φ_{N-1}(t))|vac⟩` with
differentiable orbitals and `φ_k(0) = φ_k`. -/
theorem exists_curve_of_mem_slaterTangent {N : ℕ} (Φ₀ : Fin N → Fin M → ℂ) (c : ℂ) {w : Fock M}
    (hw : w ∈ slaterTangent (c • WithLp.toLp 2 (strV Φ₀))) :
    ∃ Φ : ℝ → Fin N → Fin M → ℂ, Φ 0 = Φ₀ ∧ (∀ k j, Differentiable ℝ fun t => Φ t k j) ∧
      HasDerivAt (fun t => c • WithLp.toLp 2 (strV (Φ t))) w 0 := by
  sorry

/-- **QD-06.3 (Dirac–Frenkel reproduces the exact density-matrix velocity).** Let `T` be a complex
subspace containing every one-body excitation `c_i† c_j Ψ`. If `v ∈ T` satisfies the Dirac–Frenkel
condition at `Ψ` (so `v = −i P_T H Ψ`, QD-04.1), then `v` and the exact velocity `−i H Ψ` move the
density matrix in the same way. -/
theorem rdm1Velocity_diracFrenkel (T : Submodule ℂ (Fock M)) (H : Fock M →ₗ[ℂ] Fock M)
    {Ψ v : Fock M} (hT : ∀ i j, creOp i (annOp j Ψ) ∈ T) (hv : v ∈ T)
    (hDF : DiracFrenkel (T.restrictScalars ℝ) H Ψ v) :
    rdm1Velocity Ψ v = rdm1Velocity Ψ (-(Complex.I • H Ψ)) := by
  sorry

/-- **QD-06.4 (BBGKY at a determinant).** For a Hermitian Hamiltonian `ham h V` and an `N`-electron
determinant `Ψ` with density matrix `γ`, the exact Schrödinger velocity `−i H Ψ` moves `P = γᵀ` by
`Ṗ = −i (F(γ) P − P F(γ))`. -/
theorem exact_rdm1Velocity_slater {N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hH : (ham h V).IsHermitian) {Ψ : Fock M}
    (hΨ : IsSlaterDet N Ψ) :
    (rdm1Velocity Ψ (-(Complex.I • hamLin h V Ψ)))ᵀ =
      -(Complex.I • (fockMat h V (rdm1 Ψ) * (rdm1 Ψ)ᵀ - (rdm1 Ψ)ᵀ * fockMat h V (rdm1 Ψ))) := by
  sorry

/-- **QD-06.5 (TDHF from Dirac–Frenkel).** For a Hermitian Hamiltonian `ham h V`, let `Ψ` be a
Dirac–Frenkel solution on `[a, b]` with tangent spaces `slaterTangent` that is an `N`-electron
determinant at every time. Then its density matrix `γ(t)` solves the TDHF equation
`i Ṗ = [F(γ), P]`, `P = γᵀ`, on `[a, b]`. -/
theorem tdhf_of_diracFrenkel {N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hH : (ham h V).IsHermitian) {a b : ℝ}
    {Ψ Ψ' : ℝ → Fock M} (hsol : IsDiracFrenkelSolution slaterTangent (hamLin h V) a b Ψ Ψ')
    (hdet : ∀ t ∈ Icc a b, IsSlaterDet N (Ψ t)) :
    IsTDHFSolution h V a b (fun t => rdm1 (Ψ t)) := by
  sorry

/-- **QD-06.6 (conservation along Dirac–Frenkel TDHF).** Under the hypotheses of QD-06.5, for
every `t ∈ [a, b]` the Hartree–Fock energy is conserved, `E_HF(γ(t)) = E_HF(γ(a))`, and `γ(t)` is
a Hermitian idempotent of rank `N`. -/
theorem diracFrenkel_slater_conserved {N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hH : (ham h V).IsHermitian) {a b : ℝ}
    {Ψ Ψ' : ℝ → Fock M} (hsol : IsDiracFrenkelSolution slaterTangent (hamLin h V) a b Ψ Ψ')
    (hdet : ∀ t ∈ Icc a b, IsSlaterDet N (Ψ t)) :
    ∀ t ∈ Icc a b, hfEnergy h V (rdm1 (Ψ t)) = hfEnergy h V (rdm1 (Ψ a)) ∧
      (rdm1 (Ψ t))ᴴ = rdm1 (Ψ t) ∧ rdm1 (Ψ t) * rdm1 (Ψ t) = rdm1 (Ψ t) ∧
      (rdm1 (Ψ t)).rank = N := by
  sorry

/-- **QD-06.7 (tangent space of the projector manifold).** For an idempotent matrix `P`, a matrix
`δ` satisfies `P δ + δ P = δ` (the linearization of `P² = P`) iff `δ = X P − P X` for some `X`. -/
theorem projector_tangent_iff {P δ : Matrix (Fin M) (Fin M) ℂ} (hP : P * P = P) :
    P * δ + δ * P = δ ↔ ∃ X : Matrix (Fin M) (Fin M) ℂ, δ = X * P - P * X := by
  sorry

/-- **QD-06.8 (Hermitian tangent vectors).** For a Hermitian idempotent `P` and a Hermitian `δ` with
`P δ + δ P = δ`, there is an anti-Hermitian `X` (`Xᴴ = −X`) with `δ = X P − P X`. -/
theorem projector_tangent_hermitian {P δ : Matrix (Fin M) (Fin M) ℂ} (hP : P * P = P)
    (hPH : Pᴴ = P) (hδ : δᴴ = δ) (htan : P * δ + δ * P = δ) :
    ∃ X : Matrix (Fin M) (Fin M) ℂ, Xᴴ = -X ∧ δ = X * P - P * X := by
  sorry

/-- **QD-06.9 (conservation laws of the TDHF equation).** Every solution `γ` of the TDHF matrix
equation on `[a, b]` conserves the Hartree–Fock energy and the trace (electron number):
`E_HF(γ(t)) = E_HF(γ(a))` and `tr γ(t) = tr γ(a)`. No Hermiticity is assumed. -/
theorem tdhf_conserved (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) {a b : ℝ} {γ : ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hsol : IsTDHFSolution h V a b γ) :
    ∀ t ∈ Icc a b, hfEnergy h V (γ t) = hfEnergy h V (γ a) ∧ (γ t).trace = (γ a).trace := by
  sorry

end Coelestis.QuantumDynamics
