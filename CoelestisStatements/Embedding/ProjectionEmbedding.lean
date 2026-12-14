import Mathlib.Analysis.Matrix.Spectrum

/-!
# EM-09 · Projection-based embedding: level-shift exactness (statement)

**Theory (Manby, Stella, Goodpaster & Miller 2012).** In projection-based embedding the orbitals
of a molecule are split into an active subsystem `A` and an environment `B`. The occupied orbitals
of the environment are kept out of the active calculation by adding a large multiple of their
projector to the Fock operator: the active orbitals are obtained from the level-shifted operator
`F_μ = F + μ P_B`. This file states the linear-algebra facts that make the level shift exact:

1. `range P_B` (the occupied environment space) is invariant under `F_μ` (EM-09.1), and on it the
   eigenvalues of `F` are shifted up by exactly `μ` (EM-09.2);
2. for every `μ`, `F_μ` splits into the active block `(1 − P_B) F (1 − P_B)` and the shifted
   environment block `P_B (F + μ) P_B` (EM-09.3), and on `ker P_B` (the orbitals orthogonal to the
   environment) the eigenproblem of `F_μ` is exactly that of `(1 − P_B) F (1 − P_B)` (EM-09.4);
3. once `μ > ε_occ − λ_min(F)`, every eigenvector of `F_μ` with eigenvalue `≤ ε_occ` lies in the
   active space and is an eigenvector of `(1 − P_B) F (1 − P_B)` with the same eigenvalue, and
   conversely (EM-09.5). Here `ε_occ` is any energy up to which the active orbitals are wanted
   (typically the highest occupied active orbital energy) and `λ_min(F)` is the lowest eigenvalue of
   `F`. So the environment orbitals are pushed above every active orbital of energy `≤ ε_occ`, and
   aufbau filling of `F_μ` up to `ε_occ` picks exactly the active orbitals.

**Setting.** Finite-dimensional, an orthonormal orbital basis indexed by a finite type `n`, matrix
entries real or complex (`𝕜` with `RCLike 𝕜`). `F` is a Hermitian Fock-like matrix (Hartree–Fock or
Kohn–Sham, for a fixed density; no self-consistency). `P` is the projector onto the occupied
environment orbitals; only idempotency (`P * P = P`) is used, so the statements hold in particular
for the orthogonal (Hermitian) projector. **Assumption:** `P` commutes with `F`,
i.e. `range P` is spanned by eigenvectors of `F` (the environment orbitals are canonical orbitals of
`F`, or span an `F`-invariant subspace). The shift `μ` is real. The level-shifted operator is
`projectionLevelShift F P μ = F + μ P`.

**Not covered here.** The general case in which `P_B` does *not* commute with `F` (localized
environment orbitals cut out of the occupied space), where the level shift is exact only in the
limit `μ → ∞` (or with the Huzinaga form `F − F P − P F`); the DFT-in-DFT energy expression, the
embedding potential and the non-additive exchange–correlation and kinetic terms; self-consistency
of the embedded calculation; the partition of the occupied space by orbital localization; the
correlated (wavefunction-in-DFT) step. The bound on `μ` is sufficient, not sharp
(`μ > ε_occ − λ_min(F|range P)` would do).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Embedding/ProjectionEmbedding.lean` under the same names. Catalogue
id EM-09 (propositions EM-09.1 to EM-09.5).
-/

namespace Coelestis.Embedding

open Matrix

/-- The level-shifted Fock operator `F_μ = F + μ P` of projection-based embedding: `F` is the Fock
matrix, `P` the projector onto the occupied environment orbitals, `μ` the level shift. -/
noncomputable def projectionLevelShift {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (F P : Matrix n n 𝕜) (μ : ℝ) : Matrix n n 𝕜 :=
  F + (μ : 𝕜) • P

/-- **EM-09.1 · The environment space is invariant under the level-shifted operator.** If `P` is a
projector commuting with `F`, then `F_μ = F + μ P` maps every vector `v` of `range P` (`P v = v`)
back into `range P`. -/
theorem levelShift_env_invariant {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (F P : Matrix n n 𝕜) (hPP : P * P = P) (hComm : Commute F P) (μ : ℝ) (v : n → 𝕜)
    (hv : P *ᵥ v = v) :
    P *ᵥ (projectionLevelShift F P μ *ᵥ v) = projectionLevelShift F P μ *ᵥ v := by
  sorry

/-- **EM-09.2 · Environment orbital energies are shifted by exactly `μ`.** For a vector `v` in the
environment space (`P v = v`), `v` is an eigenvector of `F_μ` with eigenvalue `ε + μ` if and only if
it is an eigenvector of `F` with eigenvalue `ε`. -/
theorem levelShift_env_eigen {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (F P : Matrix n n 𝕜) (μ ε : ℝ) (v : n → 𝕜) (hv : P *ᵥ v = v) :
    projectionLevelShift F P μ *ᵥ v = ((ε + μ : ℝ) : 𝕜) • v ↔ F *ᵥ v = (ε : 𝕜) • v := by
  sorry

/-- **EM-09.3 · Block decomposition of the level-shifted operator.** For a projector `P` commuting
with `F` and every shift `μ`, `F_μ` is the sum of the active block `(1 − P) F (1 − P)` and the
shifted environment block `P (F + μ) P`. -/
theorem levelShift_block_decomposition {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hPP : P * P = P) (hComm : Commute F P) (μ : ℝ) :
    projectionLevelShift F P μ = (1 - P) * F * (1 - P) + P * (F + (μ : 𝕜) • 1) * P := by
  sorry

/-- **EM-09.4 · The active-space eigenproblem is `(1 − P) F (1 − P)`, for every `μ`.** For a vector
`v` orthogonal to the environment (`P v = 0`), `v` is an eigenvector of `F_μ` with eigenvalue `λ` if
and only if it is an eigenvector of the projected Fock operator `(1 − P) F (1 − P)` with the same
eigenvalue. -/
theorem levelShift_active_eigen {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (F P : Matrix n n 𝕜) (hComm : Commute F P) (μ lam : ℝ) (v : n → 𝕜) (hv : P *ᵥ v = 0) :
    projectionLevelShift F P μ *ᵥ v = (lam : 𝕜) • v ↔
      ((1 - P) * F * (1 - P)) *ᵥ v = (lam : 𝕜) • v := by
  sorry

/-- **EM-09.5 · A large level shift pushes the environment above the active orbitals.** Let `F` be
Hermitian with lowest eigenvalue `λ_min = ⨅ i, eigenvalues i`, `P` a projector commuting with `F`,
and `μ > ε_occ − λ_min`. Then for every `λ ≤ ε_occ`, a vector `v` is an eigenvector of `F_μ` with
eigenvalue `λ` if and only if it lies in the active space (`P v = 0`) and is an eigenvector of
`(1 − P) F (1 − P)` with eigenvalue `λ`. -/
theorem levelShift_low_orbitals_active {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hF : F.IsHermitian) (hPP : P * P = P)
    (hComm : Commute F P) (εocc μ : ℝ) (hμ : εocc - ⨅ i, hF.eigenvalues i < μ) (lam : ℝ)
    (hlam : lam ≤ εocc) (v : n → 𝕜) :
    projectionLevelShift F P μ *ᵥ v = (lam : 𝕜) • v ↔
      P *ᵥ v = 0 ∧ ((1 - P) * F * (1 - P)) *ᵥ v = (lam : 𝕜) • v := by
  sorry

end Coelestis.Embedding
