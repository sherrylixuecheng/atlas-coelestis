import Mathlib.Analysis.Matrix.Spectrum

/-!
# EM-09 · Projection-based embedding: level-shift exactness (proof)

Proofs of the statements in `CoelestisStatements/Embedding/ProjectionEmbedding.lean`, under the same
names: for a Hermitian Fock matrix `F` and an orthogonal projector `P` onto the occupied environment
orbitals with `F P = P F`, the level-shifted operator `F_μ = F + μ P` (Manby et al. 2012) leaves the
environment space invariant with energies shifted by `μ`, reduces to `(1 − P) F (1 − P)` on the
active space for every `μ`, and for `μ > ε_occ − λ_min(F)` has no environment component in any
eigenvector of energy `≤ ε_occ`.

**Proof sketch.**

1. `F_μ v = F v + μ P v`. For `P v = v`: `P F_μ v = F P v + μ P P v = F_μ v` (EM-09.1), and
   `F_μ v = F v + μ v`, so `F_μ v = (ε + μ) v ↔ F v = ε v` (EM-09.2).
2. Expand `(1 − P) F (1 − P) + P (F + μ) P` using `P F = F P` and `P² = P`: the cross terms cancel
   and `F + μ P` remains (EM-09.3). For `P v = 0`: `F_μ v = F v` and
   `(1 − P) F (1 − P) v = F v − P F v = F v − F P v = F v` (EM-09.4).
3. If `F_μ v = λ v`, then `w = P v` satisfies `F_μ w = λ w` (`F_μ` commutes with `P`), i.e.
   `F w = (λ − μ) w`. If `w ≠ 0`, `λ − μ` is in the real spectrum of `F`, which is the range of its
   eigenvalues, so `λ − μ ≥ λ_min`, contradicting `λ ≤ ε_occ < μ + λ_min`. Hence `P v = 0` and
   EM-09.4 applies (EM-09.5).

Catalogue id EM-09 (propositions EM-09.1 to EM-09.5).
-/

namespace Coelestis.Embedding

open Matrix

/-- The level-shifted Fock operator `F_μ = F + μ P` of projection-based embedding: `F` is the Fock
matrix, `P` the projector onto the occupied environment orbitals, `μ` the level shift. -/
noncomputable def projectionLevelShift {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (F P : Matrix n n 𝕜) (μ : ℝ) : Matrix n n 𝕜 :=
  F + (μ : 𝕜) • P

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma shift_mulVec (F P : Matrix n n 𝕜) (μ : ℝ) (v : n → 𝕜) :
    projectionLevelShift F P μ *ᵥ v = F *ᵥ v + (μ : 𝕜) • (P *ᵥ v) := by
  rw [projectionLevelShift, add_mulVec, smul_mulVec]

private lemma mem_spectrum_of_eigen {F : Matrix n n 𝕜} {c : ℝ} {w : n → 𝕜} (hw : w ≠ 0)
    (hFw : F *ᵥ w = (c : 𝕜) • w) : c ∈ spectrum ℝ F := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, hFw,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), sub_self]

end Helpers

/-- **EM-09.1 · The environment space is invariant under the level-shifted operator.** If `P` is a
projector commuting with `F`, then `F_μ = F + μ P` maps every vector `v` of `range P` (`P v = v`)
back into `range P`. -/
theorem levelShift_env_invariant {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (F P : Matrix n n 𝕜) (hPP : P * P = P) (hComm : Commute F P) (μ : ℝ) (v : n → 𝕜)
    (hv : P *ᵥ v = v) :
    P *ᵥ (projectionLevelShift F P μ *ᵥ v) = projectionLevelShift F P μ *ᵥ v := by
  rw [shift_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hPP, ← hComm.eq,
    ← mulVec_mulVec, hv]

/-- **EM-09.2 · Environment orbital energies are shifted by exactly `μ`.** For a vector `v` in the
environment space (`P v = v`), `v` is an eigenvector of `F_μ` with eigenvalue `ε + μ` if and only if
it is an eigenvector of `F` with eigenvalue `ε`. -/
theorem levelShift_env_eigen {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (F P : Matrix n n 𝕜) (μ ε : ℝ) (v : n → 𝕜) (hv : P *ᵥ v = v) :
    projectionLevelShift F P μ *ᵥ v = ((ε + μ : ℝ) : 𝕜) • v ↔ F *ᵥ v = (ε : 𝕜) • v := by
  rw [shift_mulVec, hv, RCLike.ofReal_add, add_smul]
  exact add_left_inj _

/-- **EM-09.3 · Block decomposition of the level-shifted operator.** For a projector `P` commuting
with `F` and every shift `μ`, `F_μ` is the sum of the active block `(1 − P) F (1 − P)` and the
shifted environment block `P (F + μ) P`. -/
theorem levelShift_block_decomposition {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (F P : Matrix n n 𝕜) (hPP : P * P = P) (hComm : Commute F P) (μ : ℝ) :
    projectionLevelShift F P μ = (1 - P) * F * (1 - P) + P * (F + (μ : 𝕜) • 1) * P := by
  have hPF : P * F = F * P := hComm.eq.symm
  rw [projectionLevelShift]
  simp only [sub_mul, mul_sub, one_mul, mul_one, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    hPP, hPF]
  rw [mul_assoc F P P, hPP]
  abel

section Helpers2

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

private lemma active_mulVec (F P : Matrix n n 𝕜) (hComm : Commute F P) (μ : ℝ) (v : n → 𝕜)
    (hv : P *ᵥ v = 0) :
    projectionLevelShift F P μ *ᵥ v = F *ᵥ v ∧ ((1 - P) * F * (1 - P)) *ᵥ v = F *ᵥ v := by
  refine ⟨by rw [shift_mulVec, hv, smul_zero, add_zero], ?_⟩
  rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hv, sub_zero, sub_mul, one_mul, sub_mulVec,
    ← hComm.eq, ← mulVec_mulVec, hv, mulVec_zero, sub_zero]

end Helpers2

/-- **EM-09.4 · The active-space eigenproblem is `(1 − P) F (1 − P)`, for every `μ`.** For a vector
`v` orthogonal to the environment (`P v = 0`), `v` is an eigenvector of `F_μ` with eigenvalue `λ` if
and only if it is an eigenvector of the projected Fock operator `(1 − P) F (1 − P)` with the same
eigenvalue. -/
theorem levelShift_active_eigen {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (F P : Matrix n n 𝕜) (hComm : Commute F P) (μ lam : ℝ) (v : n → 𝕜) (hv : P *ᵥ v = 0) :
    projectionLevelShift F P μ *ᵥ v = (lam : 𝕜) • v ↔
      ((1 - P) * F * (1 - P)) *ᵥ v = (lam : 𝕜) • v := by
  obtain ⟨h1, h2⟩ := active_mulVec F P hComm μ v hv
  rw [h1, h2]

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
  constructor
  · intro hEig
    have hPv : P *ᵥ v = 0 := by
      by_contra hw
      have hshift : projectionLevelShift F P μ *ᵥ (P *ᵥ v) = (lam : 𝕜) • (P *ᵥ v) := by
        have hc : Commute (projectionLevelShift F P μ) P :=
          hComm.add_left ((Commute.refl P).smul_left _)
        rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hEig, mulVec_smul]
      have hPw : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [mulVec_mulVec, hPP]
      have hFw : F *ᵥ (P *ᵥ v) = ((lam - μ : ℝ) : 𝕜) • (P *ᵥ v) := by
        rw [shift_mulVec, hPw] at hshift
        rw [RCLike.ofReal_sub, sub_smul, ← hshift, add_sub_cancel_right]
      have hmem := mem_spectrum_of_eigen hw hFw
      rw [hF.spectrum_real_eq_range_eigenvalues] at hmem
      obtain ⟨i, hi⟩ := hmem
      have hle : ⨅ j, hF.eigenvalues j ≤ hF.eigenvalues i :=
        ciInf_le (Set.finite_range _).bddBelow i
      linarith
    exact ⟨hPv, (levelShift_active_eigen F P hComm μ lam v hPv).mp hEig⟩
  · rintro ⟨hPv, hEig⟩
    exact (levelShift_active_eigen F P hComm μ lam v hPv).mpr hEig

end Coelestis.Embedding
