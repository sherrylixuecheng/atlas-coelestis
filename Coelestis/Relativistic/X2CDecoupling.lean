import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# RQ-10 · Exact two-component (X2C) decoupling of a finite matrix Dirac Hamiltonian (proof)

**Theory.** In a finite basis, the one-electron Dirac equation becomes a Hermitian matrix
eigenproblem for a block matrix `D = [[A, B], [Bᴴ, C]]`, whose rows and columns are split into
"large" (upper, index type `n`) and "small" (lower, index type `m`) components. The exact
two-component (X2C) method of Kutzelnigg and Liu (2005) and Iliaš and Saue (2007) decouples
electronic and positronic states in one step: write the small components of the wanted
eigenvectors as `X` times their large components (`c_S = X c_L`). Then `X` solves the decoupling
(Riccati) equation `Bᴴ + C X − X A − X B X = 0`, the columns of `[1; X]` span a `D`-invariant
subspace, and the unitary
`U = [[R, −Xᴴ R'], [X R, R']]` with `R = (1 + XᴴX)^(−1/2)`, `R' = (1 + X Xᴴ)^(−1/2)`
block-diagonalizes `D`: `Uᴴ D U = diag(h₊, h₋)`. The upper block `h₊` is the X2C two-component
Hamiltonian; it is Hermitian, equals `R⁻¹ (A + B X) R`, and its eigenvalues are exactly those
eigenvalues of `D` that belong to the subspace spanned by `[1; X]` (the electronic ones, when `X`
is built from the electronic eigenvectors).

**Which version.** The plain (orthonormal-basis) version: `D` is a Hermitian matrix and the
eigenproblem is `D c = ε c`, with no metric. The generalized problem `D c = ε S c` of a
non-orthogonal (e.g. kinetically balanced) basis reduces to this one after Löwdin
orthogonalization `S^(−1/2) D S^(−1/2)`; that reduction, and the modified Dirac equation with
`A = V`, `B = T`, `C = W/(4m²c²) − T`, are not stated here. `A`, `B`, `C` are arbitrary
(with `A`, `C` Hermitian where needed), so the result covers every such block Hamiltonian.

**Setting.** Finite-dimensional. Entries in `𝕜` with `RCLike 𝕜` (real or complex). Large and
small index types `n`, `m` are arbitrary finite types (their sizes need not agree).
`D = Matrix.fromBlocks A B Bᴴ C`. The inverse square roots are Mathlib's continuous functional
calculus for Hermitian matrices: `x2cRenorm X = cfc (fun x ↦ (√x)⁻¹) (1 + Xᴴ X)`, so
`R = x2cRenorm X` and `R' = x2cRenorm Xᴴ`. `[1; X]` is `Matrix.fromRows 1 X`. Spectra are
`spectrum 𝕜`.

**Statements.**
1. `R` is Hermitian, `R R (1 + XᴴX) = 1`, `R⁻¹ = R (1 + XᴴX)`.
2. `U` is unitary for every `X` (no Riccati condition needed).
3. The Riccati equation holds iff `D [1; X] = [1; X] h` for some `h` (the graph of `X` is
   `D`-invariant), and `X = Q P⁻¹` solves it whenever the columns of `[P; Q]` span a
   `D`-invariant subspace with `P` invertible (the X2C recipe `X = c_S c_L⁻¹`).
4. Main theorem: if `A`, `C` are Hermitian and `X` solves the Riccati equation, then
   `Uᴴ D U = diag(h₊, h₋)`, with
   `h₊ = R (A + B X + Xᴴ Bᴴ + Xᴴ C X) R` and `h₋ = R' (X A Xᴴ − X B − Bᴴ Xᴴ + C) R'`.
5. `h₊` and `h₋` are Hermitian; `h₊ = R⁻¹ (A + B X) R`.
6. `spectrum D = spectrum h₊ ∪ spectrum h₋`, and an eigenvector `v` of `h₊` with eigenvalue
   `μ` gives the eigenvector `(R v, X R v)` of `D` with the same eigenvalue.

**Not covered here.** Existence of a solution `X` and which solution is the electronic one
(this needs the large-component block of the electronic eigenvectors to be invertible, and a
spectral gap); the metric version `D c = ε S c` and the kinetic-balance basis; the explicit
modified-Dirac blocks in terms of `T`, `V`, `W`; picture-change transformation of other
operators; one-step versus iterative (DKH, RQ-09; BSS) constructions; the spin-free and
two-electron (AMFI, mean-field) variants; the infinite-dimensional Dirac operator. The
free-particle Foldy–Wouthuysen unitary of RQ-04 is a special case in spirit (there `X = c σ·p/(E_p +
mc²)`) but that identification is not stated.

This file holds the proofs of `CoelestisStatements/Relativistic/X2CDecoupling.lean`, under the
same names.

**Proof sketch.** `R² (1 + XᴴX) = 1` follows from the functional calculus, since
`(√x)⁻¹ (√x)⁻¹ x = 1` on the spectrum of `1 + XᴴX`, which lies in `[1, ∞)` because `XᴴX` is
positive semidefinite. Then `R (1 + XᴴX) R = 1` (a one-sided inverse of a square matrix is
two-sided), which gives the diagonal blocks of `Uᴴ U`; its off-diagonal blocks cancel term by
term. In `Uᴴ D U` the lower-left block is `R' (Bᴴ + C X − X A − X B X) R = 0` and the upper-right
block is `R (Riccati)ᴴ R' = 0`. For `h₊ = R⁻¹ (A + B X) R`, the Riccati equation turns
`Xᴴ (Bᴴ + C X)` into `XᴴX (A + B X)`. The spectrum is invariant under unitary conjugation
(`Unitary.spectrum_star_left_conjugate`), and `det (μ − diag(h₊, h₋)) = det (μ − h₊) det (μ − h₋)`.

Catalogue id RQ-10 (propositions RQ-10.1 to RQ-10.8).
-/

namespace Coelestis.Relativistic

open Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

/-- The X2C renormalization `R = (1 + XᴴX)^(−1/2)`, by the continuous functional calculus of the
Hermitian matrix `1 + XᴴX`. For `Xᴴ` in place of `X` it gives `R' = (1 + X Xᴴ)^(−1/2)`. -/
noncomputable def x2cRenorm (X : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (1 + Xᴴ * X)

/-- The X2C decoupling unitary `U = [[R, −Xᴴ R'], [X R, R']]`; its first block column is the
normalized basis `[1; X] R` of the graph of `X`. -/
noncomputable def x2cUnitary (X : Matrix m n 𝕜) : Matrix (n ⊕ m) (n ⊕ m) 𝕜 :=
  fromBlocks (x2cRenorm X) (-(Xᴴ * x2cRenorm Xᴴ)) (X * x2cRenorm X) (x2cRenorm Xᴴ)

/-- The upper block of `Uᴴ D U`: `h₊ = R (A + B X + Xᴴ Bᴴ + Xᴴ C X) R`. It represents the
electronic sector only when `X` was chosen from an electronic invariant subspace. -/
noncomputable def x2cUpper (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  x2cRenorm X * (A + B * X + Xᴴ * Bᴴ + Xᴴ * C * X) * x2cRenorm X

/-- The lower block of `Uᴴ D U`: `h₋ = R' (X A Xᴴ − X B − Bᴴ Xᴴ + C) R'`. It represents the
complementary positronic sector when `X` was chosen from an electronic invariant subspace. -/
noncomputable def x2cLower (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) : Matrix m m 𝕜 :=
  x2cRenorm Xᴴ * (X * A * Xᴴ - X * B - Bᴴ * Xᴴ + C) * x2cRenorm Xᴴ

omit [DecidableEq m] in
/-- `R` is Hermitian. -/
theorem x2cRenorm_isHermitian (X : Matrix m n 𝕜) : (x2cRenorm X).IsHermitian :=
  cfc_predicate (p := IsSelfAdjoint) _ _

omit [DecidableEq m] in
private theorem spectrum_one_add_pos (X : Matrix m n 𝕜) :
    ∀ x ∈ spectrum ℝ (1 + Xᴴ * X), 0 < x := by
  intro x hx
  have hpsd := posSemidef_conjTranspose_mul_self X
  rw [← one_smul ℝ (1 : Matrix n n 𝕜), ← Algebra.algebraMap_eq_smul_one,
    ← spectrum.singleton_add_eq] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  rw [Set.mem_singleton_iff] at ha; subst ha
  obtain ⟨i, hi⟩ := Set.ext_iff.mp hpsd.1.spectrum_real_eq_range_eigenvalues b |>.mp hb
  have := hpsd.eigenvalues_nonneg i
  show 0 < 1 + b
  linarith

omit [DecidableEq m] in
/-- `R² = (1 + XᴴX)⁻¹`, in the form `R R (1 + XᴴX) = 1`. -/
theorem x2cRenorm_mul_self_mul (X : Matrix m n 𝕜) :
    x2cRenorm X * x2cRenorm X * (1 + Xᴴ * X) = 1 := by
  have hH : IsSelfAdjoint (1 + Xᴴ * X) :=
    isHermitian_one.add (isHermitian_conjTranspose_mul_self X)
  have hpos := spectrum_one_add_pos X
  have hcont : ContinuousOn (fun x : ℝ => (Real.sqrt x)⁻¹) (spectrum ℝ (1 + Xᴴ * X)) := by
    intro x hx
    exact ((Real.continuous_sqrt.continuousAt).inv₀
      (Real.sqrt_pos.2 (hpos x hx)).ne').continuousWithinAt
  unfold x2cRenorm
  rw [← cfc_mul _ _ _ hcont hcont]
  conv_lhs => rhs; rw [← cfc_id ℝ (1 + Xᴴ * X) hH]
  rw [← cfc_mul (fun x : ℝ => (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹) _ _ (hcont.mul hcont)
    continuousOn_id]
  refine (cfc_congr (R := ℝ) (a := 1 + Xᴴ * X) (g := 1) fun x hx => ?_).trans (cfc_one ℝ _ hH)
  have := hpos x hx
  simp only [id, Pi.one_apply]
  rw [← mul_inv, Real.mul_self_sqrt this.le, inv_mul_cancel₀ this.ne']

omit [DecidableEq m] in
/-- `R (1 + XᴴX) R = 1`. -/
private theorem x2cRenorm_sandwich (X : Matrix m n 𝕜) :
    x2cRenorm X * (1 + Xᴴ * X) * x2cRenorm X = 1 := by
  have h := x2cRenorm_mul_self_mul X
  rw [Matrix.mul_assoc] at h
  rw [mul_eq_one_comm] at h
  exact h

omit [DecidableEq m] in
/-- `R⁻¹ = R (1 + XᴴX)`, i.e. `R⁻¹ = (1 + XᴴX)^(1/2)`. -/
theorem x2cRenorm_inv (X : Matrix m n 𝕜) :
    (x2cRenorm X)⁻¹ = x2cRenorm X * (1 + Xᴴ * X) := by
  have h := x2cRenorm_mul_self_mul X
  rw [Matrix.mul_assoc] at h
  exact Matrix.inv_eq_right_inv h

omit [DecidableEq n] in
private theorem x2cRenorm_sandwich' (X : Matrix m n 𝕜) :
    x2cRenorm Xᴴ * (1 + X * Xᴴ) * x2cRenorm Xᴴ = 1 := by
  simpa using x2cRenorm_sandwich Xᴴ

/-- Block form of `Uᴴ`. -/
theorem x2cUnitary_conjTranspose (X : Matrix m n 𝕜) :
    (x2cUnitary X)ᴴ =
      fromBlocks (x2cRenorm X) (x2cRenorm X * Xᴴ) (-(x2cRenorm Xᴴ * X)) (x2cRenorm Xᴴ) := by
  rw [x2cUnitary, fromBlocks_conjTranspose]
  simp [conjTranspose_mul, (x2cRenorm_isHermitian X).eq, (x2cRenorm_isHermitian Xᴴ).eq]

/-- `Uᴴ U = 1`, for every `X`. -/
theorem x2cUnitary_conjTranspose_mul (X : Matrix m n 𝕜) :
    (x2cUnitary X)ᴴ * x2cUnitary X = 1 := by
  rw [x2cUnitary_conjTranspose, x2cUnitary, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · rw [← x2cRenorm_sandwich X]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
  · simp only [Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel]
  · simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  · rw [← x2cRenorm_sandwich' X]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc]
    abel

/-- **RQ-10.1.** The X2C decoupling matrix `U` is unitary, for every `X`. -/
theorem x2cUnitary_mem_unitaryGroup (X : Matrix m n 𝕜) :
    x2cUnitary X ∈ Matrix.unitaryGroup (n ⊕ m) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, mul_eq_one_comm]
  exact x2cUnitary_conjTranspose_mul X

omit [DecidableEq m] in
/-- **RQ-10.2.** `X` solves the X2C decoupling (Riccati) equation iff the columns of `[1; X]`
span a `D`-invariant subspace: `D [1; X] = [1; X] h` for some `h` (then `h = A + B X`). -/
theorem x2c_riccati_iff_invariant (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) :
    Bᴴ + C * X - X * A - X * B * X = 0 ↔
      ∃ h : Matrix n n 𝕜, fromBlocks A B Bᴴ C * fromRows 1 X = fromRows 1 X * h := by
  simp only [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.mul_one,
    Matrix.one_mul]
  constructor
  · intro hRic
    refine ⟨A + B * X, rfl, ?_⟩
    rw [Matrix.mul_add, ← Matrix.mul_assoc]
    rw [← sub_eq_zero, ← hRic]; abel
  · rintro ⟨h, rfl, hX⟩
    rw [hX, Matrix.mul_add, ← Matrix.mul_assoc]; abel

omit [DecidableEq m] in
/-- **RQ-10.3.** The X2C recipe `X = c_S c_L⁻¹`: if the columns of `[P; Q]` span a `D`-invariant
subspace (`D [P; Q] = [P; Q] Λ`, e.g. the electronic eigenvectors with energies `Λ`) and the
large-component block `P` is invertible, then `X = Q P⁻¹` solves the decoupling equation. -/
theorem x2c_riccati_of_eigenvectors (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (P Λ : Matrix n n 𝕜) (Q : Matrix m n 𝕜) (hP : IsUnit P.det)
    (hEig : fromBlocks A B Bᴴ C * fromRows P Q = fromRows P Q * Λ) :
    Bᴴ + C * (Q * P⁻¹) - (Q * P⁻¹) * A - (Q * P⁻¹) * B * (Q * P⁻¹) = 0 := by
  rw [x2c_riccati_iff_invariant]
  have h1 : fromRows 1 (Q * P⁻¹) = fromRows P Q * P⁻¹ := by
    rw [fromRows_mul, Matrix.mul_nonsing_inv P hP]
  refine ⟨P * Λ * P⁻¹, ?_⟩
  rw [h1, ← Matrix.mul_assoc, hEig]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul P hP, Matrix.one_mul]

/-- **RQ-10.4. Exact X2C block diagonalization.** For Hermitian `A`, `C` and a solution `X` of the
decoupling equation `Bᴴ + C X − X A − X B X = 0`, `Uᴴ D U = diag(h₊, h₋)`: both off-diagonal
blocks vanish. -/
theorem x2c_blockDiagonal (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hRic : Bᴴ + C * X - X * A - X * B * X = 0) :
    (x2cUnitary X)ᴴ * fromBlocks A B Bᴴ C * x2cUnitary X =
      fromBlocks (x2cUpper A B C X) 0 0 (x2cLower A B C X) := by
  have hRic' : B + Xᴴ * C - A * Xᴴ - Xᴴ * Bᴴ * Xᴴ = 0 := by
    have := congrArg conjTranspose hRic
    simpa [conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hA.eq, hC.eq,
      Matrix.mul_assoc] using this
  rw [x2cUnitary_conjTranspose, x2cUnitary, fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · simp only [x2cUpper, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  · calc _ = x2cRenorm X * (B + Xᴴ * C - A * Xᴴ - Xᴴ * Bᴴ * Xᴴ) * x2cRenorm Xᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_neg, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hRic', Matrix.mul_zero, Matrix.zero_mul]
  · calc _ = x2cRenorm Xᴴ * (Bᴴ + C * X - X * A - X * B * X) * x2cRenorm X := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hRic, Matrix.mul_zero, Matrix.zero_mul]
  · simp only [x2cLower, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel

omit [DecidableEq m] in
/-- **RQ-10.5.** The X2C two-component Hamiltonian `h₊` is Hermitian. -/
theorem x2cUpper_isHermitian (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) (hA : A.IsHermitian) (hC : C.IsHermitian) :
    (x2cUpper A B C X).IsHermitian := by
  unfold x2cUpper
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (x2cRenorm_isHermitian X).eq]
  simp [conjTranspose_add, conjTranspose_mul, hA.eq, hC.eq, Matrix.mul_assoc]
  abel_nf

omit [DecidableEq n] in
/-- The lower block `h₋` is Hermitian. -/
theorem x2cLower_isHermitian (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) (hA : A.IsHermitian) (hC : C.IsHermitian) :
    (x2cLower A B C X).IsHermitian := by
  unfold x2cLower
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (x2cRenorm_isHermitian Xᴴ).eq]
  simp [conjTranspose_add, conjTranspose_sub, conjTranspose_mul, hA.eq, hC.eq, Matrix.mul_assoc]
  abel_nf

omit [DecidableEq m] in
/-- **RQ-10.6.** Under the decoupling equation, `h₊ = R⁻¹ (A + B X) R`: the X2C Hamiltonian is the
renormalized form of the non-Hermitian `A + B X`. -/
theorem x2cUpper_eq_conj (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) (hRic : Bᴴ + C * X - X * A - X * B * X = 0) :
    x2cUpper A B C X = (x2cRenorm X)⁻¹ * (A + B * X) * x2cRenorm X := by
  have hX : Bᴴ + C * X = X * A + X * B * X := by
    rw [← sub_eq_zero, ← hRic]; abel
  have h2 : Xᴴ * Bᴴ + Xᴴ * C * X = Xᴴ * X * (A + B * X) := by
    rw [Matrix.mul_assoc Xᴴ C, ← Matrix.mul_add, hX]
    simp only [Matrix.mul_add, Matrix.mul_assoc]
  rw [x2cRenorm_inv, x2cUpper, add_assoc (A + B * X), h2]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul]

private theorem spectrum_fromBlocks_diag (P : Matrix n n 𝕜) (Q : Matrix m m 𝕜) :
    spectrum 𝕜 (fromBlocks P 0 0 Q) = spectrum 𝕜 P ∪ spectrum 𝕜 Q := by
  ext μ
  simp only [Set.mem_union, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Algebra.algebraMap_eq_smul_one]
  have : μ • (1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜) - fromBlocks P 0 0 Q =
      fromBlocks (μ • 1 - P) 0 0 (μ • 1 - Q) := by
    rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [this, det_fromBlocks_zero₂₁]
  simp only [ne_eq, mul_eq_zero, not_not]

/-- **RQ-10.7.** Under the decoupling equation, the spectrum of `D` is the union of the spectra of
`h₊` and `h₋`. -/
theorem x2c_spectrum (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hRic : Bᴴ + C * X - X * A - X * B * X = 0) :
    spectrum 𝕜 (fromBlocks A B Bᴴ C) =
      spectrum 𝕜 (x2cUpper A B C X) ∪ spectrum 𝕜 (x2cLower A B C X) := by
  rw [← spectrum_fromBlocks_diag, ← x2c_blockDiagonal A B C X hA hC hRic]
  exact (Unitary.spectrum_star_left_conjugate
    (U := ⟨x2cUnitary X, x2cUnitary_mem_unitaryGroup X⟩)).symm

/-- **RQ-10.8.** Every eigenvalue of `h₊` is an eigenvalue of `D`: an eigenvector `v` of `h₊` gives
the nonzero eigenvector `(R v, X R v)` of `D` (small component `X` times large component). -/
theorem x2c_eigenvector (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hRic : Bᴴ + C * X - X * A - X * B * X = 0) (μ : 𝕜) (v : n → 𝕜) (hv : v ≠ 0)
    (hμ : x2cUpper A B C X *ᵥ v = μ • v) :
    let w : n ⊕ m → 𝕜 := Sum.elim (x2cRenorm X *ᵥ v) (X *ᵥ (x2cRenorm X *ᵥ v))
    w ≠ 0 ∧ fromBlocks A B Bᴴ C *ᵥ w = μ • w := by
  intro w
  set U := x2cUnitary X
  set e : n ⊕ m → 𝕜 := Sum.elim v 0
  have hw : w = U *ᵥ e := by
    have h0 : (fun _ : m => (0 : 𝕜)) = 0 := rfl
    simp [w, U, e, x2cUnitary, fromBlocks_mulVec, Function.comp_def, mulVec_mulVec, h0]
  have hUU : U * Uᴴ = 1 := by
    rw [mul_eq_one_comm]; exact x2cUnitary_conjTranspose_mul X
  have hDU : fromBlocks A B Bᴴ C * U =
      U * fromBlocks (x2cUpper A B C X) 0 0 (x2cLower A B C X) := by
    rw [← x2c_blockDiagonal A B C X hA hC hRic, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [hw]; intro h0
    apply hv
    have := congrArg (fun y => Uᴴ *ᵥ y) h0
    simp only [mulVec_mulVec, x2cUnitary_conjTranspose_mul, one_mulVec, mulVec_zero, U] at this
    funext i; exact congrFun this (Sum.inl i)
  · rw [hw, mulVec_mulVec, hDU, ← mulVec_mulVec, ← mulVec_smul]
    congr 1
    simp only [e, fromBlocks_mulVec, Function.comp_def]
    have h0 : (fun _ : m => (0 : 𝕜)) = 0 := rfl
    ext (i | i) <;> simp [hμ, h0]

end Coelestis.Relativistic
