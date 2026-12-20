import Coelestis.MeanField.Stability
import Mathlib.Tactic.Module

/-!
# Hartree–Fock stability matrices from the energy of a rotated determinant (MF-07 extension)

**Theory.** MF-07 takes the stability blocks `A`, `B` as given real matrices. Here they are derived.
The Hartree–Fock energy of a real orbital rotation of the reference determinant is expanded to
second order in the rotation parameters `κ_{ia}`. The first-order term vanishes and the
second-order term is MF-07's `secondOrderEnergy A B κ κ = ½ [κ; κ]ᵀ [[A, B], [B, A]] [κ; κ]
= κᵀ (A + B) κ`, with
`A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`.

**Setting.** A finite real spin-orbital basis `o ⊕ v`: `o` occupied, `v` virtual orbitals of the
reference determinant, whose density matrix is `D₀ = refDensity = [[1, 0], [0, 0]]`. Rotation
parameters `κ : o × v → ℝ`, one per occupied–virtual pair (MF-07's index type is `ι = o × v`).
The generator is the real antisymmetric `K` with `K_{ai} = κ_{ia}`, `K_{ia} = −κ_{ia}` and zero
`oo` and `vv` blocks. The rotated orbital coefficients are `U(t) = 1 + tK + (t²/2)K²`, the
second-order truncation of `exp(tK)`, and the rotated density is `D(t) = U(t) D₀ U(t)ᵀ`.
The energy of a density matrix is the Hartree–Fock functional
`E(D) = Σ_pq h_pq D_pq + ½ Σ_pqrs ⟨pq‖rs⟩ D_pr D_qs`. For an idempotent density
`D_pr = Σ_i C_pi C_ri` this is `Σ_i h_ii + ½ Σ_ij ⟨ij‖ij⟩` in the occupied orbitals.
The Fock matrix of the reference is `F_pr = h_pr + Σ_qs ⟨pq‖rs⟩ (D₀)_qs`.

**Assumptions** (explicit hypotheses).
* `IsRealAntisymERI g`: `g p q r s = ⟨pq‖rs⟩` is antisymmetric in its first pair,
  `⟨qp‖rs⟩ = −⟨pq‖rs⟩`, and real-symmetric under exchange of bra and ket, `⟨rs‖pq⟩ = ⟨pq‖rs⟩`
  (real orbitals). The pair exchange `⟨qp‖sr⟩ = ⟨pq‖rs⟩` follows (`IsRealAntisymERI.swap`).
* `hCanon`: canonical reference, `F_pq = ε_p δ_pq`. This contains both the Brillouin condition
  `F_ai = 0` and diagonal occupied and virtual blocks.

**Version.** Spin-orbital (unrestricted, general) basis, real orbitals, real rotations only.
The statement is the second-order Taylor expansion along each ray `t ↦ tκ`:
`E(D(t)) = E(D₀) + t² · secondOrderEnergy A B κ κ + t³ r(t)` with `r` continuous. Continuity of
`r` makes the `t²` coefficient unique, and the absence of a `t` term is the stationarity of the
canonical reference.

**Proof sketch.**
1. `Kᵀ = −K`, so `U(t)ᵀ = 1 − tK + (t²/2)K²`. Expanding,
   `D(t) = D₀ + t D₁ + t² D₂ + t³ D₃ + t⁴ D₄` with `D₁ = [K, D₀]`,
   `D₂ = ½(K²D₀ + D₀K²) − K D₀ K`. In blocks, `D₁ = [[0, κ], [κᵀ, 0]]` and
   `D₂ = [[−κκᵀ, 0], [0, κᵀκ]]`.
2. `E` is quadratic in `D`. With the pair-exchange symmetry,
   `E(D₀ + X) = E(D₀) + Σ F X + ½ Σ ⟨pq‖rs⟩ X_pr X_qs` exactly.
3. The `t` coefficient is `Σ F D₁ = 0`, since `F` is diagonal and `D₁` has zero diagonal. The `t²`
   coefficient is `Σ F D₂ + ½ Σ ⟨pq‖rs⟩ (D₁)_pr (D₁)_qs`. The first term is
   `Σ_ia (ε_a − ε_i) κ_ia²`. The second has four nonzero block terms. Bra–ket symmetry pairs them,
   giving `Σ κ_ia κ_jb (⟨aj‖ib⟩ + ⟨ab‖ij⟩)`. The higher powers form the continuous remainder.

**Not covered.** The exact exponential `exp(tK)`: `U(t)` agrees with it up to `O(t³)`, so the
`t²` coefficients coincide, but this agreement is not formalized. Also not covered: complex
rotations, and with them the identification of the full matrix `[[A, B], [B, A]]` and of `A − B`;
restricted and spin-adapted (singlet and triplet) blocks; non-canonical orbitals; the equality of
the density functional `E(D)` with the many-electron expectation `⟨Φ|H|Φ⟩` (Slater–Condon rules);
and any local-minimum statement about the exact determinant manifold.

Catalogue id: MF-07 extension (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix

/-- Symmetries of real antisymmetrized two-electron integrals `g p q r s = ⟨pq‖rs⟩`. -/
structure IsRealAntisymERI {n : Type*} (g : n → n → n → n → ℝ) : Prop where
  /-- Antisymmetry in the first pair: `⟨qp‖rs⟩ = −⟨pq‖rs⟩`. -/
  antisymm : ∀ p q r s, g q p r s = -g p q r s
  /-- Real orbitals: exchanging bra and ket leaves the integral unchanged, `⟨rs‖pq⟩ = ⟨pq‖rs⟩`. -/
  herm : ∀ p q r s, g r s p q = g p q r s

/-- Pair exchange `⟨qp‖sr⟩ = ⟨pq‖rs⟩`, a consequence of antisymmetry and bra–ket symmetry. -/
theorem IsRealAntisymERI.swap {n : Type*} {g : n → n → n → n → ℝ} (hERI : IsRealAntisymERI g)
    (p q r s : n) : g q p s r = g p q r s := by
  rw [hERI.antisymm p q s r, hERI.herm s r p q, hERI.antisymm r s p q, hERI.herm p q r s, neg_neg]

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Density matrix `D₀` of the reference determinant: identity on the occupied block. -/
def refDensity : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  fromBlocks 1 0 0 0

/-- The real antisymmetric rotation generator `K`, with `K_{ai} = κ_{ia}` and `K_{ia} = −κ_{ia}`. -/
def rotationGenerator (κ : o × v → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  fromBlocks 0 (-(Matrix.of fun i a => κ (i, a))) (Matrix.of fun i a => κ (i, a))ᵀ 0

/-- Second-order truncation `U(t) = 1 + tK + (t²/2) K²` of the orbital rotation `exp(tK)`. -/
noncomputable def rotationTruncation (κ : o × v → ℝ) (t : ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  1 + t • rotationGenerator κ + (t ^ 2 / 2) • (rotationGenerator κ * rotationGenerator κ)

/-- Density matrix `U(t) D₀ U(t)ᵀ` of the rotated orbitals. -/
noncomputable def rotatedDensity (κ : o × v → ℝ) (t : ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  rotationTruncation κ t * refDensity * (rotationTruncation κ t)ᵀ

/-- Hartree–Fock energy of a density matrix,
`E(D) = Σ_pq h_pq D_pq + ½ Σ_pqrs ⟨pq‖rs⟩ D_pr D_qs`. -/
noncomputable def hfEnergy (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (D : Matrix (o ⊕ v) (o ⊕ v) ℝ) : ℝ :=
  (∑ p, ∑ q, h p q * D p q) + (1 / 2) * ∑ p, ∑ q, ∑ r, ∑ s, g p q r s * D p r * D q s

/-- Fock matrix of the reference determinant, `F_pr = h_pr + Σ_qs ⟨pq‖rs⟩ (D₀)_qs`. -/
def fockMatrix (h : Matrix (o ⊕ v) (o ⊕ v) ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  h + Matrix.of fun p r => ∑ q, ∑ s, g p q r s * refDensity q s

/-- `A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩`. -/
def hessianA (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix (o × v) (o × v) ℝ :=
  diagonal (fun x : o × v => ε (Sum.inr x.2) - ε (Sum.inl x.1)) +
    Matrix.of fun x y : o × v => g (Sum.inr x.2) (Sum.inl y.1) (Sum.inl x.1) (Sum.inr y.2)

/-- `B_{ia,jb} = ⟨ab‖ij⟩`. -/
def hessianB (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) : Matrix (o × v) (o × v) ℝ :=
  Matrix.of fun x y : o × v => g (Sum.inr x.2) (Sum.inr y.2) (Sum.inl x.1) (Sum.inl y.1)

/-- `B` is symmetric, so it meets MF-07's hypothesis on `B`. -/
theorem hessianB_isHermitian {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ}
    (hERI : IsRealAntisymERI g) : (hessianB g).IsHermitian :=
  IsHermitian.ext fun x y => by
    simp only [hessianB, Matrix.of_apply, star_trivial]
    exact hERI.swap _ _ _ _

/-- `A` is symmetric, so it meets MF-07's hypothesis on `A`. -/
theorem hessianA_isHermitian (ε : o ⊕ v → ℝ) {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ}
    (hERI : IsRealAntisymERI g) : (hessianA ε g).IsHermitian := by
  unfold hessianA
  refine (isHermitian_diagonal _).add (IsHermitian.ext fun x y => ?_)
  simp only [Matrix.of_apply, star_trivial]
  exact (hERI.herm _ _ _ _).trans (hERI.swap _ _ _ _)

/-! ### Flattened bilinear forms -/

/-- A matrix as a vector on index pairs. -/
private def flat (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) (x : (o ⊕ v) × (o ⊕ v)) : ℝ := X x.1 x.2

/-- The integrals as a matrix on index pairs, `(p, r), (q, s) ↦ ⟨pq‖rs⟩`. -/
private def pairMatrix (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix ((o ⊕ v) × (o ⊕ v)) ((o ⊕ v) × (o ⊕ v)) ℝ :=
  Matrix.of fun x y => g x.1 y.1 x.2 y.2

/-- `Σ_pq F_pq X_pq`. -/
private def lin (F X : Matrix (o ⊕ v) (o ⊕ v) ℝ) : ℝ := flat F ⬝ᵥ flat X

/-- `Σ_pqrs ⟨pq‖rs⟩ X_pr Y_qs`. -/
private def pairing (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (X Y : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    ℝ :=
  flat X ⬝ᵥ (pairMatrix g *ᵥ flat Y)

private theorem flat_add (X Y : Matrix (o ⊕ v) (o ⊕ v) ℝ) : flat (X + Y) = flat X + flat Y := rfl

private theorem flat_smul (c : ℝ) (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) : flat (c • X) = c • flat X :=
  rfl

private theorem lin_eq (F X : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    lin F X = ∑ p, ∑ q, F p q * X p q := by
  simp only [lin, flat, dotProduct, Fintype.sum_prod_type]

private theorem pairing_eq (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (X Y : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    pairing g X Y = ∑ p, ∑ q, ∑ r, ∑ s, g p q r s * X p r * Y q s := by
  simp only [pairing, flat, pairMatrix, dotProduct, mulVec, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_
  ring

private theorem lin_add (F X Y : Matrix (o ⊕ v) (o ⊕ v) ℝ) : lin F (X + Y) = lin F X + lin F Y := by
  simp only [lin, flat_add, dotProduct_add]

private theorem lin_smul (F : Matrix (o ⊕ v) (o ⊕ v) ℝ) (c : ℝ) (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    lin F (c • X) = c * lin F X := by
  simp only [lin, flat_smul, dotProduct_smul, smul_eq_mul]

private theorem pairing_add_left (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (X Y Z : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    pairing g (X + Y) Z = pairing g X Z + pairing g Y Z := by
  simp only [pairing, flat_add, add_dotProduct]

private theorem pairing_add_right (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (X Y Z : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    pairing g X (Y + Z) = pairing g X Y + pairing g X Z := by
  simp only [pairing, flat_add, mulVec_add, dotProduct_add]

private theorem pairing_smul_left (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (c : ℝ)
    (X Y : Matrix (o ⊕ v) (o ⊕ v) ℝ) : pairing g (c • X) Y = c * pairing g X Y := by
  simp only [pairing, flat_smul, smul_dotProduct, smul_eq_mul]

private theorem pairing_smul_right (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (c : ℝ)
    (X Y : Matrix (o ⊕ v) (o ⊕ v) ℝ) : pairing g X (c • Y) = c * pairing g X Y := by
  simp only [pairing, flat_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The pair-exchange symmetry makes the pairing symmetric. -/
private theorem pairing_symm {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ}
    (hERI : IsRealAntisymERI g) (X Y : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    pairing g X Y = pairing g Y X := by
  have hT : (pairMatrix g)ᵀ = pairMatrix g := by
    ext x y
    simp only [Matrix.transpose_apply, pairMatrix, Matrix.of_apply]
    exact hERI.swap _ _ _ _
  simp only [pairing]
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

private theorem hfEnergy_flat (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (D : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    hfEnergy h g D = lin h D + 1 / 2 * pairing g D D := by
  rw [hfEnergy, lin_eq, pairing_eq]

private theorem lin_fock (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    lin (fockMatrix h g) X = lin h X + pairing g X refDensity := by
  have hfl : flat (fockMatrix h g) = flat h + pairMatrix g *ᵥ flat refDensity := by
    funext x
    simp only [flat, fockMatrix, Matrix.add_apply, Matrix.of_apply, Pi.add_apply, mulVec,
      dotProduct, pairMatrix, Fintype.sum_prod_type]
  simp only [lin, pairing, hfl, add_dotProduct]
  rw [dotProduct_comm (pairMatrix g *ᵥ flat refDensity)]

/-- The energy is quadratic in the density: exact expansion about `D₀`. -/
private theorem hfEnergy_add (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ} (hERI : IsRealAntisymERI g)
    (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) :
    hfEnergy h g (refDensity + X) =
      hfEnergy h g refDensity + lin (fockMatrix h g) X + 1 / 2 * pairing g X X := by
  simp only [hfEnergy_flat, lin_fock, lin_add, pairing_add_left, pairing_add_right]
  rw [pairing_symm hERI refDensity X]
  ring

/-! ### Expansion of the rotated density -/

private theorem rotationGenerator_transpose (κ : o × v → ℝ) :
    (rotationGenerator κ)ᵀ = -rotationGenerator κ := by
  simp only [rotationGenerator, fromBlocks_transpose, fromBlocks_neg, transpose_zero, transpose_neg,
    transpose_transpose, neg_zero, neg_neg]

/-- `U D Uᵀ` for `U = 1 + tK + (t²/2)K²` with `Kᵀ = −K`, sorted by powers of `t`. -/
private theorem conj_expand (K D : Matrix (o ⊕ v) (o ⊕ v) ℝ) (t : ℝ) (hK : Kᵀ = -K) :
    (1 + t • K + (t ^ 2 / 2) • (K * K)) * D * (1 + t • K + (t ^ 2 / 2) • (K * K))ᵀ =
      D + (t • (K * D - D * K) +
        t ^ 2 • ((1 / 2 : ℝ) • (K * K * D + D * (K * K)) - K * D * K) +
        t ^ 3 • ((1 / 2 : ℝ) • (K * D * (K * K) - K * K * D * K)) +
        t ^ 4 • ((1 / 4 : ℝ) • (K * K * D * (K * K)))) := by
  have hUt : (1 + t • K + (t ^ 2 / 2) • (K * K))ᵀ = 1 - t • K + (t ^ 2 / 2) • (K * K) := by
    simp only [transpose_add, transpose_one, transpose_smul, transpose_mul, hK, neg_mul_neg,
      smul_neg]
    abel
  rw [hUt]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    mul_assoc, smul_add, smul_sub, smul_smul]
  module

/-- First-order density change `D₁ = [K, D₀]`. -/
private def dens1 (κ : o × v → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  rotationGenerator κ * refDensity - refDensity * rotationGenerator κ

/-- Second-order density change `D₂ = ½(K²D₀ + D₀K²) − K D₀ K`. -/
private noncomputable def dens2 (κ : o × v → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  (1 / 2 : ℝ) • (rotationGenerator κ * rotationGenerator κ * refDensity +
    refDensity * (rotationGenerator κ * rotationGenerator κ)) -
    rotationGenerator κ * refDensity * rotationGenerator κ

/-- Third-order density change of the truncated rotation. -/
private noncomputable def dens3 (κ : o × v → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  (1 / 2 : ℝ) • (rotationGenerator κ * refDensity * (rotationGenerator κ * rotationGenerator κ) -
    rotationGenerator κ * rotationGenerator κ * refDensity * rotationGenerator κ)

/-- Fourth-order density change of the truncated rotation. -/
private noncomputable def dens4 (κ : o × v → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  (1 / 4 : ℝ) • (rotationGenerator κ * rotationGenerator κ * refDensity *
    (rotationGenerator κ * rotationGenerator κ))

private theorem rotatedDensity_expand (κ : o × v → ℝ) (t : ℝ) :
    rotatedDensity κ t =
      refDensity + (t • dens1 κ + t ^ 2 • dens2 κ + t ^ 3 • dens3 κ + t ^ 4 • dens4 κ) := by
  simp only [rotatedDensity, rotationTruncation, dens1, dens2, dens3, dens4]
  exact conj_expand _ _ t (rotationGenerator_transpose κ)

private theorem dens1_eq (κ : o × v → ℝ) :
    dens1 κ = fromBlocks 0 (Matrix.of fun i a => κ (i, a)) (Matrix.of fun i a => κ (i, a))ᵀ 0 := by
  simp only [dens1, rotationGenerator, refDensity, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, add_zero,
    zero_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, neg_neg]

private theorem dens2_eq (κ : o × v → ℝ) :
    dens2 κ = fromBlocks (-((Matrix.of fun i a => κ (i, a)) * (Matrix.of fun i a => κ (i, a))ᵀ)) 0 0
      ((Matrix.of fun i a => κ (i, a))ᵀ * Matrix.of fun i a => κ (i, a)) := by
  simp only [dens2, rotationGenerator, refDensity, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, add_zero,
    zero_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul, neg_zero, neg_neg,
    smul_zero] <;> (congr 1 <;> module)

/-! ### The first- and second-order coefficients -/

private theorem lin_dens1 {h : Matrix (o ⊕ v) (o ⊕ v) ℝ}
    {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ} {ε : o ⊕ v → ℝ}
    (hCanon : ∀ p q, fockMatrix h g p q = if p = q then ε p else 0) (κ : o × v → ℝ) :
    lin (fockMatrix h g) (dens1 κ) = 0 := by
  rw [lin_eq, dens1_eq]
  simp only [hCanon, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]

private theorem lin_dens2 {h : Matrix (o ⊕ v) (o ⊕ v) ℝ}
    {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ} {ε : o ⊕ v → ℝ}
    (hCanon : ∀ p q, fockMatrix h g p q = if p = q then ε p else 0) (κ : o × v → ℝ) :
    lin (fockMatrix h g) (dens2 κ) =
      κ ⬝ᵥ (diagonal (fun x : o × v => ε (Sum.inr x.2) - ε (Sum.inl x.1)) *ᵥ κ) := by
  rw [lin_eq, dens2_eq]
  simp only [hCanon, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.neg_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, mulVec_diagonal,
    Fintype.sum_prod_type]
  simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem sum_perm_ijab (f : o → v → o → v → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i a j b = ∑ i, ∑ a, ∑ j, ∑ b, f i a j b :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sum_perm_ibaj (f : o → v → o → v → ℝ) :
    ∑ i, ∑ b, ∑ a, ∑ j, f i a j b = ∑ i, ∑ a, ∑ j, ∑ b, f i a j b :=
  Finset.sum_congr rfl fun _ _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sum_perm_ajib (f : o → v → o → v → ℝ) :
    ∑ a, ∑ j, ∑ i, ∑ b, f i a j b = ∑ i, ∑ a, ∑ j, ∑ b, f i a j b := by
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sum_perm_abij (f : o → v → o → v → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, f i a j b = ∑ i, ∑ a, ∑ j, ∑ b, f i a j b := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sum_perm_aibj (f : o → v → o → v → ℝ) :
    ∑ a, ∑ i, ∑ b, ∑ j, f i a j b = ∑ i, ∑ a, ∑ j, ∑ b, f i a j b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_comm

private theorem pairing_dens1 {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ}
    (hERI : IsRealAntisymERI g) (κ : o × v → ℝ) :
    pairing g (dens1 κ) (dens1 κ) =
      2 * (κ ⬝ᵥ (((Matrix.of fun x y : o × v =>
        g (Sum.inr x.2) (Sum.inl y.1) (Sum.inl x.1) (Sum.inr y.2)) + hessianB g) *ᵥ κ)) := by
  rw [pairing_eq, dens1_eq]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply, Matrix.of_apply, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib]
  rw [sum_perm_ijab, sum_perm_ibaj, sum_perm_ajib, sum_perm_abij]
  have hR : 2 * (κ ⬝ᵥ (((Matrix.of fun x y : o × v =>
        g (Sum.inr x.2) (Sum.inl y.1) (Sum.inl x.1) (Sum.inr y.2)) + hessianB g) *ᵥ κ)) =
      ∑ i : o, ∑ a : v, ∑ j : o, ∑ b : v,
        (g (Sum.inl i) (Sum.inl j) (Sum.inr a) (Sum.inr b) +
            g (Sum.inl i) (Sum.inr b) (Sum.inr a) (Sum.inl j) +
          (g (Sum.inr a) (Sum.inl j) (Sum.inl i) (Sum.inr b) +
            g (Sum.inr a) (Sum.inr b) (Sum.inl i) (Sum.inl j))) * κ (i, a) * κ (j, b) := by
    simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.of_apply, hessianB,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hERI.herm (Sum.inr a) (Sum.inr b) (Sum.inl i) (Sum.inl j),
      hERI.herm (Sum.inr a) (Sum.inl j) (Sum.inl i) (Sum.inr b)]
    ring
  rw [hR]
  simp only [add_mul, Finset.sum_add_distrib]
  have hA : (∑ a : v, ∑ i : o, ∑ b : v, ∑ j : o,
      g (Sum.inr a) (Sum.inr b) (Sum.inl i) (Sum.inl j) * κ (i, a) * κ (j, b)) =
      ∑ i : o, ∑ a : v, ∑ j : o, ∑ b : v,
        g (Sum.inr a) (Sum.inr b) (Sum.inl i) (Sum.inl j) * κ (i, a) * κ (j, b) :=
    sum_perm_aibj fun i a j b =>
      g (Sum.inr a) (Sum.inr b) (Sum.inl i) (Sum.inl j) * κ (i, a) * κ (j, b)
  have hD : (∑ a : v, ∑ i : o, ∑ b : v, ∑ j : o,
      g (Sum.inl i) (Sum.inl j) (Sum.inr a) (Sum.inr b) * κ (i, a) * κ (j, b)) =
      ∑ i : o, ∑ a : v, ∑ j : o, ∑ b : v,
        g (Sum.inl i) (Sum.inl j) (Sum.inr a) (Sum.inr b) * κ (i, a) * κ (j, b) :=
    sum_perm_aibj fun i a j b =>
      g (Sum.inl i) (Sum.inl j) (Sum.inr a) (Sum.inr b) * κ (i, a) * κ (j, b)
  rw [hA, hD]
  ring

/-- The `t²` coefficient is MF-07's real second-order energy with the derived `A` and `B`. -/
private theorem second_order_coeff {h : Matrix (o ⊕ v) (o ⊕ v) ℝ}
    {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ} {ε : o ⊕ v → ℝ} (hERI : IsRealAntisymERI g)
    (hCanon : ∀ p q, fockMatrix h g p q = if p = q then ε p else 0) (κ : o × v → ℝ) :
    secondOrderEnergy (hessianA ε g) (hessianB g) κ κ =
      lin (fockMatrix h g) (dens2 κ) + 1 / 2 * pairing g (dens1 κ) (dens1 κ) := by
  rw [secondOrderEnergy_real, lin_dens2 hCanon, pairing_dens1 hERI, hessianA, add_assoc,
    add_mulVec, dotProduct_add]
  ring

/-! ### Main result -/

/-- **Hartree–Fock stability matrices from the energy (MF-07 extension).** For a canonical
reference determinant and real antisymmetrized integrals, the energy of the determinant rotated by
`U(t) = 1 + tK + (t²/2)K²`, with `K = rotationGenerator κ`, is
`E₀ + t² · secondOrderEnergy A B κ κ + O(t³)`. Here
`A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`, and the remainder is `t³`
times a continuous function. In MF-07's convention, `½ [κ; κ]ᵀ [[A, B], [B, A]] [κ; κ] = κᵀ(A + B)κ`
is the second-order energy of the real rotation `κ`. -/
theorem hfEnergy_rotation_expansion (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (hERI : IsRealAntisymERI g)
    (hCanon : ∀ p q, fockMatrix h g p q = if p = q then ε p else 0) (κ : o × v → ℝ) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ t : ℝ,
      hfEnergy h g (rotatedDensity κ t) =
        hfEnergy h g refDensity + t ^ 2 * secondOrderEnergy (hessianA ε g) (hessianB g) κ κ +
          t ^ 3 * r t := by
  refine ⟨fun t => lin (fockMatrix h g) (dens3 κ) + t * lin (fockMatrix h g) (dens4 κ) +
      1 / 2 * (pairing g (dens1 κ) (dens2 κ) + pairing g (dens2 κ) (dens1 κ) +
        t * (pairing g (dens1 κ) (dens3 κ) + pairing g (dens2 κ) (dens2 κ) +
          pairing g (dens3 κ) (dens1 κ)) +
        t ^ 2 * (pairing g (dens1 κ) (dens4 κ) + pairing g (dens2 κ) (dens3 κ) +
          pairing g (dens3 κ) (dens2 κ) + pairing g (dens4 κ) (dens1 κ)) +
        t ^ 3 * (pairing g (dens2 κ) (dens4 κ) + pairing g (dens3 κ) (dens3 κ) +
          pairing g (dens4 κ) (dens2 κ)) +
        t ^ 4 * (pairing g (dens3 κ) (dens4 κ) + pairing g (dens4 κ) (dens3 κ)) +
        t ^ 5 * pairing g (dens4 κ) (dens4 κ)), by fun_prop, fun t => ?_⟩
  rw [rotatedDensity_expand, hfEnergy_add h hERI, second_order_coeff hERI hCanon]
  simp only [lin_add, lin_smul, pairing_add_left, pairing_add_right, pairing_smul_left,
    pairing_smul_right, lin_dens1 hCanon]
  ring

end Coelestis.MeanField
