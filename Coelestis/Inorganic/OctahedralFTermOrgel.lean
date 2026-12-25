import Coelestis.Inorganic.OctahedralDSplitting
import Coelestis.Inorganic.TanabeSugano

/-!
# Octahedral Orgel diagrams for the many-electron high-spin terms: d² to d⁸ (IC-06)

Theory. Orgel (1955) and Tanabe–Sugano (1954) give the weak-field energies of the F-based terms of
d² (³F + ³P) in a cubic field: ³A₂g at E(³F) + 12 Dq, ³T₂g at E(³F) + 2 Dq, and two ³T₁g levels
from the 2×2 secular equation (E_F − 6 Dq − E)(E_F + 15 B − E) − 16 Dq² = 0. This file derives
that result from the octahedral one-electron operator of `OctahedralDSplitting`, and transfers it
to d⁸ (two holes), d³ and d⁷ (⁴F + ⁴P, three electrons or three holes). It also derives the
high-spin D and S terms: d⁶ (⁵D) with the d¹ pattern, d⁴ (⁵D) with the inverted d⁹ pattern, and
d⁵ (⁶S) as a single unsplit ⁶A₁g level.

Setting. The rescaled real d orbitals `xy, yz, zx, x² − y², 2z² − x² − y²` (`dOrbitalR`,
nonzero multiples of `dOrbital`, `dOrbitalR_eq_rescale`). The rotation generators
`lxGen, lyGen, lzGen` (`L_k = −i J_k`) are proved to be the first-order action of the rotation
flows on these quadratics (`l*Gen_induced`), with `L² = 6 = l(l+1)` (`one_electron_casimir`).
The M_S = 1 triplet orbital space of d² is the 10-dimensional space of antisymmetric pairs
`a ∧ b`; a one-electron operator `A` acts there by `pairOp A = A ⊗ 1 + 1 ⊗ A`. The M_S = 3/2
quartet space of d³ is the space of antisymmetric triples with `tripleOp A` (sum of 3×3
determinants). `L²` on pairs or triples is `−Σ_k (op J_k)²`.

Model inputs, each explicit.
* The one-electron crystal field `H` commutes with C₄ and C₃, has trace 0 and gap
  `H 3 3 − H 0 0 = 10 Dq` (as in `octahedral_d_levels`); `octahedral_rescale_invariant` shows its
  matrix is the same in the rescaled basis.
* The free-ion term energies are parameters: `E_F` on the L = 3 eigenspace (³F or ⁴F) and
  `E_F + 15 B` on the L = 1 eigenspace (³P or ⁴P), entered through the spectral projectors of L².
  The Racah B is a model input (IC-02 relates it to Slater integrals).
* Holes: d⁸ uses the two-electron field `pairOp (−H)`, d⁷ uses `tripleOp (−H)`.
* High-spin d⁴/d⁵/d⁶: the quintet or sextet orbital space with all spins parallel except, for
  d⁶, one minority-spin electron over the filled majority shell; free-ion energies `E_D` (⁵D) and
  `E_S` (⁶S) are parameters. These cases use the electron field `H` directly (no hole input).
* Mixing of these terms with other free-ion terms (¹D, ¹G, ²G, ²H, …) is excluded by restricting
  to maximal spin, where ³F + ³P (⁴F + ⁴P) is the whole space.

Derived.
* `lsqPair_minimal`, `lsqPair_diagonalized`, `projF_projP_spectral`: L² on pairs has only the
  eigenvalues 12 (L = 3) and 2 (L = 1); it is similar to a diagonal matrix with seven 12s and
  three 2s; the projectors are idempotent, complementary, with traces 7 and 3.
* `pairOp_octahedral`: the two-electron crystal field is −8 Dq on t₂g², 2 Dq on t₂g e_g,
  12 Dq on e_g².
* `d2_weak_field`: with the invertible weak-field basis (`weakFieldBasis_inv`) the d² triplet
  Hamiltonian is similar to `tsBlock`: ³A₂g at E_F + 12 Dq (1), ³T₂g at E_F + 2 Dq (3), and three
  copies of the ³T₁g block [[E_F − 6 Dq, 4 Dq], [4 Dq, E_F + 15 B]].
* `t1_secular`, `t1_levels`, `tsBlock_t1`: the block's determinant is the secular equation, and its
  roots are E_F plus the IC-05 branch energies; `t1_noncrossing`: for B > 0 they never meet.
* `d8_weak_field`: d⁸ has the same form with Dq ↦ −Dq.
* `tripleOp_complement`: complement duality `tripleOp A · C = C · (tr A − (pairOp A)ᵀ)` for every
  `A`; hence `lsqTriple_conj`, and `d3_weak_field` (form with Dq ↦ −Dq: ⁴A₂g at E_F − 12 Dq,
  ⁴T₂g at E_F − 2 Dq) and `d7_weak_field` (form with Dq).
* `fiveOp_eq_trace`: a filled spin shell (`∧⁵`, one state) feels `tr A`; hence
  `d5_sextet_unsplit` (⁶A₁g at E_S for every Dq) and `d6_quintet` (⁵E_g at E_D + 6 Dq, ⁵T₂g at
  E_D − 4 Dq). `quadOp_complement` (four-electron space ≅ one hole, `tr A − Aᵀ`) gives
  `d4_quintet` (⁵E_g at E_D − 6 Dq, ⁵T₂g at E_D + 4 Dq).

Not covered. Spin states other than the maximal one (singlets of d², doublets of d³, low- and
intermediate-spin d⁴–d⁷ and the strong-field spin crossovers), the values of E_F and B from Slater
integrals in this file, spin–orbit coupling, trigonal or lower distortions, and intensities.
Tetrahedral fields enter only through the sign of Dq.

Catalogue id: IC-06. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix

/-- The five real d orbitals in the rescaled basis
`xy, yz, zx, x² − y², 2z² − x² − y²` (each a nonzero multiple of `dOrbital`). -/
def dOrbitalR (j : Fin 5) (x y z : ℝ) : ℝ :=
  ![x * y, y * z, z * x, x ^ 2 - y ^ 2, 2 * z ^ 2 - x ^ 2 - y ^ 2] j

/-- The diagonal change of basis from the orthonormal orbitals `dOrbital` to `dOrbitalR`. -/
noncomputable def orbitalRescale : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![1, 1, 1, 2, 2 * Real.sqrt 3]

/-- Rotation generator `x ∂_y − y ∂_x` (`L_z = −i J_z`) on the rescaled d orbitals;
column j is the image of orbital j. -/
noncomputable def lzGen : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, -4, 0;
    0, 0, -1, 0, 0;
    0, 1, 0, 0, 0;
    1, 0, 0, 0, 0;
    0, 0, 0, 0, 0]

/-- Rotation generator `y ∂_z − z ∂_y` (`L_x = −i J_x`) on the rescaled d orbitals. -/
noncomputable def lxGen : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 1, 0, 0;
    0, 0, 0, 2, 6;
    -1, 0, 0, 0, 0;
    0, -(1/2), 0, 0, 0;
    0, -(1/2), 0, 0, 0]

/-- Rotation generator `z ∂_x − x ∂_z` (`L_y = −i J_y`) on the rescaled d orbitals. -/
noncomputable def lyGen : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, -1, 0, 0, 0;
    1, 0, 0, 0, 0;
    0, 0, 0, 2, -6;
    0, 0, -(1/2), 0, 0;
    0, 0, 1/2, 0, 0]

/-- First and second orbital of the k-th antisymmetric pair `a ∧ b`, `a < b`, in the order
(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4). -/
def pairFst : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]

/-- Second orbital of the k-th antisymmetric pair. -/
def pairSnd : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

/-- The two-electron operator `A ⊗ 1 + 1 ⊗ A` of a one-electron operator `A`, on the
10-dimensional space of antisymmetric pairs (the M_S = 1 triplet orbital space of d²):
`(A ⊗ 1 + 1 ⊗ A)(c ∧ d) = A c ∧ d + c ∧ A d` expanded in the pair basis. -/
def pairOp (A : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun p q =>
    A (pairFst p) (pairFst q) * (if pairSnd p = pairSnd q then 1 else 0)
      - A (pairSnd p) (pairFst q) * (if pairFst p = pairSnd q then 1 else 0)
      + A (pairSnd p) (pairSnd q) * (if pairFst p = pairFst q then 1 else 0)
      - A (pairFst p) (pairSnd q) * (if pairSnd p = pairFst q then 1 else 0)

/-- Total orbital angular momentum squared `L² = −Σ_k (J_k ⊗ 1 + 1 ⊗ J_k)²` on the pairs. -/
noncomputable def lsqPair : Matrix (Fin 10) (Fin 10) ℝ :=
  -(pairOp lxGen * pairOp lxGen + pairOp lyGen * pairOp lyGen + pairOp lzGen * pairOp lzGen)

/-- Spectral projector of `L²` onto `L = 3` (eigenvalue 12): the ³F term. -/
noncomputable def projF : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 10 : ℝ) • (lsqPair - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ))

/-- Spectral projector of `L²` onto `L = 1` (eigenvalue 2): the ³P term. -/
noncomputable def projP : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 10 : ℝ) • ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - lsqPair)

/-- Weak-field basis of the pair space (columns): ³A₂g; ³T₂g (3); then for each of the three
T₁g components the ³F vector followed by the ³P vector. -/
noncomputable def weakFieldBasis : Matrix (Fin 10) (Fin 10) ℝ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, -4, 2;
    0, 0, 0, 0, 0, 0, -4, 2, 0, 0;
    0, 0, 0, 0, 1/2, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 1, 0, 0, 0, 0;
    0, 0, 3, 0, 0, 0, 1/2, 1, 0, 0;
    0, 0, -1, 0, 0, 0, 1/2, 1, 0, 0;
    0, 0, 0, 3, 0, 0, 0, 0, -(1/2), -1;
    0, 0, 0, 1, 0, 0, 0, 0, 1/2, 1;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The inverse of `weakFieldBasis`. -/
noncomputable def weakFieldBasisInv : Matrix (Fin 10) (Fin 10) ℝ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1/4, -(1/4), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1/4, 1/4, 0;
    0, 0, 2/5, 0, -(2/5), 0, 0, 0, 0, 0;
    0, 0, 4/5, 0, 1/5, 0, 0, 0, 0, 0;
    0, -(1/5), 0, 0, 0, 1/10, 3/10, 0, 0, 0;
    0, 1/10, 0, 0, 0, 1/5, 3/5, 0, 0, 0;
    -(1/5), 0, 0, 0, 0, 0, 0, -(1/10), 3/10, 0;
    1/10, 0, 0, 0, 0, 0, 0, -(1/5), 3/5, 0]

/-- The weak-field (Orgel / Tanabe–Sugano) block matrix: ³A₂g at `E_F + 12 Dq`, ³T₂g at
`E_F + 2 Dq` (three times), and three copies of the ³T₁g block
`[[E_F − 6 Dq, 4 Dq], [4 Dq, E_F + 15 B]]`. -/
noncomputable def tsBlock (EF B Dq : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  !![EF + 12 * Dq, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, EF + 2 * Dq, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, EF + 2 * Dq, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, EF + 2 * Dq, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, EF - 6 * Dq, 4 * Dq, 0, 0, 0, 0;
    0, 0, 0, 0, 4 * Dq, EF + 15 * B, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, EF - 6 * Dq, 4 * Dq, 0, 0;
    0, 0, 0, 0, 0, 0, 4 * Dq, EF + 15 * B, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, EF - 6 * Dq, 4 * Dq;
    0, 0, 0, 0, 0, 0, 0, 0, 4 * Dq, EF + 15 * B]

/-- The d² triplet Hamiltonian: free-ion term energies `E_F` on ³F and `E_F + 15 B` on ³P
(model inputs) plus the two-electron crystal field `pairOp H`. -/
noncomputable def d2Hamiltonian (H : Matrix (Fin 5) (Fin 5) ℝ) (EF B : ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  EF • projF + (EF + 15 * B) • projP + pairOp H

/-- The d⁸ triplet Hamiltonian: two holes, whose one-hole crystal field is `−H`. -/
noncomputable def d8Hamiltonian (H : Matrix (Fin 5) (Fin 5) ℝ) (EF B : ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  EF • projF + (EF + 15 * B) • projP + pairOp (-H)

/-- The rescaled orbitals are the orthonormal ones times the diagonal of `orbitalRescale`. -/
theorem dOrbitalR_eq_rescale (j : Fin 5) (x y z : ℝ) :
    dOrbitalR j x y z = orbitalRescale j j * dOrbital j x y z := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases j <;> simp [dOrbitalR, dOrbital, orbitalRescale]
  · ring
  · field_simp

/-- `lzGen` is the first-order term of the flow `(x, y, z) ↦ (x − t y, y + t x, z)` on the
rescaled orbitals (exact for quadratics, with the `t²` remainder written out). -/
theorem lzGen_induced (j : Fin 5) (x y z t : ℝ) :
    dOrbitalR j (x - t * y) (y + t * x) z =
      dOrbitalR j x y z + t * ∑ i, lzGen i j * dOrbitalR i x y z + t ^ 2 * dOrbitalR j (-y) x 0 := by
  fin_cases j <;> simp [dOrbitalR, lzGen, Fin.sum_univ_five] <;> ring

/-- `lxGen` is the first-order term of the flow `(x, y, z) ↦ (x, y − t z, z + t y)`. -/
theorem lxGen_induced (j : Fin 5) (x y z t : ℝ) :
    dOrbitalR j x (y - t * z) (z + t * y) =
      dOrbitalR j x y z + t * ∑ i, lxGen i j * dOrbitalR i x y z + t ^ 2 * dOrbitalR j 0 (-z) y := by
  fin_cases j <;> simp [dOrbitalR, lxGen, Fin.sum_univ_five] <;> ring

/-- `lyGen` is the first-order term of the flow `(x, y, z) ↦ (x + t z, y, z − t x)`. -/
theorem lyGen_induced (j : Fin 5) (x y z t : ℝ) :
    dOrbitalR j (x + t * z) y (z - t * x) =
      dOrbitalR j x y z + t * ∑ i, lyGen i j * dOrbitalR i x y z + t ^ 2 * dOrbitalR j z 0 (-x) := by
  fin_cases j <;> simp [dOrbitalR, lyGen, Fin.sum_univ_five] <;> ring

/-- One-electron check: `L² = 6 = l(l+1)` with `l = 2` on the d orbitals. -/
theorem one_electron_casimir :
    -(lxGen * lxGen + lyGen * lyGen + lzGen * lzGen) = (6 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lxGen, lyGen, lzGen] <;> norm_num

private lemma pairOp_lx : pairOp lxGen = 
    (!![0, 0, 2, 6, -1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -(1/2), 0, 0, 0, 0, 0, 0, 1, 0, 0;
      -(1/2), 0, 0, 0, 0, 0, 0, 0, 1, 0;
      1, 0, 0, 0, 0, 0, 0, -2, -6, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, -6;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
      0, 0, -1, 0, 1/2, 0, 0, 0, 0, 0;
      0, 0, 0, -1, 1/2, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1/2, -(1/2), 0, 0, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairOp, pairFst, pairSnd, lxGen]

private lemma pairOp_ly : pairOp lyGen = 
    (!![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 2, -6, -1, 0, 0, 0, 0, 0;
      0, -(1/2), 0, 0, 0, -1, 0, 0, 0, 0;
      0, 1/2, 0, 0, 0, 0, -1, 0, 0, 0;
      0, 1, 0, 0, 0, 2, -6, 0, 0, 0;
      0, 0, 1, 0, -(1/2), 0, 0, 0, 0, 0;
      0, 0, 0, 1, 1/2, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 6;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
      0, 0, 0, 0, 0, 0, 0, -(1/2), -(1/2), 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairOp, pairFst, pairSnd, lyGen]

private lemma pairOp_lz : pairOp lzGen = 
    (!![0, -1, 0, 0, 0, 4, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 4, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, -4;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -1, 0, 0, 0, 0, 0, 0, -1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
      0, -1, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0, 0, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairOp, pairFst, pairSnd, lzGen]

set_option maxHeartbeats 4000000 in
private lemma lsqPair_explicit : lsqPair = 
    (!![10, 0, 0, 0, 0, 0, 0, 4, -12, 0;
      0, 10, 0, 0, 0, -4, -12, 0, 0, 0;
      0, 0, 4, 0, -2, 0, 0, 0, 0, 0;
      0, 0, 0, 12, 0, 0, 0, 0, 0, 0;
      0, 0, -8, 0, 10, 0, 0, 0, 0, 0;
      0, -1, 0, 0, 0, 10, -6, 0, 0, 0;
      0, -1, 0, 0, 0, -2, 6, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 10, 6, 0;
      -1, 0, 0, 0, 0, 0, 0, 2, 6, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 12]) := by
  rw [lsqPair, pairOp_lx, pairOp_ly, pairOp_lz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;> norm_num

set_option maxHeartbeats 4000000 in
/-- `L²` on the pair space satisfies `(L² − 12)(L² − 2) = 0`: only `L = 3` and `L = 1` occur. -/
theorem lsqPair_minimal :
    (lsqPair - (12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) *
      (lsqPair - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) = 0 := by
  rw [lsqPair_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

set_option maxHeartbeats 4000000 in
/-- `weakFieldBasisInv` is a left inverse of `weakFieldBasis` (so the basis is invertible). -/
theorem weakFieldBasis_inv : weakFieldBasisInv * weakFieldBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weakFieldBasisInv, weakFieldBasis, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num

set_option maxHeartbeats 4000000 in
/-- `L²` is diagonalised by the weak-field basis: seven columns with `L(L+1) = 12` (`L = 3`,
³F) and three with `L(L+1) = 2` (`L = 1`, ³P). -/
theorem lsqPair_diagonalized :
    lsqPair * weakFieldBasis =
      weakFieldBasis * Matrix.diagonal ![12, 12, 12, 12, 12, 2, 12, 2, 12, 2] := by
  rw [lsqPair_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weakFieldBasis, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    norm_num

private lemma projF_mul :
    projF * weakFieldBasis =
      weakFieldBasis * Matrix.diagonal ![1, 1, 1, 1, 1, 0, 1, 0, 1, 0] := by
  have hDiag : (Matrix.diagonal ![1, 1, 1, 1, 1, 0, 1, 0, 1, 0] : Matrix (Fin 10) (Fin 10) ℝ) =
      (1 / 10 : ℝ) • (Matrix.diagonal ![12, 12, 12, 12, 12, 2, 12, 2, 12, 2] -
        (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [projF, Matrix.smul_mul, Matrix.sub_mul, lsqPair_diagonalized, Matrix.smul_mul,
    Matrix.one_mul, hDiag, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

private lemma projP_mul :
    projP * weakFieldBasis =
      weakFieldBasis * Matrix.diagonal ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1] := by
  have hDiag : (Matrix.diagonal ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1] : Matrix (Fin 10) (Fin 10) ℝ) =
      (1 / 10 : ℝ) • ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) -
        Matrix.diagonal ![12, 12, 12, 12, 12, 2, 12, 2, 12, 2]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [projP, Matrix.smul_mul, Matrix.sub_mul, lsqPair_diagonalized, Matrix.smul_mul,
    Matrix.one_mul, hDiag, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

/-- The ³F projector has trace 7 and the ³P projector trace 3; they sum to the identity and
are idempotent, so the `L = 3` and `L = 1` eigenspaces of `L²` have dimensions 7 and 3. -/
theorem projF_projP_spectral :
    projF.trace = 7 ∧ projP.trace = 3 ∧ projF + projP = 1 ∧
      projF * projF = projF ∧ projP * projP = projP := by
  have hRel := lsqPair_minimal
  set L := lsqPair with hL
  have hFF : (L - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) *
      (L - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) =
      (10 : ℝ) • (L - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) := by
    have hExp : (L - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) *
        (L - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) =
        (L - (12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) *
          (L - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) +
        (10 : ℝ) • (L - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) := by
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul]
      module
    rw [hExp, hRel, zero_add]
  have hPP : ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - L) *
      ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - L) =
      (10 : ℝ) • ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - L) := by
    have hExp : ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - L) *
        ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - L) =
        (L - (12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) *
          (L - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) +
        (10 : ℝ) • ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - L) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
      module
    rw [hExp, hRel, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [projF, lsqPair_explicit]
    simp [Matrix.trace, Fin.sum_univ_succ]
    norm_num
  · rw [projP, lsqPair_explicit]
    simp [Matrix.trace, Fin.sum_univ_succ]
    norm_num
  · rw [projF, projP, ← smul_add, ← hL]
    rw [sub_add_sub_cancel', ← sub_smul, smul_smul]
    norm_num
  · rw [projF, ← hL, Matrix.smul_mul, Matrix.mul_smul, hFF, smul_smul, smul_smul]
    norm_num
  · rw [projP, ← hL, Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul, smul_smul]
    norm_num

/-- The two-electron crystal field of the octahedral one-electron operator
`6 Dq • P_eg − 4 Dq • P_t2g` is diagonal in the pair basis: −8 Dq on t₂g², 2 Dq on t₂g e_g,
12 Dq on e_g². -/
theorem pairOp_octahedral (Dq : ℝ) :
    pairOp ((6 * Dq) • projEg + (-4 * Dq) • projT2g) =
      Dq • Matrix.diagonal ![-8, -8, 2, 2, -8, 2, 2, 2, 2, 12] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairOp, pairFst, pairSnd, projEg, projT2g, Matrix.diagonal_apply] <;> ring

set_option maxHeartbeats 4000000 in
private lemma crystal_mul :
    Matrix.diagonal (![-8, -8, 2, 2, -8, 2, 2, 2, 2, 12] : Fin 10 → ℝ) * weakFieldBasis =
      weakFieldBasis *
        !![12, 0, 0, 0, 0, 0, 0, 0, 0, 0;
          0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
          0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, -6, 4, 0, 0, 0, 0;
          0, 0, 0, 0, 4, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0, -6, 4, 0, 0;
          0, 0, 0, 0, 0, 0, 4, 0, 0, 0;
          0, 0, 0, 0, 0, 0, 0, 0, -6, 4;
          0, 0, 0, 0, 0, 0, 0, 0, 4, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weakFieldBasis, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    norm_num

private lemma core_weak_field (EF B Dq : ℝ) :
    (EF • projF + (EF + 15 * B) • projP +
        pairOp ((6 * Dq) • projEg + (-4 * Dq) • projT2g)) * weakFieldBasis =
      weakFieldBasis * tsBlock EF B Dq := by
  rw [pairOp_octahedral, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, projF_mul, projP_mul, crystal_mul, ← Matrix.mul_smul, ← Matrix.mul_smul,
    ← Matrix.mul_smul, ← Matrix.mul_add, ← Matrix.mul_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tsBlock] <;> ring

/-- The octahedral one-electron operator has the same matrix in the rescaled orbital basis
(it commutes with the diagonal change of basis `orbitalRescale`). -/
theorem octahedral_rescale_invariant (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    H * orbitalRescale = orbitalRescale * H := by
  rw [octahedral_d_levels H Dq hC4 hC3 hBary hGap]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orbitalRescale, projEg, projT2g, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- **d² weak-field Orgel / Tanabe–Sugano result.** For a one-electron operator `H` with
octahedral symmetry, barycentre and gap `10 Dq`, the d² triplet Hamiltonian is brought by the
invertible weak-field basis to `tsBlock`: ³A₂g at `E_F + 12 Dq` (once), ³T₂g at `E_F + 2 Dq`
(three times), and three copies of the ³T₁g block `[[E_F − 6 Dq, 4 Dq], [4 Dq, E_F + 15 B]]`. -/
theorem d2_weak_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    d2Hamiltonian H EF B * weakFieldBasis = weakFieldBasis * tsBlock EF B Dq ∧
      weakFieldBasisInv * d2Hamiltonian H EF B * weakFieldBasis = tsBlock EF B Dq := by
  have hMul : d2Hamiltonian H EF B * weakFieldBasis = weakFieldBasis * tsBlock EF B Dq := by
    rw [d2Hamiltonian, octahedral_d_levels H Dq hC4 hC3 hBary hGap]
    exact core_weak_field EF B Dq
  refine ⟨hMul, ?_⟩
  rw [Matrix.mul_assoc, hMul, ← Matrix.mul_assoc, weakFieldBasis_inv, Matrix.one_mul]

/-- **d⁸ by the hole relation.** With the two-hole crystal field `pairOp (−H)`, the d⁸ triplet
Hamiltonian has the d² weak-field form with `Dq` replaced by `−Dq`. -/
theorem d8_weak_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    d8Hamiltonian H EF B * weakFieldBasis = weakFieldBasis * tsBlock EF B (-Dq) ∧
      weakFieldBasisInv * d8Hamiltonian H EF B * weakFieldBasis = tsBlock EF B (-Dq) := by
  have hNeg : -H = (6 * (-Dq)) • projEg + (-4 * (-Dq)) • projT2g := by
    rw [octahedral_d_levels H Dq hC4 hC3 hBary hGap, neg_add, ← neg_smul, ← neg_smul]
    congr 2 <;> ring
  have hMul : d8Hamiltonian H EF B * weakFieldBasis = weakFieldBasis * tsBlock EF B (-Dq) := by
    rw [d8Hamiltonian, hNeg]
    exact core_weak_field EF B (-Dq)
  refine ⟨hMul, ?_⟩
  rw [Matrix.mul_assoc, hMul, ← Matrix.mul_assoc, weakFieldBasis_inv, Matrix.one_mul]

/-- The three ³T₁g blocks of `tsBlock` are `E_F + ` the IC-05 block `[[−6 Dq, 4 Dq], [4 Dq, 15 B]]`. -/
theorem tsBlock_t1 (EF B Dq : ℝ) :
    (tsBlock EF B Dq).submatrix ![4, 5] ![4, 5] = EF • 1 + d2TanabeSuganoT1g B Dq ∧
      (tsBlock EF B Dq).submatrix ![6, 7] ![6, 7] = EF • 1 + d2TanabeSuganoT1g B Dq ∧
      (tsBlock EF B Dq).submatrix ![8, 9] ![8, 9] = EF • 1 + d2TanabeSuganoT1g B Dq := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tsBlock, d2TanabeSuganoT1g] <;> ring

/-- The ³T₁g secular equation: `det(T₁ − E) = (E_F − 6 Dq − E)(E_F + 15 B − E) − 16 Dq²`. -/
theorem t1_secular (EF B Dq E : ℝ) :
    ((tsBlock EF B Dq).submatrix ![4, 5] ![4, 5] - E • 1).det =
      (EF - 6 * Dq - E) * (EF + 15 * B - E) - 16 * Dq ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply]
  simp [tsBlock]
  ring

/-- The two ³T₁g levels are `E_F` plus the IC-05 branch energies. -/
theorem t1_levels (EF B Dq E : ℝ) :
    ((tsBlock EF B Dq).submatrix ![4, 5] ![4, 5] - E • 1).det = 0 ↔
      E = EF + d2TanabeSuganoLower B Dq ∨ E = EF + d2TanabeSuganoUpper B Dq := by
  have hShift : (tsBlock EF B Dq).submatrix ![4, 5] ![4, 5] - E • 1 =
      d2TanabeSuganoT1g B Dq - (E - EF) • 1 := by
    rw [(tsBlock_t1 EF B Dq).1, sub_smul]
    abel
  rw [hShift, d2_tanabe_sugano_t1g_spectrum]
  constructor <;> rintro (hE | hE)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- Non-crossing: for `B > 0` the two ³T₁g levels are distinct at every field strength `Dq`. -/
theorem t1_noncrossing (B Dq : ℝ) (hB : 0 < B) :
    d2TanabeSuganoLower B Dq < d2TanabeSuganoUpper B Dq := by
  have hPos : 0 < (15 * B + 6 * Dq) ^ 2 + 64 * Dq ^ 2 := by
    rcases eq_or_ne Dq 0 with hZero | hNe
    · subst hZero; nlinarith
    · have := pow_pos (abs_pos.mpr hNe) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (15 * B + 6 * Dq)]
  have hGap : 0 < d2TanabeSuganoGap B Dq := Real.sqrt_pos.mpr hPos
  unfold d2TanabeSuganoLower d2TanabeSuganoUpper
  linarith

/-! ### d³ and d⁷ quartets (⁴F + ⁴P) on antisymmetric triples -/

/-- The three orbitals of the k-th antisymmetric triple `a ∧ b ∧ c`, `a < b < c`, in
lexicographic order (012, 013, 014, 023, 024, 034, 123, 124, 134, 234). -/
def tripleIdx : Fin 10 → Fin 3 → Fin 5 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 2, 3], ![0, 2, 4], ![0, 3, 4], ![1, 2, 3],
    ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]]

/-- The three-electron operator `A ⊗ 1 ⊗ 1 + 1 ⊗ A ⊗ 1 + 1 ⊗ 1 ⊗ A` on antisymmetric triples
(the M_S = 3/2 quartet orbital space of d³): the coefficient of `p₁ ∧ p₂ ∧ p₃` in
`Σ_s q₁ ∧ … ∧ A q_s ∧ … ∧ q₃` is a sum of 3×3 determinants. -/
def tripleOp (A : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun p q => ∑ s : Fin 3, (Matrix.of fun i j : Fin 3 =>
    if j = s then A (tripleIdx p i) (tripleIdx q j)
    else if tripleIdx p i = tripleIdx q j then (1 : ℝ) else 0).det

/-- Signed complement map: triple `t` ↦ `sign(t, complement) •` the complementary pair. -/
def complementMap : Matrix (Fin 10) (Fin 10) ℝ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Total `L²` on antisymmetric triples. -/
noncomputable def lsqTriple : Matrix (Fin 10) (Fin 10) ℝ :=
  -(tripleOp lxGen * tripleOp lxGen + tripleOp lyGen * tripleOp lyGen +
    tripleOp lzGen * tripleOp lzGen)

/-- Projector onto `L = 3` (⁴F) in the triple space. -/
noncomputable def projF3 : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 10 : ℝ) • (lsqTriple - (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ))

/-- Projector onto `L = 1` (⁴P) in the triple space. -/
noncomputable def projP3 : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 10 : ℝ) • ((12 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - lsqTriple)

/-- Quartet Hamiltonian with three-electron crystal field `tripleOp K`: free-ion energies
`E_F` on ⁴F and `E_F + 15 B` on ⁴P (model inputs). -/
noncomputable def quartetHamiltonian (K : Matrix (Fin 5) (Fin 5) ℝ) (EF B : ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  EF • projF3 + (EF + 15 * B) • projP3 + tripleOp K

/-- d³ quartets: three electrons in the field `H`. -/
noncomputable def d3Hamiltonian (H : Matrix (Fin 5) (Fin 5) ℝ) (EF B : ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  quartetHamiltonian H EF B

/-- d⁷ quartets: three holes, whose one-hole field is `−H`. -/
noncomputable def d7Hamiltonian (H : Matrix (Fin 5) (Fin 5) ℝ) (EF B : ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  quartetHamiltonian (-H) EF B

/-- Weak-field basis of the triple space. -/
noncomputable def quartetBasis : Matrix (Fin 10) (Fin 10) ℝ := complementMap * weakFieldBasisInvᵀ

/-- Inverse of `quartetBasis`. -/
noncomputable def quartetBasisInv : Matrix (Fin 10) (Fin 10) ℝ := weakFieldBasisᵀ * complementMapᵀ

set_option maxHeartbeats 8000000 in
/-- Complement (Hodge) duality: on triples, `A` acts as `tr A − (A on pairs)ᵀ` on the
complementary pairs. -/
theorem tripleOp_complement (A : Matrix (Fin 5) (Fin 5) ℝ) :
    tripleOp A * complementMap =
      complementMap * (A.trace • (1 : Matrix (Fin 10) (Fin 10) ℝ) - (pairOp A)ᵀ) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [tripleOp, tripleIdx, complementMap, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.det_fin_three, Matrix.trace, Matrix.one_apply] <;>
    simp [pairOp, pairFst, pairSnd] <;> ring

theorem complementMap_orthogonal : complementMap * complementMapᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complementMap, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma complementMap_orthogonal' : complementMapᵀ * complementMap = 1 :=
  mul_eq_one_comm.mp complementMap_orthogonal

private lemma tripleOp_conj (A : Matrix (Fin 5) (Fin 5) ℝ) :
    tripleOp A = complementMap * (A.trace • (1 : Matrix (Fin 10) (Fin 10) ℝ) - (pairOp A)ᵀ) *
      complementMapᵀ := by
  rw [← tripleOp_complement, Matrix.mul_assoc, complementMap_orthogonal, Matrix.mul_one]

private lemma conj_mul (X Y : Matrix (Fin 10) (Fin 10) ℝ) :
    complementMap * X * complementMapᵀ * (complementMap * Y * complementMapᵀ) =
      complementMap * (X * Y) * complementMapᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc complementMapᵀ complementMap, complementMap_orthogonal',
    Matrix.one_mul]

private lemma trace_gen : lxGen.trace = 0 ∧ lyGen.trace = 0 ∧ lzGen.trace = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.trace, Fin.sum_univ_five, lxGen, lyGen, lzGen]

private lemma tripleOp_gen_sq (A : Matrix (Fin 5) (Fin 5) ℝ) (hTr : A.trace = 0) :
    tripleOp A * tripleOp A = complementMap * (pairOp A * pairOp A)ᵀ * complementMapᵀ := by
  rw [tripleOp_conj, conj_mul, hTr, zero_smul, zero_sub, neg_mul_neg, Matrix.transpose_mul]

/-- `L²` on triples is the complement conjugate of the transpose of `L²` on pairs. -/
theorem lsqTriple_conj :
    lsqTriple = complementMap * lsqPairᵀ * complementMapᵀ := by
  obtain ⟨hx, hy, hz⟩ := trace_gen
  rw [lsqTriple, tripleOp_gen_sq _ hx, tripleOp_gen_sq _ hy, tripleOp_gen_sq _ hz, lsqPair,
    Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_add]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]

private lemma conj_one :
    complementMap * (1 : Matrix (Fin 10) (Fin 10) ℝ) * complementMapᵀ = 1 := by
  rw [Matrix.mul_one, complementMap_orthogonal]

private lemma quartet_conj (K : Matrix (Fin 5) (Fin 5) ℝ) (EF B : ℝ) (hTr : K.trace = 0) :
    quartetHamiltonian K EF B =
      complementMap * (EF • projF + (EF + 15 * B) • projP + pairOp (-K))ᵀ * complementMapᵀ := by
  have hNeg : pairOp (-K) = -pairOp K := by
    ext p q
    simp only [pairOp, Matrix.of_apply, Matrix.neg_apply]
    ring
  rw [quartetHamiltonian, projF3, projP3, lsqTriple_conj, tripleOp_conj, hTr, zero_smul,
    zero_sub, hNeg, projF, projP]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_neg, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, conj_one]

theorem tsBlock_symm (EF B Dq : ℝ) : (tsBlock EF B Dq)ᵀ = tsBlock EF B Dq := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tsBlock]

private lemma weakFieldBasis_rinv : weakFieldBasis * weakFieldBasisInv = 1 :=
  mul_eq_one_comm.mp weakFieldBasis_inv

private lemma transfer (M : Matrix (Fin 10) (Fin 10) ℝ) (T : Matrix (Fin 10) (Fin 10) ℝ)
    (hMul : M * weakFieldBasis = weakFieldBasis * T) (hSymm : Tᵀ = T) :
    complementMap * Mᵀ * complementMapᵀ * quartetBasis = quartetBasis * T := by
  have hLeft : weakFieldBasisInv * M = T * weakFieldBasisInv := by
    calc weakFieldBasisInv * M = weakFieldBasisInv * M * (weakFieldBasis * weakFieldBasisInv) := by
          rw [weakFieldBasis_rinv, Matrix.mul_one]
      _ = weakFieldBasisInv * (M * weakFieldBasis) * weakFieldBasisInv := by
          simp only [Matrix.mul_assoc]
      _ = T * weakFieldBasisInv := by
          rw [hMul, ← Matrix.mul_assoc, weakFieldBasis_inv, Matrix.one_mul]
  have hT : Mᵀ * weakFieldBasisInvᵀ = weakFieldBasisInvᵀ * T := by
    rw [← Matrix.transpose_mul, hLeft, Matrix.transpose_mul, hSymm]
  rw [quartetBasis]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc complementMapᵀ complementMap, complementMap_orthogonal',
    Matrix.one_mul, hT]

/-- `quartetBasisInv` is a left inverse of `quartetBasis`. -/
theorem quartetBasis_inv : quartetBasisInv * quartetBasis = 1 := by
  rw [quartetBasisInv, quartetBasis, Matrix.mul_assoc, ← Matrix.mul_assoc complementMapᵀ,
    complementMap_orthogonal', Matrix.one_mul, ← Matrix.transpose_mul, weakFieldBasis_inv,
    Matrix.transpose_one]

/-- **d³ quartets (⁴F, ⁴P).** The d³ quartet Hamiltonian has the weak-field form with
`Dq ↦ −Dq`: ⁴A₂g at `E_F − 12 Dq`, ⁴T₂g at `E_F − 2 Dq`, and ⁴T₁g blocks
`[[E_F + 6 Dq, −4 Dq], [−4 Dq, E_F + 15 B]]`. -/
theorem d3_weak_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    d3Hamiltonian H EF B * quartetBasis = quartetBasis * tsBlock EF B (-Dq) ∧
      quartetBasisInv * d3Hamiltonian H EF B * quartetBasis = tsBlock EF B (-Dq) := by
  have hMul : d3Hamiltonian H EF B * quartetBasis = quartetBasis * tsBlock EF B (-Dq) := by
    rw [d3Hamiltonian, quartet_conj H EF B hBary]
    exact transfer _ _ (d8_weak_field H Dq EF B hC4 hC3 hBary hGap).1 (tsBlock_symm _ _ _)
  refine ⟨hMul, ?_⟩
  rw [Matrix.mul_assoc, hMul, ← Matrix.mul_assoc, quartetBasis_inv, Matrix.one_mul]

/-- **d⁷ quartets by the hole relation.** With three holes in the field `−H`, the d⁷
quartet Hamiltonian has the weak-field form with the original `Dq`. -/
theorem d7_weak_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    d7Hamiltonian H EF B * quartetBasis = quartetBasis * tsBlock EF B Dq ∧
      quartetBasisInv * d7Hamiltonian H EF B * quartetBasis = tsBlock EF B Dq := by
  have hTr : (-H).trace = 0 := by rw [Matrix.trace_neg, hBary, neg_zero]
  have hMul : d7Hamiltonian H EF B * quartetBasis = quartetBasis * tsBlock EF B Dq := by
    rw [d7Hamiltonian, quartet_conj (-H) EF B hTr, neg_neg]
    exact transfer _ _ (d2_weak_field H Dq EF B hC4 hC3 hBary hGap).1 (tsBlock_symm _ _ _)
  refine ⟨hMul, ?_⟩
  rw [Matrix.mul_assoc, hMul, ← Matrix.mul_assoc, quartetBasis_inv, Matrix.one_mul]

/-! ### High-spin d⁴, d⁵, d⁶ (⁵D, ⁶S, ⁵D) -/

/-- The four orbitals of the k-th antisymmetric quadruple: all orbitals except `k`. -/
def quadIdx : Fin 5 → Fin 4 → Fin 5 :=
  ![![1, 2, 3, 4], ![0, 2, 3, 4], ![0, 1, 3, 4], ![0, 1, 2, 4], ![0, 1, 2, 3]]

/-- The four-electron operator `Σ_s 1 ⊗ … ⊗ A ⊗ … ⊗ 1` on antisymmetric quadruples (the
M_S = 2 quintet orbital space of d⁴), indexed by the empty orbital; same determinant formula
as `tripleOp`. -/
def quadOp (A : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun p q => ∑ s : Fin 4, (Matrix.of fun i j : Fin 4 =>
    if j = s then A (quadIdx p i) (quadIdx q j)
    else if quadIdx p i = quadIdx q j then (1 : ℝ) else 0).det

/-- The five-electron operator on the one-dimensional space `∧⁵` (a filled spin shell), same
determinant formula. -/
def fiveOp (A : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  ∑ s : Fin 5, (Matrix.of fun i j : Fin 5 =>
    if j = s then A i j else if i = j then (1 : ℝ) else 0).det

/-- Sign of the complement map `∧⁴ → ∧¹`: quadruple without `k` ↦ `(−1)^k e_k`. -/
def holeSign : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, -1, 1, -1, 1]

/-- Quintet orbital Hamiltonian of d⁴ (four parallel spins): free-ion ⁵D energy `ED` (model
input) plus the four-electron crystal field. -/
noncomputable def d4Hamiltonian (H : Matrix (Fin 5) (Fin 5) ℝ) (ED : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  ED • 1 + quadOp H

/-- Quintet orbital Hamiltonian of d⁶ (M_S = 2): a filled spin-up shell (one-dimensional, field
`fiveOp H`) times one spin-down electron (field `H`), plus the free-ion ⁵D energy `ED`. -/
noncomputable def d6Hamiltonian (H : Matrix (Fin 5) (Fin 5) ℝ) (ED : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  ED • 1 + (fiveOp H • 1 + H)

/-- Sextet energy of d⁵ (half-filled shell, one state): free-ion ⁶S energy `ES` plus the
five-electron crystal field. -/
noncomputable def d5Energy (H : Matrix (Fin 5) (Fin 5) ℝ) (ES : ℝ) : ℝ := ES + fiveOp H

/-- The filled-shell field is the trace: `fiveOp A = tr A` for every `A`. -/
theorem fiveOp_eq_trace (A : Matrix (Fin 5) (Fin 5) ℝ) : fiveOp A = A.trace := by
  simp [fiveOp, Matrix.trace, Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove]

set_option maxHeartbeats 4000000 in
/-- Complement duality for one hole: on quadruples, `A` acts as `tr A − Aᵀ` on the empty
orbital (up to the signs `holeSign`). -/
theorem quadOp_complement (A : Matrix (Fin 5) (Fin 5) ℝ) :
    quadOp A * holeSign = holeSign * (A.trace • (1 : Matrix (Fin 5) (Fin 5) ℝ) - Aᵀ) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [quadOp, quadIdx, holeSign, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.det_succ_row_zero, Fin.succAbove, Matrix.trace, Matrix.one_apply,
      Matrix.diagonal_apply] <;> ring

private lemma holeSign_sq : holeSign * holeSign = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [holeSign]

/-- **d⁵ (⁶A₁g).** The half-filled sextet is a single level not split by the field: its energy
is `E_S + tr H = E_S`, independent of `Dq`. -/
theorem d5_sextet_unsplit (H : Matrix (Fin 5) (Fin 5) ℝ) (ES : ℝ) (hBary : H.trace = 0) :
    d5Energy H ES = ES := by
  rw [d5Energy, fiveOp_eq_trace, hBary, add_zero]

/-- **d⁶ (⁵D) has the d¹ pattern.** The quintet is ⁵E_g at `E_D + 6 Dq` (on the e_g orbitals of
the minority-spin electron) and ⁵T₂g at `E_D − 4 Dq`. -/
theorem d6_quintet (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq ED : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    d6Hamiltonian H ED = (ED + 6 * Dq) • projEg + (ED - 4 * Dq) • projT2g := by
  rw [d6Hamiltonian, fiveOp_eq_trace, hBary, zero_smul, zero_add,
    octahedral_d_levels H Dq hC4 hC3 hBary hGap]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projEg, projT2g] <;> ring

/-- **d⁴ (⁵D) has the inverted, d⁹ pattern.** Labelling a quadruple by its empty orbital, the
quintet is ⁵E_g at `E_D − 6 Dq` (hole in e_g) and ⁵T₂g at `E_D + 4 Dq` (hole in t₂g). -/
theorem d4_quintet (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq ED : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    d4Hamiltonian H ED = (ED - 6 * Dq) • projEg + (ED + 4 * Dq) • projT2g := by
  have hQ : quadOp H = holeSign * (H.trace • (1 : Matrix (Fin 5) (Fin 5) ℝ) - Hᵀ) * holeSign := by
    rw [← quadOp_complement, Matrix.mul_assoc, holeSign_sq, Matrix.mul_one]
  rw [d4Hamiltonian, hQ, hBary, zero_smul, zero_sub, octahedral_d_levels H Dq hC4 hC3 hBary hGap]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [holeSign, projEg, projT2g, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

end Coelestis.Inorganic
