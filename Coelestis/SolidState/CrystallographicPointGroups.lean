import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# The 32 crystallographic point groups in three dimensions (SS-12): finite part

**Theory.** A crystallographic point group is a finite subgroup of `O(3)` that maps some rank-3
lattice onto itself. Up to conjugacy in `O(3)` there are exactly 32 of them (the crystal classes);
their rotations have orders 1, 2, 3, 4 or 6.

**Setting.** Real 3 × 3 matrices; `O(3)` is `Matrix.orthogonalGroup (Fin 3) ℝ`. A set `G` of
matrices preserves a lattice (`CpgPreservesLattice`) when some invertible `B` (columns: a lattice
basis) makes every `B⁻¹ R B`, `R ∈ G`, an integer matrix. Conjugacy (`CpgConj G H`) means
`H = P G Pᵀ` for an orthogonal `P`.

**The 32 representatives.** `cpgElems k` (`k : Fin 32`, Hermann–Mauguin symbol `cpgSymbol k`,
International Tables order) lists integer matrices in lattice coordinates, selected from the
holohedry `m-3m` of `ℤ³` (48 signed permutation matrices) or the holohedry `6/mmm` of the
hexagonal lattice (24 matrices; basis `a₁ = (1,0,0)`, `a₂ = (-1/2, √3/2, 0)`, `a₃ = (0,0,1)`).
Trigonal classes are written on the hexagonal lattice (`32 = 321`, `3m = 3m1`, `-3m = -3m1`).
`cpgRealSet k = {B g B⁻¹}` is the Cartesian realization.

**Statements.**
* Finite checks: each list contains `1`, is closed under multiplication, has no repetitions and
  `cpgOrder k` elements, preserves the integral Gram form `cpgGramZ`, and every element `g`
  satisfies `g = 1 ∨ g² = 1 ∨ g³ = 1 ∨ g⁴ = 1 ∨ g⁶ = 1`.
* Realizations: each `cpgRealSet k` is a finite subset of `O(3)` containing `1`, closed under
  multiplication (hence a subgroup), of order `cpgOrder k`, preserving a lattice.
* Distinctness: no two representatives are conjugate, even in `GL(3, ℝ)`, so a group is
  `O(3)`-conjugate to at most one of them (`cpg_classification_unique`).
* Classification (`cpg_classification`): every finite subgroup of `O(3)` preserving a lattice
  is `O(3)`-conjugate to exactly one representative.

**What this file proves.** Everything in the list above except the existence half of the
classification. `cpg_classification` itself (every crystallographic finite subgroup of `O(3)` is
conjugate to some representative) is stated in `CoelestisStatements` only; it needs the
classification of finite subgroups of `SO(3)` (cyclic, dihedral, tetrahedral, octahedral,
icosahedral), the crystallographic restriction (SS-02) and the enumeration of the extensions by
`-1` or by index-2 subgroups, none of which is formalized here.

**Proof sketch.** The finite facts are Boolean checks on explicit integer matrices (entrywise
products and comparisons, no `Finset` sums), evaluated by the kernel (`decide +kernel`) and
transferred by soundness lemmas. Orthogonality of `B g B⁻¹` follows from `gᵀ S g = S` and
`Bᵀ B = S / 2`. Distinctness uses the conjugation invariant counting the elements of each
(determinant, trace) type: ten types occur, and the 32 count vectors differ.

**Not covered.** The planar case (SY-01), molecular (non-crystallographic) point groups such as
`I_h` or `D_5h`, the arithmetic classes (73), Bravais lattices (SS-11) and space groups.

Catalogue id: SS-12.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Hermann–Mauguin symbols of the 32 crystal classes, in the order of the International
Tables (triclinic, monoclinic, orthorhombic, tetragonal, trigonal, hexagonal, cubic). -/
def cpgSymbol : Fin 32 → String :=
  !["1", "-1", "2", "m", "2/m", "222", "mm2", "mmm",
    "4", "-4", "4/m", "422", "4mm", "-42m", "4/mmm", "3",
    "-3", "32", "3m", "-3m", "6", "-6", "6/m", "622",
    "6mm", "-6m2", "6/mmm", "23", "m-3", "432", "-43m", "m-3m"]

/-- `true` when the representative is written in hexagonal lattice coordinates (trigonal and
hexagonal classes), `false` for the cubic lattice `ℤ³` (all other classes). -/
def cpgIsHex : Fin 32 → Bool :=
  ![false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false]

/-- The holohedries in lattice coordinates: `false` gives the 48 signed permutation matrices
(`m-3m`, the symmetry of `ℤ³`), `true` the 24 integral matrices of `6/mmm` in the hexagonal basis
`a₁ = (1, 0, 0)`, `a₂ = (-1/2, √3/2, 0)`, `a₃ = (0, 0, 1)`. -/
def cpgHolo : Bool → List (Matrix (Fin 3) (Fin 3) ℤ)
  | false =>
    [!![1, 0, 0; 0, 1, 0; 0, 0, 1],
     !![1, 0, 0; 0, 1, 0; 0, 0, -1],
     !![1, 0, 0; 0, -1, 0; 0, 0, 1],
     !![1, 0, 0; 0, -1, 0; 0, 0, -1],
     !![-1, 0, 0; 0, 1, 0; 0, 0, 1],
     !![-1, 0, 0; 0, 1, 0; 0, 0, -1],
     !![-1, 0, 0; 0, -1, 0; 0, 0, 1],
     !![-1, 0, 0; 0, -1, 0; 0, 0, -1],
     !![1, 0, 0; 0, 0, 1; 0, 1, 0],
     !![1, 0, 0; 0, 0, 1; 0, -1, 0],
     !![1, 0, 0; 0, 0, -1; 0, 1, 0],
     !![1, 0, 0; 0, 0, -1; 0, -1, 0],
     !![-1, 0, 0; 0, 0, 1; 0, 1, 0],
     !![-1, 0, 0; 0, 0, 1; 0, -1, 0],
     !![-1, 0, 0; 0, 0, -1; 0, 1, 0],
     !![-1, 0, 0; 0, 0, -1; 0, -1, 0],
     !![0, 1, 0; 1, 0, 0; 0, 0, 1],
     !![0, 1, 0; 1, 0, 0; 0, 0, -1],
     !![0, 1, 0; -1, 0, 0; 0, 0, 1],
     !![0, 1, 0; -1, 0, 0; 0, 0, -1],
     !![0, -1, 0; 1, 0, 0; 0, 0, 1],
     !![0, -1, 0; 1, 0, 0; 0, 0, -1],
     !![0, -1, 0; -1, 0, 0; 0, 0, 1],
     !![0, -1, 0; -1, 0, 0; 0, 0, -1],
     !![0, 1, 0; 0, 0, 1; 1, 0, 0],
     !![0, 1, 0; 0, 0, 1; -1, 0, 0],
     !![0, 1, 0; 0, 0, -1; 1, 0, 0],
     !![0, 1, 0; 0, 0, -1; -1, 0, 0],
     !![0, -1, 0; 0, 0, 1; 1, 0, 0],
     !![0, -1, 0; 0, 0, 1; -1, 0, 0],
     !![0, -1, 0; 0, 0, -1; 1, 0, 0],
     !![0, -1, 0; 0, 0, -1; -1, 0, 0],
     !![0, 0, 1; 1, 0, 0; 0, 1, 0],
     !![0, 0, 1; 1, 0, 0; 0, -1, 0],
     !![0, 0, 1; -1, 0, 0; 0, 1, 0],
     !![0, 0, 1; -1, 0, 0; 0, -1, 0],
     !![0, 0, -1; 1, 0, 0; 0, 1, 0],
     !![0, 0, -1; 1, 0, 0; 0, -1, 0],
     !![0, 0, -1; -1, 0, 0; 0, 1, 0],
     !![0, 0, -1; -1, 0, 0; 0, -1, 0],
     !![0, 0, 1; 0, 1, 0; 1, 0, 0],
     !![0, 0, 1; 0, 1, 0; -1, 0, 0],
     !![0, 0, 1; 0, -1, 0; 1, 0, 0],
     !![0, 0, 1; 0, -1, 0; -1, 0, 0],
     !![0, 0, -1; 0, 1, 0; 1, 0, 0],
     !![0, 0, -1; 0, 1, 0; -1, 0, 0],
     !![0, 0, -1; 0, -1, 0; 1, 0, 0],
     !![0, 0, -1; 0, -1, 0; -1, 0, 0]]
  | true =>
    [!![1, 0, 0; 0, 1, 0; 0, 0, 1],
     !![1, -1, 0; 1, 0, 0; 0, 0, 1],
     !![1, -1, 0; 0, -1, 0; 0, 0, -1],
     !![-1, 0, 0; 0, -1, 0; 0, 0, -1],
     !![0, -1, 0; 1, -1, 0; 0, 0, 1],
     !![0, -1, 0; -1, 0, 0; 0, 0, -1],
     !![-1, 1, 0; -1, 0, 0; 0, 0, -1],
     !![1, 0, 0; 1, -1, 0; 0, 0, -1],
     !![-1, 1, 0; 0, 1, 0; 0, 0, 1],
     !![-1, 0, 0; 0, -1, 0; 0, 0, 1],
     !![-1, 0, 0; -1, 1, 0; 0, 0, -1],
     !![0, 1, 0; -1, 1, 0; 0, 0, -1],
     !![0, 1, 0; 1, 0, 0; 0, 0, 1],
     !![0, 1, 0; 1, 0, 0; 0, 0, -1],
     !![0, 1, 0; -1, 1, 0; 0, 0, 1],
     !![-1, 0, 0; -1, 1, 0; 0, 0, 1],
     !![-1, 1, 0; -1, 0, 0; 0, 0, 1],
     !![-1, 1, 0; 0, 1, 0; 0, 0, -1],
     !![1, 0, 0; 0, 1, 0; 0, 0, -1],
     !![1, 0, 0; 1, -1, 0; 0, 0, 1],
     !![0, -1, 0; -1, 0, 0; 0, 0, 1],
     !![0, -1, 0; 1, -1, 0; 0, 0, -1],
     !![1, -1, 0; 1, 0, 0; 0, 0, -1],
     !![1, -1, 0; 0, -1, 0; 0, 0, 1]]

/-- Positions, in the holohedry list, of the elements of each class representative. -/
def cpgIndices : Fin 32 → List ℕ :=
  ![[0],
    [0, 7],
    [0, 6],
    [0, 1],
    [0, 1, 6, 7],
    [0, 3, 5, 6],
    [0, 2, 4, 6],
    [0, 1, 2, 3, 4, 5, 6, 7],
    [0, 6, 18, 20],
    [0, 6, 19, 21],
    [0, 1, 6, 7, 18, 19, 20, 21],
    [0, 3, 5, 6, 17, 18, 20, 23],
    [0, 2, 4, 6, 16, 18, 20, 22],
    [0, 3, 5, 6, 16, 19, 21, 22],
    [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23],
    [0, 4, 16],
    [0, 3, 4, 11, 16, 22],
    [0, 2, 4, 10, 13, 16],
    [0, 4, 8, 16, 19, 20],
    [0, 2, 3, 4, 8, 10, 11, 13, 16, 19, 20, 22],
    [0, 1, 4, 9, 14, 16],
    [0, 4, 6, 16, 18, 21],
    [0, 1, 3, 4, 6, 9, 11, 14, 16, 18, 21, 22],
    [0, 1, 2, 4, 5, 7, 9, 10, 13, 14, 16, 17],
    [0, 1, 4, 8, 9, 12, 14, 15, 16, 19, 20, 23],
    [0, 2, 4, 6, 10, 12, 13, 15, 16, 18, 21, 23],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    [0, 3, 5, 6, 24, 27, 29, 30, 32, 35, 37, 38],
    [0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39],
    [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30, 32, 35, 37, 38, 41, 42, 44, 47],
    [0, 3, 5, 6, 8, 11, 13, 14, 16, 19, 21, 22, 24, 27, 29, 30, 32, 35, 37, 38, 40, 43, 45, 46],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
     26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]]

/-- The orders of the 32 crystallographic point groups. -/
def cpgOrder : Fin 32 → ℕ :=
  ![1, 2, 2, 2, 4, 4, 4, 8, 4, 4, 8, 8, 8, 8, 16, 3,
    6, 6, 6, 12, 6, 6, 12, 12, 12, 12, 24, 12, 24, 24, 24, 48]

/-- The `n`-th entry of a list of integer matrices (`0` past the end). -/
def cpgNth : List (Matrix (Fin 3) (Fin 3) ℤ) → ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | [], _ => 0
  | A :: _, 0 => A
  | _ :: L, n + 1 => cpgNth L n

/-- The elements of the `k`-th representative, as integer matrices acting on coordinates with
respect to the lattice basis. -/
def cpgElems (k : Fin 32) : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  (cpgIndices k).map (cpgNth (cpgHolo (cpgIsHex k)))

/-- Twice the Gram matrix of the lattice basis: `2 • 1` for `ℤ³`; for the hexagonal basis
`|a₁|² = |a₂|² = |a₃|² = 1` and `a₁ · a₂ = -1/2`. -/
def cpgGramZ : Bool → Matrix (Fin 3) (Fin 3) ℤ
  | false => !![2, 0, 0; 0, 2, 0; 0, 0, 2]
  | true => !![2, -1, 0; -1, 2, 0; 0, 0, 2]

/-- The hexagonal lattice basis `a₁ = (1, 0, 0)`, `a₂ = (-1/2, √3/2, 0)`, `a₃ = (0, 0, 1)`, as
the columns of a real matrix. -/
noncomputable def cpgHexBasis : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1 / 2, 0; 0, √3 / 2, 0; 0, 0, 1]

/-- The lattice basis (columns) in Cartesian coordinates: the standard basis of `ℤ³`, or the
hexagonal basis. -/
noncomputable def cpgBasis : Bool → Matrix (Fin 3) (Fin 3) ℝ
  | false => 1
  | true => cpgHexBasis

/-- Entrywise cast of integer matrices to real matrices, as a ring homomorphism. -/
noncomputable def cpgCast : Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) ℝ :=
  (Int.castRingHom ℝ).mapMatrix

/-- The Cartesian matrix `B g B⁻¹` of the map with lattice-coordinate matrix `g`. -/
noncomputable def cpgEmbed (hex : Bool) (g : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  cpgBasis hex * cpgCast g * (cpgBasis hex)⁻¹

/-- The `k`-th representative as a finite set of real 3 × 3 matrices. -/
noncomputable def cpgRealFinset (k : Fin 32) : Finset (Matrix (Fin 3) (Fin 3) ℝ) :=
  (cpgElems k).toFinset.image (cpgEmbed (cpgIsHex k))

/-- The `k`-th representative as a set of real 3 × 3 matrices. -/
noncomputable def cpgRealSet (k : Fin 32) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  ↑(cpgRealFinset k)

/-- A set of real 3 × 3 matrices preserves a rank-3 lattice: for some basis (the columns of an
invertible `B`) every element has an integer matrix in that basis. -/
def CpgPreservesLattice (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) : Prop :=
  ∃ B : Matrix (Fin 3) (Fin 3) ℝ, IsUnit B.det ∧
    ∀ R ∈ G, ∃ n : Matrix (Fin 3) (Fin 3) ℤ, B⁻¹ * R * B = n.map (Int.cast : ℤ → ℝ)

/-- `H` is conjugate to `G` in `O(3)`: `H = P G Pᵀ` for an orthogonal `P`. -/
def CpgConj (G H : Set (Matrix (Fin 3) (Fin 3) ℝ)) : Prop :=
  ∃ P ∈ Matrix.orthogonalGroup (Fin 3) ℝ, H = (fun R => P * R * Pᵀ) '' G

/-! ### Boolean checks on integer matrices -/

/-- The nine entries of a 3 × 3 integer matrix, row by row. -/
def cpgEntries (A : Matrix (Fin 3) (Fin 3) ℤ) : List ℤ :=
  [A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2]

/-- Boolean equality of 3 × 3 integer matrices. -/
def cpgBEq (A B : Matrix (Fin 3) (Fin 3) ℤ) : Bool :=
  cpgEntries A == cpgEntries B

/-- Product of 3 × 3 integer matrices written out entrywise. -/
def cpgMul (A B : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- Powers computed with `cpgMul`. -/
def cpgPow (g : Matrix (Fin 3) (Fin 3) ℤ) : ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => 1
  | n + 1 => cpgMul (cpgPow g n) g

/-- Boolean list membership. -/
def cpgMemB (A : Matrix (Fin 3) (Fin 3) ℤ) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Bool :=
  L.any (cpgBEq A)

/-- Boolean closure under multiplication. -/
def cpgClosedB (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Bool :=
  L.all fun a => L.all fun b => cpgMemB (cpgMul a b) L

/-- Boolean absence of repetitions. -/
def cpgNodupB : List (Matrix (Fin 3) (Fin 3) ℤ) → Bool
  | [] => true
  | A :: L => !cpgMemB A L && cpgNodupB L

/-- Boolean check that every element preserves the form `S`. -/
def cpgGramB (S : Matrix (Fin 3) (Fin 3) ℤ) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Bool :=
  L.all fun g => cpgBEq (cpgMul (cpgMul gᵀ S) g) S

/-- Boolean check that `g` has order 1, 2, 3, 4 or 6. -/
def cpgOrderB (g : Matrix (Fin 3) (Fin 3) ℤ) : Bool :=
  cpgBEq g 1 || (cpgBEq (cpgPow g 2) 1 || (cpgBEq (cpgPow g 3) 1 ||
    (cpgBEq (cpgPow g 4) 1 || cpgBEq (cpgPow g 6) 1)))

/-- Determinant written out (the formula of `Matrix.det_fin_three`). -/
def cpgDet (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
    - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
    + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

/-- Trace written out. -/
def cpgTrace (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 + A 1 1 + A 2 2

theorem cpgBEq_iff (A B : Matrix (Fin 3) (Fin 3) ℤ) : cpgBEq A B = true ↔ A = B := by
  constructor
  · intro h
    have hE : cpgEntries A = cpgEntries B := beq_iff_eq.mp h
    simp only [cpgEntries, List.cons.injEq, eq_self_iff_true, and_true] at hE
    obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := hE
    ext i j
    fin_cases i <;> fin_cases j <;> first | assumption | simp_all
  · rintro rfl
    exact beq_self_eq_true _

theorem cpgMemB_iff (A : Matrix (Fin 3) (Fin 3) ℤ) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) :
    cpgMemB A L = true ↔ A ∈ L := by
  unfold cpgMemB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨B, hB, hAB⟩
    rwa [(cpgBEq_iff A B).mp hAB]
  · intro hA
    exact ⟨A, hA, (cpgBEq_iff A A).mpr rfl⟩

theorem cpgMul_eq (A B : Matrix (Fin 3) (Fin 3) ℤ) : cpgMul A B = A * B := by
  ext i j
  simp [cpgMul, Matrix.mul_apply, Fin.sum_univ_three]

theorem cpgPow_eq (g : Matrix (Fin 3) (Fin 3) ℤ) : ∀ n : ℕ, cpgPow g n = g ^ n
  | 0 => by rw [cpgPow, pow_zero]
  | n + 1 => by rw [cpgPow, cpgMul_eq, cpgPow_eq g n, pow_succ]

theorem cpgClosedB_sound {L : List (Matrix (Fin 3) (Fin 3) ℤ)} (h : cpgClosedB L = true) :
    ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L := by
  intro a ha b hb
  simp only [cpgClosedB, List.all_eq_true] at h
  have hab := h a ha b hb
  rwa [cpgMemB_iff, cpgMul_eq] at hab

theorem cpgNodupB_sound : ∀ L : List (Matrix (Fin 3) (Fin 3) ℤ), cpgNodupB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | A :: L, h => by
    simp only [cpgNodupB, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_, cpgNodupB_sound L h.2⟩
    intro hA
    have hmem : cpgMemB A L = true := (cpgMemB_iff A L).mpr hA
    simp [hmem] at h

theorem cpgGramB_sound {S : Matrix (Fin 3) (Fin 3) ℤ} {L : List (Matrix (Fin 3) (Fin 3) ℤ)}
    (h : cpgGramB S L = true) : ∀ g ∈ L, gᵀ * S * g = S := by
  intro g hg
  simp only [cpgGramB, List.all_eq_true] at h
  have hgS := h g hg
  rwa [cpgBEq_iff, cpgMul_eq, cpgMul_eq] at hgS

theorem cpgOrderB_sound {g : Matrix (Fin 3) (Fin 3) ℤ} (h : cpgOrderB g = true) :
    g = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 4 = 1 ∨ g ^ 6 = 1 := by
  simpa only [cpgOrderB, Bool.or_eq_true, cpgBEq_iff, cpgPow_eq] using h

theorem cpgDet_eq (A : Matrix (Fin 3) (Fin 3) ℤ) : cpgDet A = A.det :=
  (Matrix.det_fin_three A).symm

theorem cpgTrace_eq (A : Matrix (Fin 3) (Fin 3) ℤ) : cpgTrace A = A.trace :=
  (Matrix.trace_fin_three A).symm

/-! ### Kernel evaluation of the checks -/

set_option maxHeartbeats 4000000 in
theorem cpg_one_memB : ∀ k : Fin 32, cpgMemB 1 (cpgElems k) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem cpg_closedB : ∀ k : Fin 32, cpgClosedB (cpgElems k) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem cpg_nodupB : ∀ k : Fin 32, cpgNodupB (cpgElems k) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem cpg_gramB : ∀ k : Fin 32, cpgGramB (cpgGramZ (cpgIsHex k)) (cpgElems k) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem cpg_orderB : ∀ k : Fin 32, (cpgElems k).all cpgOrderB = true := by
  decide +kernel

theorem cpg_length : ∀ k : Fin 32, (cpgElems k).length = cpgOrder k := by
  decide +kernel

/-! ### The finite facts -/

/-- Each representative contains the identity. -/
theorem cpg_one_mem (k : Fin 32) : (1 : Matrix (Fin 3) (Fin 3) ℤ) ∈ cpgElems k :=
  (cpgMemB_iff _ _).mp (cpg_one_memB k)

/-- Each representative is closed under multiplication. -/
theorem cpg_mul_mem (k : Fin 32) :
    ∀ a ∈ cpgElems k, ∀ b ∈ cpgElems k, a * b ∈ cpgElems k :=
  cpgClosedB_sound (cpg_closedB k)

/-- The element lists have no repetitions. -/
theorem cpg_nodup (k : Fin 32) : (cpgElems k).Nodup :=
  cpgNodupB_sound _ (cpg_nodupB k)

/-- Each element preserves the integral Gram form of its lattice basis. -/
theorem cpg_preserves_gram (k : Fin 32) :
    ∀ g ∈ cpgElems k, gᵀ * cpgGramZ (cpgIsHex k) * g = cpgGramZ (cpgIsHex k) :=
  cpgGramB_sound (cpg_gramB k)

/-- Every element has order 1, 2, 3, 4 or 6. -/
theorem cpg_element_orders (k : Fin 32) :
    ∀ g ∈ cpgElems k, g = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 4 = 1 ∨ g ^ 6 = 1 := by
  intro g hg
  have hall := cpg_orderB k
  rw [List.all_eq_true] at hall
  exact cpgOrderB_sound (hall g hg)

/-! ### Real realizations -/

theorem cpgCast_apply (g : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    cpgCast g i j = (g i j : ℝ) :=
  rfl

theorem cpgCast_injective : Function.Injective cpgCast := by
  intro a b h
  ext i j
  have hij : cpgCast a i j = cpgCast b i j := by rw [h]
  rwa [cpgCast_apply, cpgCast_apply, Int.cast_inj] at hij

theorem cpgCast_transpose (g : Matrix (Fin 3) (Fin 3) ℤ) : cpgCast gᵀ = (cpgCast g)ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, cpgCast_apply]

theorem cpgCast_det (g : Matrix (Fin 3) (Fin 3) ℤ) : (cpgCast g).det = (g.det : ℝ) := by
  simp [Matrix.det_fin_three, cpgCast_apply]

theorem cpgCast_trace (g : Matrix (Fin 3) (Fin 3) ℤ) : (cpgCast g).trace = (g.trace : ℝ) := by
  simp [Matrix.trace_fin_three, cpgCast_apply]

theorem cpgHexBasis_det : cpgHexBasis.det = √3 / 2 := by
  norm_num [cpgHexBasis, Matrix.det_fin_three]

theorem cpgBasis_det_ne_zero : ∀ hex : Bool, (cpgBasis hex).det ≠ 0
  | false => by simp [cpgBasis]
  | true => by
      change cpgHexBasis.det ≠ 0
      rw [cpgHexBasis_det]
      positivity

theorem cpgBasis_isUnit_det (hex : Bool) : IsUnit (cpgBasis hex).det :=
  isUnit_iff_ne_zero.mpr (cpgBasis_det_ne_zero hex)

/-- The lattice bases have Gram matrix `cpgGramZ / 2`. -/
theorem cpgBasis_gram : ∀ hex : Bool,
    (cpgBasis hex)ᵀ * cpgBasis hex = (1 / 2 : ℝ) • cpgCast (cpgGramZ hex)
  | false => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cpgBasis, cpgGramZ, cpgCast_apply, Matrix.one_apply] <;> norm_num
  | true => by
      have h3 : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cpgBasis, cpgHexBasis, cpgGramZ, cpgCast_apply, Matrix.mul_apply,
          Fin.sum_univ_three] <;> nlinarith [h3]

theorem cpg_inv_conj_cancel {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det)
    (X : Matrix (Fin 3) (Fin 3) ℝ) : P⁻¹ * (P * X * P⁻¹) * P = X := by
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one,
    Matrix.nonsing_inv_mul_cancel_left _ _ hP]

theorem cpg_conj_injective {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det) :
    Function.Injective fun R : Matrix (Fin 3) (Fin 3) ℝ => P * R * P⁻¹ := by
  intro R S h
  have h' : P * R * P⁻¹ = P * S * P⁻¹ := h
  rw [← cpg_inv_conj_cancel hP R, h', cpg_inv_conj_cancel hP S]

theorem cpg_trace_conj {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : (P * R * P⁻¹).trace = R.trace := by
  rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]

theorem cpgEmbed_injective (hex : Bool) : Function.Injective (cpgEmbed hex) := by
  intro a b h
  exact cpgCast_injective (cpg_conj_injective (cpgBasis_isUnit_det hex) h)

/-- If `Gᵀ (Bᵀ B) G = Bᵀ B` then `B G B⁻¹` is orthogonal. -/
theorem cpg_conj_orthogonal (B G : Matrix (Fin 3) (Fin 3) ℝ) (hB : IsUnit B.det)
    (hG : Gᵀ * (Bᵀ * B * G) = Bᵀ * B) : (B * G * B⁻¹)ᵀ * (B * G * B⁻¹) = 1 := by
  calc (B * G * B⁻¹)ᵀ * (B * G * B⁻¹)
      = B⁻¹ᵀ * (Gᵀ * (Bᵀ * B * G)) * B⁻¹ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = B⁻¹ᵀ * (Bᵀ * B) * B⁻¹ := by rw [hG]
    _ = (B * B⁻¹)ᵀ * (B * B⁻¹) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hB, Matrix.transpose_one, Matrix.one_mul]

theorem cpgEmbed_mem_orthogonal (hex : Bool) (g : Matrix (Fin 3) (Fin 3) ℤ)
    (hGram : gᵀ * cpgGramZ hex * g = cpgGramZ hex) :
    cpgEmbed hex g ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hcast : (cpgCast g)ᵀ * cpgCast (cpgGramZ hex) * cpgCast g = cpgCast (cpgGramZ hex) := by
    simpa only [map_mul, cpgCast_transpose] using congrArg (⇑cpgCast) hGram
  have hQ : (cpgCast g)ᵀ * ((cpgBasis hex)ᵀ * cpgBasis hex * cpgCast g) =
      (cpgBasis hex)ᵀ * cpgBasis hex := by
    rw [cpgBasis_gram hex, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hcast]
  exact cpg_conj_orthogonal (cpgBasis hex) (cpgCast g) (cpgBasis_isUnit_det hex) hQ

/-- The `k`-th realization has `cpgOrder k` elements. -/
theorem cpgRealFinset_card (k : Fin 32) : (cpgRealFinset k).card = cpgOrder k := by
  rw [cpgRealFinset, Finset.card_image_of_injective _ (cpgEmbed_injective _),
    List.toFinset_card_of_nodup (cpg_nodup k), cpg_length k]

/-- Each realization is finite. -/
theorem cpgRealSet_finite (k : Fin 32) : (cpgRealSet k).Finite :=
  (cpgRealFinset k).finite_toSet

/-- Each realization contains the identity. -/
theorem cpgRealSet_one (k : Fin 32) : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ cpgRealSet k := by
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  refine ⟨1, Finset.mem_coe.mpr (List.mem_toFinset.mpr (cpg_one_mem k)), ?_⟩
  rw [cpgEmbed, map_one, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ (cpgBasis_isUnit_det (cpgIsHex k))]

/-- Each realization is closed under multiplication. -/
theorem cpgRealSet_mul (k : Fin 32) :
    ∀ R ∈ cpgRealSet k, ∀ S ∈ cpgRealSet k, R * S ∈ cpgRealSet k := by
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have ha' : a ∈ cpgElems k := List.mem_toFinset.mp (Finset.mem_coe.mp ha)
  have hb' : b ∈ cpgElems k := List.mem_toFinset.mp (Finset.mem_coe.mp hb)
  refine ⟨a * b, Finset.mem_coe.mpr (List.mem_toFinset.mpr (cpg_mul_mem k a ha' b hb')), ?_⟩
  simp only [cpgEmbed, map_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (cpgBasis_isUnit_det (cpgIsHex k))]

/-- Each realization consists of orthogonal matrices. -/
theorem cpgRealSet_orthogonal (k : Fin 32) :
    ∀ R ∈ cpgRealSet k, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  rintro _ ⟨g, hg, rfl⟩
  exact cpgEmbed_mem_orthogonal _ g
    (cpg_preserves_gram k g (List.mem_toFinset.mp (Finset.mem_coe.mp hg)))

/-- Each realization preserves a rank-3 lattice. -/
theorem cpgRealSet_preservesLattice (k : Fin 32) : CpgPreservesLattice (cpgRealSet k) := by
  refine ⟨cpgBasis (cpgIsHex k), cpgBasis_isUnit_det _, ?_⟩
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  rintro _ ⟨g, -, rfl⟩
  exact ⟨g, cpg_inv_conj_cancel (cpgBasis_isUnit_det (cpgIsHex k)) (cpgCast g)⟩

/-! ### Conjugacy invariant: elements counted by determinant and trace -/

/-- Number of elements of a finite set of real matrices with determinant `d` and trace `t`. -/
noncomputable def cpgTypeCountR (S : Finset (Matrix (Fin 3) (Fin 3) ℝ)) (d t : ℤ) : ℕ :=
  (S.filter fun R => R.det = (d : ℝ) ∧ R.trace = (t : ℝ)).card

/-- The same count for an integer representative, computed on its list. -/
def cpgTypeCount (k : Fin 32) (d t : ℤ) : ℕ :=
  ((cpgElems k).filter fun g => cpgDet g == d && cpgTrace g == t).length

/-- The ten (determinant, trace) types that occur: `1, 2, 3, 4, 6` and `-1, m, -3, -4, -6`. -/
def cpgTypes : List (ℤ × ℤ) :=
  [(1, 3), (1, -1), (1, 0), (1, 1), (1, 2), (-1, -3), (-1, 1), (-1, 0), (-1, -1), (-1, -2)]

/-- The vector of type counts of the `k`-th representative. -/
def cpgSignature (k : Fin 32) : List ℕ :=
  cpgTypes.map fun dt => cpgTypeCount k dt.1 dt.2

/-- The type-count vectors, precomputed. -/
def cpgSigTable : Fin 32 → List ℕ :=
  ![[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [1, 1, 0, 0, 0, 1, 1, 0, 0, 0],
    [1, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 2, 0, 0, 0],
    [1, 3, 0, 0, 0, 1, 3, 0, 0, 0],
    [1, 1, 0, 2, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 2, 0],
    [1, 1, 0, 2, 0, 1, 1, 0, 2, 0],
    [1, 5, 0, 2, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 2, 0, 0, 4, 0, 0, 0],
    [1, 3, 0, 0, 0, 0, 2, 0, 2, 0],
    [1, 5, 0, 2, 0, 1, 5, 0, 2, 0],
    [1, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 2, 0, 0, 1, 0, 2, 0, 0],
    [1, 3, 2, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 2, 0, 0, 0, 3, 0, 0, 0],
    [1, 3, 2, 0, 0, 1, 3, 2, 0, 0],
    [1, 1, 2, 0, 2, 0, 0, 0, 0, 0],
    [1, 0, 2, 0, 0, 0, 1, 0, 0, 2],
    [1, 1, 2, 0, 2, 1, 1, 2, 0, 2],
    [1, 7, 2, 0, 2, 0, 0, 0, 0, 0],
    [1, 1, 2, 0, 2, 0, 6, 0, 0, 0],
    [1, 3, 2, 0, 0, 0, 4, 0, 0, 2],
    [1, 7, 2, 0, 2, 1, 7, 2, 0, 2],
    [1, 3, 8, 0, 0, 0, 0, 0, 0, 0],
    [1, 3, 8, 0, 0, 1, 3, 8, 0, 0],
    [1, 9, 8, 6, 0, 0, 0, 0, 0, 0],
    [1, 3, 8, 0, 0, 0, 6, 0, 6, 0],
    [1, 9, 8, 6, 0, 1, 9, 8, 6, 0]]

set_option maxHeartbeats 4000000 in
theorem cpgSignature_eq : ∀ k : Fin 32, cpgSignature k = cpgSigTable k := by
  decide +kernel

theorem cpgSigTable_injective : ∀ k l : Fin 32, cpgSigTable k = cpgSigTable l → k = l := by
  decide +kernel

theorem cpgTypeCountR_conj (S : Finset (Matrix (Fin 3) (Fin 3) ℝ))
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det) (d t : ℤ) :
    cpgTypeCountR (S.image fun R => P * R * P⁻¹) d t = cpgTypeCountR S d t := by
  unfold cpgTypeCountR
  rw [Finset.filter_image, Finset.card_image_of_injective _ (cpg_conj_injective hP)]
  apply congrArg (fun T : Finset (Matrix (Fin 3) (Fin 3) ℝ) => T.card)
  apply Finset.filter_congr
  intro R _
  simp only [Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det P).mpr hP), cpg_trace_conj hP]

theorem cpg_typeCount_int (k : Fin 32) (d t : ℤ) :
    ((cpgElems k).toFinset.filter fun g => g.det = d ∧ g.trace = t).card =
      cpgTypeCount k d t := by
  unfold cpgTypeCount
  rw [← List.toFinset_card_of_nodup ((cpg_nodup k).filter _), List.toFinset_filter]
  congr 1
  apply Finset.filter_congr
  intro g _
  simp [cpgDet_eq, cpgTrace_eq]

theorem cpgTypeCountR_real (k : Fin 32) (d t : ℤ) :
    cpgTypeCountR (cpgRealFinset k) d t = cpgTypeCount k d t := by
  have hsplit : cpgRealFinset k = ((cpgElems k).toFinset.image cpgCast).image
      (fun R => cpgBasis (cpgIsHex k) * R * (cpgBasis (cpgIsHex k))⁻¹) := by
    rw [Finset.image_image]
    rfl
  rw [hsplit, cpgTypeCountR_conj _ (cpgBasis_isUnit_det (cpgIsHex k))]
  unfold cpgTypeCountR
  rw [Finset.filter_image, Finset.card_image_of_injective _ cpgCast_injective,
    ← cpg_typeCount_int k d t]
  congr 1
  apply Finset.filter_congr
  intro g _
  simp only [cpgCast_det, cpgCast_trace, Int.cast_inj]

/-- Representatives that are conjugate in `GL(3, ℝ)` coincide. -/
theorem cpg_eq_of_conj {k l : Fin 32} {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det)
    (hconj : cpgRealFinset l = (cpgRealFinset k).image fun R => P * R * P⁻¹) : k = l := by
  apply cpgSigTable_injective
  rw [← cpgSignature_eq, ← cpgSignature_eq]
  unfold cpgSignature
  congr 1
  funext dt
  show cpgTypeCount k dt.1 dt.2 = cpgTypeCount l dt.1 dt.2
  rw [← cpgTypeCountR_real, ← cpgTypeCountR_real, hconj, cpgTypeCountR_conj _ hP]

/-- Distinct representatives are not conjugate in `GL(3, ℝ)`. -/
theorem cpg_not_conj {k l : Fin 32} (hkl : k ≠ l) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : IsUnit P.det) :
    cpgRealFinset l ≠ (cpgRealFinset k).image fun R => P * R * P⁻¹ :=
  fun hconj => hkl (cpg_eq_of_conj hP hconj)

/-- Uniqueness half of the classification: a set is `O(3)`-conjugate to at most one
representative. -/
theorem cpg_classification_unique (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) {k l : Fin 32}
    (hk : CpgConj G (cpgRealSet k)) (hl : CpgConj G (cpgRealSet l)) : k = l := by
  obtain ⟨P, hP, hPk⟩ := hk
  obtain ⟨Q, hQ, hQl⟩ := hl
  have hPP : Pᵀ * P = 1 := by simpa only [Matrix.mem_orthogonalGroup_iff'] using hP
  have hQQ : Q * Qᵀ = 1 := by simpa only [Matrix.mem_orthogonalGroup_iff] using hQ
  have hright : Q * Pᵀ * (P * Qᵀ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hPP, Matrix.one_mul, hQQ]
  have hinv : (Q * Pᵀ)⁻¹ = P * Qᵀ := Matrix.inv_eq_right_inv hright
  have hcancel : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, Pᵀ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hset : cpgRealSet l = (fun R => Q * Pᵀ * R * (Q * Pᵀ)⁻¹) '' cpgRealSet k := by
    rw [hQl, hPk, Set.image_image, hinv]
    apply Set.image_congr
    intro X _
    simp only [Matrix.mul_assoc, hcancel]
  apply cpg_eq_of_conj (Matrix.isUnit_det_of_right_inverse hright)
  rw [← Finset.coe_inj, Finset.coe_image]
  exact hset

end Coelestis.SolidState
