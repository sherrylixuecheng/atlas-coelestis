import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# The 32 crystallographic point groups in three dimensions (SS-12)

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

**Assumptions.** None beyond the hypotheses of the theorems; `G` is a finite set of orthogonal
matrices containing `1` and closed under multiplication (so a subgroup of `O(3)`).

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

/-- Proof auxiliary · Recursive integer matrix powers agree with standard powers. -/
theorem cpgPow_eq (g : Matrix (Fin 3) (Fin 3) ℤ) : ∀ n : ℕ, cpgPow g n = g ^ n := by
  sorry

/-- Proof auxiliary · Closure check certifies multiplication closure. -/
theorem cpgClosedB_sound {L : List (Matrix (Fin 3) (Fin 3) ℤ)} (h : cpgClosedB L = true) :
    ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L := by
  sorry

/-- Proof auxiliary · Duplicate check certifies list nodup. -/
theorem cpgNodupB_sound : ∀ L : List (Matrix (Fin 3) (Fin 3) ℤ), cpgNodupB L = true → L.Nodup := by
  sorry

/-- Proof auxiliary · Gram check certifies preservation of the integer form. -/
theorem cpgGramB_sound {S : Matrix (Fin 3) (Fin 3) ℤ} {L : List (Matrix (Fin 3) (Fin 3) ℤ)}
    (h : cpgGramB S L = true) : ∀ g ∈ L, gᵀ * S * g = S := by
  sorry

/-- Proof auxiliary · Order check certifies a permitted power is the identity. -/
theorem cpgOrderB_sound {g : Matrix (Fin 3) (Fin 3) ℤ} (h : cpgOrderB g = true) :
    g = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 4 = 1 ∨ g ^ 6 = 1 := by
  sorry

/-- Proof auxiliary · Computed determinant of an integer matrix agrees with its determinant. -/
theorem cpgDet_eq (A : Matrix (Fin 3) (Fin 3) ℤ) : cpgDet A = A.det := by
  sorry

/-- Proof auxiliary · Computed trace of an integer matrix agrees with its trace. -/
theorem cpgTrace_eq (A : Matrix (Fin 3) (Fin 3) ℤ) : cpgTrace A = A.trace := by
  sorry

set_option maxHeartbeats 4000000 in
/-- Proof auxiliary · Identity membership check for all 32 representative lists. -/
theorem cpg_one_memB : ∀ k : Fin 32, cpgMemB 1 (cpgElems k) = true := by
  sorry

set_option maxHeartbeats 4000000 in
/-- Proof auxiliary · Multiplication closure check for all 32 representative lists. -/
theorem cpg_closedB : ∀ k : Fin 32, cpgClosedB (cpgElems k) = true := by
  sorry

set_option maxHeartbeats 4000000 in
/-- Proof auxiliary · Duplicate check for all 32 representative lists. -/
theorem cpg_nodupB : ∀ k : Fin 32, cpgNodupB (cpgElems k) = true := by
  sorry

set_option maxHeartbeats 4000000 in
/-- Proof auxiliary · Gram check for all 32 representative lists. -/
theorem cpg_gramB : ∀ k : Fin 32, cpgGramB (cpgGramZ (cpgIsHex k)) (cpgElems k) = true := by
  sorry

set_option maxHeartbeats 4000000 in
/-- Proof auxiliary · Permitted order check for all 32 representative lists. -/
theorem cpg_orderB : ∀ k : Fin 32, (cpgElems k).all cpgOrderB = true := by
  sorry

/-- Proof auxiliary · Lengths of the representative lists equal the tabulated orders. -/
theorem cpg_length : ∀ k : Fin 32, (cpgElems k).length = cpgOrder k := by
  sorry

/-- Each representative contains the identity. -/
theorem cpg_one_mem (k : Fin 32) : (1 : Matrix (Fin 3) (Fin 3) ℤ) ∈ cpgElems k := by
  sorry

/-- Each representative is closed under multiplication. -/
theorem cpg_mul_mem (k : Fin 32) :
    ∀ a ∈ cpgElems k, ∀ b ∈ cpgElems k, a * b ∈ cpgElems k := by
  sorry

/-- The element lists have no repetitions. -/
theorem cpg_nodup (k : Fin 32) : (cpgElems k).Nodup := by
  sorry

/-- Each element preserves the integral Gram form of its lattice basis. -/
theorem cpg_preserves_gram (k : Fin 32) :
    ∀ g ∈ cpgElems k, gᵀ * cpgGramZ (cpgIsHex k) * g = cpgGramZ (cpgIsHex k) := by
  sorry

/-- Every element has order 1, 2, 3, 4 or 6. -/
theorem cpg_element_orders (k : Fin 32) :
    ∀ g ∈ cpgElems k, g = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 4 = 1 ∨ g ^ 6 = 1 := by
  sorry

/-- Formalization result · Casting integer matrices to real matrices is injective. -/
theorem cpgCast_injective : Function.Injective cpgCast := by
  sorry

/-- Proof auxiliary · Casting integer matrices to real matrices commutes with transposition. -/
theorem cpgCast_transpose (g : Matrix (Fin 3) (Fin 3) ℤ) : cpgCast gᵀ = (cpgCast g)ᵀ := by
  sorry

/-- Formalization result · Casting a three-by-three integer matrix to reals preserves determinant. -/
theorem cpgCast_det (g : Matrix (Fin 3) (Fin 3) ℤ) : (cpgCast g).det = (g.det : ℝ) := by
  sorry

/-- Proof auxiliary · Determinant of the hexagonal basis is the square root of three over two. -/
theorem cpgHexBasis_det : cpgHexBasis.det = √3 / 2 := by
  sorry

/-- Proof auxiliary · Both crystallographic bases have nonzero determinants. -/
theorem cpgBasis_det_ne_zero : ∀ hex : Bool, (cpgBasis hex).det ≠ 0 := by
  sorry

/-- Proof auxiliary · Basis Gram matrix is half the cast integer Gram matrix. -/
theorem cpgBasis_gram : ∀ hex : Bool,
    (cpgBasis hex)ᵀ * cpgBasis hex = (1 / 2 : ℝ) • cpgCast (cpgGramZ hex) := by
  sorry

/-- Proof auxiliary · Inverse conjugation cancels conjugation by an invertible real matrix. -/
theorem cpg_inv_conj_cancel {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det)
    (X : Matrix (Fin 3) (Fin 3) ℝ) : P⁻¹ * (P * X * P⁻¹) * P = X := by
  sorry

/-- Formalization result · Conjugation by an invertible real matrix is injective. -/
theorem cpg_conj_injective {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det) :
    Function.Injective fun R : Matrix (Fin 3) (Fin 3) ℝ => P * R * P⁻¹ := by
  sorry

/-- Formalization result · Conjugation by an invertible real matrix preserves trace. -/
theorem cpg_trace_conj {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : (P * R * P⁻¹).trace = R.trace := by
  sorry

/-- Proof auxiliary · The lattice-basis embedding of integer matrices is injective. -/
theorem cpgEmbed_injective (hex : Bool) : Function.Injective (cpgEmbed hex) := by
  sorry

/-- Formalization result · Gram preservation implies orthogonality after a basis change. -/
theorem cpg_conj_orthogonal (B G : Matrix (Fin 3) (Fin 3) ℝ) (hB : IsUnit B.det)
    (hG : Gᵀ * (Bᵀ * B * G) = Bᵀ * B) : (B * G * B⁻¹)ᵀ * (B * G * B⁻¹) = 1 := by
  sorry

/-- Formalization result · Integer Gram preservation implies orthogonality of the lattice-basis embedding. -/
theorem cpgEmbed_mem_orthogonal (hex : Bool) (g : Matrix (Fin 3) (Fin 3) ℤ)
    (hGram : gᵀ * cpgGramZ hex * g = cpgGramZ hex) :
    cpgEmbed hex g ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  sorry

/-- The `k`-th realization has `cpgOrder k` elements. -/
theorem cpgRealFinset_card (k : Fin 32) : (cpgRealFinset k).card = cpgOrder k := by
  sorry

/-- Each realization is finite. -/
theorem cpgRealSet_finite (k : Fin 32) : (cpgRealSet k).Finite := by
  sorry

/-- Each realization contains the identity. -/
theorem cpgRealSet_one (k : Fin 32) : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ cpgRealSet k := by
  sorry

/-- Each realization is closed under multiplication. -/
theorem cpgRealSet_mul (k : Fin 32) :
    ∀ R ∈ cpgRealSet k, ∀ S ∈ cpgRealSet k, R * S ∈ cpgRealSet k := by
  sorry

/-- Each realization consists of orthogonal matrices. -/
theorem cpgRealSet_orthogonal (k : Fin 32) :
    ∀ R ∈ cpgRealSet k, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  sorry

/-- Each realization preserves a rank-3 lattice. -/
theorem cpgRealSet_preservesLattice (k : Fin 32) : CpgPreservesLattice (cpgRealSet k) := by
  sorry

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
/-- Proof auxiliary · Computed representative signatures agree with the tabulated signatures. -/
theorem cpgSignature_eq : ∀ k : Fin 32, cpgSignature k = cpgSigTable k := by
  sorry

/-- Proof auxiliary · The signature table is injective on 32 labels. -/
theorem cpgSigTable_injective : ∀ k l : Fin 32, cpgSigTable k = cpgSigTable l → k = l := by
  sorry

/-- Formalization result · Real determinant–trace counts are invariant under conjugation. -/
theorem cpgTypeCountR_conj (S : Finset (Matrix (Fin 3) (Fin 3) ℝ))
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det) (d t : ℤ) :
    cpgTypeCountR (S.image fun R => P * R * P⁻¹) d t = cpgTypeCountR S d t := by
  sorry

/-- Proof auxiliary · Computed integer determinant–trace counts equal filtered cardinalities. -/
theorem cpg_typeCount_int (k : Fin 32) (d t : ℤ) :
    ((cpgElems k).toFinset.filter fun g => g.det = d ∧ g.trace = t).card =
      cpgTypeCount k d t := by
  sorry

/-- Proof auxiliary · The real representative realizes the computed integer determinant–trace counts. -/
theorem cpgTypeCountR_real (k : Fin 32) (d t : ℤ) :
    cpgTypeCountR (cpgRealFinset k) d t = cpgTypeCount k d t := by
  sorry

/-- Conjugate crystallographic point-group representatives have the same label. -/
theorem cpg_eq_of_conj {k l : Fin 32} {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det)
    (hconj : cpgRealFinset l = (cpgRealFinset k).image fun R => P * R * P⁻¹) : k = l := by
  sorry

/-- Distinct representatives are not conjugate in `GL(3, ℝ)`. -/
theorem cpg_not_conj {k l : Fin 32} (hkl : k ≠ l) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : IsUnit P.det) :
    cpgRealFinset l ≠ (cpgRealFinset k).image fun R => P * R * P⁻¹ := by
  sorry

/-- Uniqueness half of the classification: a set is `O(3)`-conjugate to at most one
representative. -/
theorem cpg_classification_unique (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) {k l : Fin 32}
    (hk : CpgConj G (cpgRealSet k)) (hl : CpgConj G (cpgRealSet l)) : k = l := by
  sorry

theorem cpgBEq_iff (A B : Matrix (Fin 3) (Fin 3) ℤ) : cpgBEq A B = true ↔ A = B := by
  sorry

theorem cpgMemB_iff (A : Matrix (Fin 3) (Fin 3) ℤ) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) :
    cpgMemB A L = true ↔ A ∈ L := by
  sorry

theorem cpgMul_eq (A B : Matrix (Fin 3) (Fin 3) ℤ) : cpgMul A B = A * B := by
  sorry

theorem cpgCast_apply (g : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    cpgCast g i j = (g i j : ℝ) := by
  sorry

theorem cpgCast_trace (g : Matrix (Fin 3) (Fin 3) ℤ) : (cpgCast g).trace = (g.trace : ℝ) := by
  sorry

theorem cpgBasis_isUnit_det (hex : Bool) : IsUnit (cpgBasis hex).det := by
  sorry

end Coelestis.SolidState
