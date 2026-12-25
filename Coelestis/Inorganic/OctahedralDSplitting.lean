import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Octahedral splitting of a D term: the one-electron Orgel diagram (IC-06)

Theory. Orgel (1955) drew the energies of the terms of a d^n ion as functions of the cubic
ligand-field strength Dq. For a D term (one d electron, d¹, or one d hole, d⁹) the diagram is
two straight lines, E_g at +6 Dq and T₂g at −4 Dq. This file derives that diagram from the
octahedral symmetry of the ligand-field operator.

Setting. The five real d orbitals
`xy, yz, zx, u = (x² − y²)/2, v = (2z² − x² − y²)/(2√3)` (index order 0,…,4) span a
5-dimensional real space. Two rotations generate the octahedral rotation group O:
`C₄` about z, acting on coordinates by `(x, y, z) ↦ (y, −x, z)`, and `C₃` about (1,1,1),
acting by `(x, y, z) ↦ (y, z, x)`. The matrices `c4Matrix` and `c3Matrix` are written
explicitly; `c4Matrix_induced` and `c3Matrix_induced` prove that they are the induced action
on the five quadratic functions (column j holds the expansion of the substituted orbital j),
and `c4Matrix_orthogonal`, `c3Matrix_orthogonal` prove they are orthogonal.

Assumptions, each explicit.
* The ligand-field operator is any real 5×5 matrix `H` commuting with both generators
  (octahedral invariance). Symmetry of `H` is not needed.
* Barycentre: `trace H = 0`.
* Definition of Dq: the gap between the two invariant levels is `10 Dq`, measured as
  `H 3 3 − H 0 0` (the x² − y² diagonal entry minus the xy diagonal entry).
* For d⁹ the one-hole Hamiltonian is `−H` (electron–hole conjugation of a single hole in a
  filled shell); this is a model input.

Derived. `commutant_form` (Schur's lemma for the representation T₂ ⊕ E of O on d orbitals):
any `H` commuting with both generators equals `e • P_eg + t • P_t2g` with `e = H 3 3`,
`t = H 0 0`. The proof solves the commutation relations entry by entry: `C₄` separates the
eigenspaces {xy, u}, {v}, {yz, zx}; `C₃` permutes xy → yz → zx and rotates (u, v) by 120°,
which forces the t₂g entries equal, kills the xy–u coupling and forces the two e_g entries
equal. With the barycentre (`2e + 3t = 0`) and `e − t = 10 Dq` one obtains `e = 6 Dq`,
`t = −4 Dq` (`octahedral_d_levels`), eigenvectors on each block (`eg_eigen`, `t2g_eigen`)
and the inverted order for one hole (`d9_hole_levels`). `s4_induced_eq_c4_inv` shows that the
improper S₄ rotation of a tetrahedron acts on d orbitals by `c4Matrixᵀ` (the inverse of the C₄
matrix), and `tetrahedral_commutant_form` shows that an operator commuting with S₄ and C₃ has
the same two-level form.

Not covered here. The many-electron high-spin terms (F/P mixing for d², d³, d⁷, d⁸ and the
⁵D/⁶S terms of d⁴, d⁵, d⁶) are derived in `Coelestis.Inorganic.OctahedralFTermOrgel`. Racah
parameters, spin–orbit coupling, and the sign and size of Dq in a given geometry (for instance
Dq_tet = −(4/9) Dq_oct in the point-charge model) are not proved.

Catalogue id: IC-06. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix

/-- The five real d orbitals `xy, yz, zx, (x² − y²)/2, (2z² − x² − y²)/(2√3)` as functions of
the Cartesian coordinates. -/
noncomputable def dOrbital (j : Fin 5) (x y z : ℝ) : ℝ :=
  ![x * y, y * z, z * x, (x ^ 2 - y ^ 2) / 2, (2 * z ^ 2 - x ^ 2 - y ^ 2) / (2 * Real.sqrt 3)] j

/-- The C₄ rotation about z on the d orbitals; column j is the image of orbital j. -/
def c4Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-1, 0, 0, 0, 0;
      0, 0, 1, 0, 0;
      0, -1, 0, 0, 0;
      0, 0, 0, -1, 0;
      0, 0, 0, 0, 1]

/-- The C₃ rotation about (1,1,1) on the d orbitals; column j is the image of orbital j. -/
noncomputable def c3Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 1, 0, 0;
      1, 0, 0, 0, 0;
      0, 1, 0, 0, 0;
      0, 0, 0, -1 / 2, Real.sqrt 3 / 2;
      0, 0, 0, -(Real.sqrt 3 / 2), -1 / 2]

/-- Projector onto the e_g orbitals `x² − y²`, `z²`. -/
def projEg : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![0, 0, 0, 1, 1]

/-- Projector onto the t₂g orbitals `xy`, `yz`, `zx`. -/
def projT2g : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 1, 0, 0]

private lemma sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity

private lemma sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- `c4Matrix` is the action of `(x, y, z) ↦ (y, −x, z)` on the five d orbitals. -/
theorem c4Matrix_induced (j : Fin 5) (x y z : ℝ) :
    dOrbital j y (-x) z = ∑ i, c4Matrix i j * dOrbital i x y z := by
  fin_cases j <;>
    simp [dOrbital, c4Matrix, Fin.sum_univ_five] <;> ring

/-- `c3Matrix` is the action of `(x, y, z) ↦ (y, z, x)` on the five d orbitals. -/
theorem c3Matrix_induced (j : Fin 5) (x y z : ℝ) :
    dOrbital j y z x = ∑ i, c3Matrix i j * dOrbital i x y z := by
  have hs := sqrt3_ne
  have hss := sqrt3_sq
  have hinv : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
    rw [inv_eq_one_div, div_eq_div_iff hs (by norm_num)]
    linarith [hss]
  fin_cases j <;>
    simp [dOrbital, c3Matrix, Fin.sum_univ_five, div_eq_mul_inv, hinv] <;>
    ring_nf
  simp [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  ring

/-- The improper S₄ rotation `(x, y, z) ↦ (y, −x, −z)` of a tetrahedron equals inversion
times C₄⁻¹; since d orbitals are even under inversion, it acts on them by `c4Matrixᵀ`, the
inverse of the C₄ matrix. -/
theorem s4_induced_eq_c4_inv (j : Fin 5) (x y z : ℝ) :
    dOrbital j y (-x) (-z) = ∑ i, c4Matrixᵀ i j * dOrbital i x y z := by
  fin_cases j <;>
    simp [dOrbital, c4Matrix, Fin.sum_univ_five] <;> ring

theorem c4Matrix_orthogonal : c4Matrixᵀ * c4Matrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c4Matrix, Matrix.mul_apply, Fin.sum_univ_five]

theorem c3Matrix_orthogonal : c3Matrixᵀ * c3Matrix = 1 := by
  have hss := sqrt3_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c3Matrix, Matrix.mul_apply, Fin.sum_univ_five] <;>
    ring_nf <;>
    simp [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] <;>
    norm_num

/-- Schur's lemma for the cubic field on d orbitals: an operator commuting with C₄ and C₃ is
`e` on the e_g pair and `t` on the t₂g triple. -/
theorem commutant_form (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H) :
    H = H 3 3 • projEg + H 0 0 • projT2g := by
  have e4 : ∀ i j, (H * c4Matrix) i j = (c4Matrix * H) i j := fun i j => by rw [hC4]
  have e3 : ∀ i j, (H * c3Matrix) i j = (c3Matrix * H) i j := fun i j => by rw [hC3]
  -- consequences of C₄ (rational coefficients)
  have a := e4 0 1; have b := e4 0 2; have c := e4 1 0; have d := e4 2 0
  have f := e4 0 4; have g := e4 4 0; have h := e4 3 4; have k := e4 4 3
  have l := e4 1 3; have m := e4 2 3; have n := e4 3 1; have o := e4 3 2
  have p := e4 1 4; have q := e4 2 4; have r := e4 4 1; have t := e4 4 2
  have u := e4 1 1; have v := e4 1 2
  simp [Matrix.mul_apply, Fin.sum_univ_five, c4Matrix] at a b c d f g h k l m n o p q r t u v
  -- consequences of C₃
  have c10 := e3 1 0; have c21 := e3 2 1; have c01 := e3 0 1; have c13 := e3 1 3
  have c30 := e3 3 0; have c34 := e3 3 4; have c02 := e3 0 2; have c03 := e3 0 3
  simp [Matrix.mul_apply, Fin.sum_univ_five, c3Matrix] at c10 c21 c01 c13 c30 c34 c02 c03
  have z01 : H 0 1 = 0 := by linarith
  have z02 : H 0 2 = 0 := by linarith
  have z12 : H 1 2 = 0 := by linarith
  have z21 : H 2 1 = 0 := by linarith
  have z04 : H 0 4 = 0 := by linarith
  have z40 : H 4 0 = 0 := by linarith
  have z34 : H 3 4 = 0 := by linarith
  have z13 : H 1 3 = 0 := by linarith
  have z14 : H 1 4 = 0 := by linarith
  have z31 : H 3 1 = 0 := by linarith
  have z03 : H 0 3 = 0 := by rw [← c13, z13, z14]; ring
  have z30 : H 3 0 = 0 := by
    rw [z31, z40] at c30
    linarith
  have hEg : H 4 4 = H 3 3 := by
    rw [z34] at c34
    have hs : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have hEq : Real.sqrt 3 / 2 * (H 4 4 - H 3 3) = 0 := by linarith
    rcases mul_eq_zero.mp hEq with hZero | hZero
    · exact absurd hZero hs
    · linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projEg, projT2g] <;> linarith

/-- Barycentre and `e − t = 10 Dq` fix the two octahedral D-term levels: e_g at `6 Dq`, t₂g at
`−4 Dq`. -/
theorem octahedral_d_levels (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    H = (6 * Dq) • projEg + (-4 * Dq) • projT2g := by
  have hForm := commutant_form H hC4 hC3
  have hTr : 2 * H 3 3 + 3 * H 0 0 = 0 := by
    have hBary' := hBary
    rw [hForm] at hBary'
    simp [Matrix.trace, Fin.sum_univ_five, projEg, projT2g] at hBary'
    linarith
  have hE : H 3 3 = 6 * Dq := by linarith
  have hT : H 0 0 = -4 * Dq := by linarith
  rw [hForm, hE, hT]

/-- Every e_g vector (supported on `x² − y²`, `z²`) is an eigenvector with energy `6 Dq`. -/
theorem eg_eigen (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq)
    (w : Fin 5 → ℝ) (hw0 : w 0 = 0) (hw1 : w 1 = 0) (hw2 : w 2 = 0) :
    H *ᵥ w = (6 * Dq) • w := by
  rw [octahedral_d_levels H Dq hC4 hC3 hBary hGap]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, projEg, projT2g, Matrix.diagonal_apply,
      hw0, hw1, hw2]

/-- Every t₂g vector (supported on `xy`, `yz`, `zx`) is an eigenvector with energy `−4 Dq`. -/
theorem t2g_eigen (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq)
    (w : Fin 5 → ℝ) (hw3 : w 3 = 0) (hw4 : w 4 = 0) :
    H *ᵥ w = (-4 * Dq) • w := by
  rw [octahedral_d_levels H Dq hC4 hC3 hBary hGap]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, projEg, projT2g, Matrix.diagonal_apply,
      hw3, hw4]

/-- d⁹: the one-hole Hamiltonian `−H` puts the e_g hole at `−6 Dq` and the t₂g hole at `4 Dq`,
so for `Dq > 0` the order of the d¹ diagram is inverted (²E_g below ²T₂g). -/
theorem d9_hole_levels (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) (hDq : 0 < Dq) :
    -H = (-6 * Dq) • projEg + (4 * Dq) • projT2g ∧ (-H) 3 3 < (-H) 0 0 ∧ H 0 0 < H 3 3 := by
  have hLev := octahedral_d_levels H Dq hC4 hC3 hBary hGap
  refine ⟨?_, ?_, ?_⟩
  · rw [hLev, neg_add, ← neg_smul, ← neg_smul]
    congr 2 <;> ring
  · rw [hLev]
    simp [projEg, projT2g]
    linarith
  · rw [hLev]
    simp [projEg, projT2g]
    linarith

/-- Tetrahedral field: an operator commuting with the S₄ action (`c4Matrixᵀ`) and with C₃ has
the same two-level e_g/t₂g form. -/
theorem tetrahedral_commutant_form (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hS4 : H * c4Matrixᵀ = c4Matrixᵀ * H) (hC3 : H * c3Matrix = c3Matrix * H) :
    H = H 3 3 • projEg + H 0 0 • projT2g := by
  have hLeft : c4Matrixᵀ * c4Matrix = 1 := c4Matrix_orthogonal
  have hRight : c4Matrix * c4Matrixᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c4Matrix, Matrix.mul_apply, Fin.sum_univ_five]
  have hC4 : H * c4Matrix = c4Matrix * H := by
    calc H * c4Matrix = c4Matrix * (c4Matrixᵀ * H) * c4Matrix := by
          rw [← Matrix.mul_assoc, hRight, Matrix.one_mul]
      _ = c4Matrix * (H * c4Matrixᵀ) * c4Matrix := by rw [hS4]
      _ = c4Matrix * H * (c4Matrixᵀ * c4Matrix) := by
          simp only [Matrix.mul_assoc]
      _ = c4Matrix * H := by rw [hLeft, Matrix.mul_one]
  exact commutant_form H hC4 hC3

end Coelestis.Inorganic
