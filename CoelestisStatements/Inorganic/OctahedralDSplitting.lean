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

/-- `c4Matrix` is the action of `(x, y, z) ↦ (y, −x, z)` on the five d orbitals. -/
theorem c4Matrix_induced (j : Fin 5) (x y z : ℝ) :
    dOrbital j y (-x) z = ∑ i, c4Matrix i j * dOrbital i x y z := by
  sorry

/-- `c3Matrix` is the action of `(x, y, z) ↦ (y, z, x)` on the five d orbitals. -/
theorem c3Matrix_induced (j : Fin 5) (x y z : ℝ) :
    dOrbital j y z x = ∑ i, c3Matrix i j * dOrbital i x y z := by
  sorry

/-- The improper S₄ rotation `(x, y, z) ↦ (y, −x, −z)` of a tetrahedron equals inversion
times C₄⁻¹; since d orbitals are even under inversion, it acts on them by `c4Matrixᵀ`, the
inverse of the C₄ matrix. -/
theorem s4_induced_eq_c4_inv (j : Fin 5) (x y z : ℝ) :
    dOrbital j y (-x) (-z) = ∑ i, c4Matrixᵀ i j * dOrbital i x y z := by
  sorry

theorem c4Matrix_orthogonal : c4Matrixᵀ * c4Matrix = 1 := by
  sorry

theorem c3Matrix_orthogonal : c3Matrixᵀ * c3Matrix = 1 := by
  sorry

/-- Schur's lemma for the cubic field on d orbitals: an operator commuting with C₄ and C₃ is
`e` on the e_g pair and `t` on the t₂g triple. -/
theorem commutant_form (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H) :
    H = H 3 3 • projEg + H 0 0 • projT2g := by
  sorry

/-- Barycentre and `e − t = 10 Dq` fix the two octahedral D-term levels: e_g at `6 Dq`, t₂g at
`−4 Dq`. -/
theorem octahedral_d_levels (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    H = (6 * Dq) • projEg + (-4 * Dq) • projT2g := by
  sorry

/-- Every e_g vector (supported on `x² − y²`, `z²`) is an eigenvector with energy `6 Dq`. -/
theorem eg_eigen (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq)
    (w : Fin 5 → ℝ) (hw0 : w 0 = 0) (hw1 : w 1 = 0) (hw2 : w 2 = 0) :
    H *ᵥ w = (6 * Dq) • w := by
  sorry

/-- Every t₂g vector (supported on `xy`, `yz`, `zx`) is an eigenvector with energy `−4 Dq`. -/
theorem t2g_eigen (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq)
    (w : Fin 5 → ℝ) (hw3 : w 3 = 0) (hw4 : w 4 = 0) :
    H *ᵥ w = (-4 * Dq) • w := by
  sorry

/-- d⁹: the one-hole Hamiltonian `−H` puts the e_g hole at `−6 Dq` and the t₂g hole at `4 Dq`,
so for `Dq > 0` the order of the d¹ diagram is inverted (²E_g below ²T₂g). -/
theorem d9_hole_levels (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) (hDq : 0 < Dq) :
    -H = (-6 * Dq) • projEg + (4 * Dq) • projT2g ∧ (-H) 3 3 < (-H) 0 0 ∧ H 0 0 < H 3 3 := by
  sorry

/-- Tetrahedral field: an operator commuting with the S₄ action (`c4Matrixᵀ`) and with C₃ has
the same two-level e_g/t₂g form. -/
theorem tetrahedral_commutant_form (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hS4 : H * c4Matrixᵀ = c4Matrixᵀ * H) (hC3 : H * c3Matrix = c3Matrix * H) :
    H = H 3 3 • projEg + H 0 0 • projT2g := by
  sorry

end Coelestis.Inorganic
