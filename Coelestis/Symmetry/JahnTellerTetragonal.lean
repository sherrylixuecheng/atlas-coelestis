import Coelestis.Symmetry.JahnTellerTrigonal

/-!
# SY-10 · The E ⊗ (b₁ + b₂) Jahn–Teller problem of a tetragonal molecule

A nonlinear molecule with point group D₄, C₄ᵥ or D₂d (all three are isomorphic
to the dihedral group of order eight, and D₄ₕ = D₄ × Cᵢ acts on a symmetric square through its
D₄ factor) has one two-dimensional irreducible representation `E`. Its symmetric square is
`[E²] = A₁ ⊕ B₁ ⊕ B₂`: unlike the trigonal case, `E` itself does not occur. A doubly degenerate
electronic level of symmetry `E` therefore admits linear coupling to the one-dimensional modes `b₁`
(transforming like `x² - y²`) and `b₂` (like `xy`), and not at all to an `e` mode.

In the standard axes of C₄ᵥ and D₂d, B₁ transforms as x² − y² and B₂ as xy.
The quarter turn in the xy plane represents C₄ in C₄ᵥ and the planar action of S₄ in D₂d.
Symmetry permits these coefficients to vanish. The instability result requires an active coupling.
Character tables: https://www.acadiau.ca/~bellis/resources/symmetrygrouptheory/ct/C4v.html
and https://www.acadiau.ca/~bellis/resources/symmetrygrouptheory/ct/D2d.html.

Setting.
* The group is `DihedralGroup 4`: `r i` is the rotation by `π i / 2` in the xy plane
  and `sr i` the element `diag(1, -1) · r i` on the `(x, y)` components; `sr 0` and `sr 2`
  fix the `x` and `y` axes (class `C₂'` or `σ_v`), `sr 1` and `sr 3` the diagonals
  (class `C₂''` or `σ_d`).
* `tetragonalE g` is the real orthogonal `E` representation on the electronic doublet.
* `tetragonalB1`, `tetragonalB2` are the characters of `b₁` and `b₂` (`+1` on `C₂'` for `b₁`, as
  in the character table of `Symmetry/DihedralCrystalFieldBranching.lean`), and
  `tetragonalModes g = diag(b₁ g, b₂ g)` the representation on the coordinates `(Q₁, Q₂)` of
  one `b₁` and one `b₂` mode.
* `tetragonalECoupling` gives `σ_z` and `σ_x`, so the linear coupling is `Q₁ σ_z + Q₂ σ_x`.

Results.
* Helpers: `tetragonalE` and `tetragonalModes` are group homomorphisms, `tetragonalE` is
  orthogonal, and the `b₁ ⊕ b₂` multiplet has no nonzero fixed vector (both are
  non-totally-symmetric; the quarter turn acts on it by `-1`).
* SY-10.8: the coupling `Q₁ σ_z + Q₂ σ_x` is symmetric: `[E²]` contains `B₁` and `B₂`.
* SY-10.9: every Hermitian symmetric linear coupling to the `b₁ ⊕ b₂` pair is
  `(F₁ σ_z, F₂ σ_x)` with real `F₁, F₂` (each of `B₁`, `B₂` occurs once in `[E²]`).
* SY-10.10: every linear coupling of the `E` doublet to an `e` mode that is symmetric is zero
  (`E` is not in `[E²]`): the half turn `r 2` acts as `-1` on the electrons, which leaves the
  coupling unchanged, and as `-1` on the mode, which reverses it.
* SY-10.11: for coupling constants `F₁, F₂` and a distortion `Q` with `F α ≠ 0` and `Q α ≠ 0`
  for some `α`, the doublet splits into branches below and above the original energy for all
  small positive displacements along `Q`. The zero symmetry average (via SY-10.3), Hermiticity,
  nonvanishing and degeneracy inputs of SY-10.2 are derived; only the coupling constants are
  inputs.

Not covered: that `F₁` or `F₂` of an actual molecule is nonzero; spin; quadratic coupling;
the cubic `T ⊗ (e + t₂)` problem; the general existence theorem for all point groups.

Catalogue: SY-10 (proposed SY-10.8–SY-10.11).
-/
namespace Coelestis.Symmetry

open Matrix

set_option autoImplicit false

/-- `cos (π i / 2)` for `i : ZMod 4`. -/
noncomputable def tetragonalCos (i : ZMod 4) : ℝ := if i = 0 then 1 else if i = 2 then -1 else 0

/-- `sin (π i / 2)` for `i : ZMod 4`. -/
noncomputable def tetragonalSin (i : ZMod 4) : ℝ := if i = 1 then 1 else if i = 3 then -1 else 0

/-- `(-1) ^ i = cos (π i)` for `i : ZMod 4`. -/
noncomputable def tetragonalSign (i : ZMod 4) : ℝ := if i = 0 then 1 else if i = 2 then 1 else -1

/-- The two-dimensional real irreducible representation `E` of the tetragonal group
`D₄ ≅ C₄ᵥ ≅ D₂d ≅ DihedralGroup 4`: rotations by `π i / 2` and `diag(1,-1) · rotation`. -/
noncomputable def tetragonalE : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℝ
  | .r i => !![tetragonalCos i, -tetragonalSin i; tetragonalSin i, tetragonalCos i]
  | .sr i => !![tetragonalCos i, -tetragonalSin i; -tetragonalSin i, -tetragonalCos i]

/-- The character of `b₁` (like `x² - y²`): `-1` on quarter turns and on the diagonal
elements `sr 1`, `sr 3`. -/
noncomputable def tetragonalB1 : DihedralGroup 4 → ℝ
  | .r i => tetragonalSign i
  | .sr i => tetragonalSign i

/-- The character of `b₂` (like `xy`): `-1` on quarter turns and on the axial elements
`sr 0`, `sr 2`. -/
noncomputable def tetragonalB2 : DihedralGroup 4 → ℝ
  | .r i => tetragonalSign i
  | .sr i => -tetragonalSign i

/-- The representation `b₁ ⊕ b₂` on the coordinates `(Q₁, Q₂)` of one `b₁` and one `b₂` mode. -/
noncomputable def tetragonalModes (g : DihedralGroup 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![tetragonalB1 g, tetragonalB2 g]

/-- The linear `E ⊗ (b₁ + b₂)` coupling matrices `σ_z` (for `Q₁`) and `σ_x` (for `Q₂`). -/
def tetragonalECoupling : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, -1], !![0, 1; 1, 0]]

theorem tetragonal_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

theorem tetragonal_ne :
    (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 3 ∧ (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧
      (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3 ∧ (3 : ZMod 4) ≠ 0 ∧
      (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by
  decide

theorem tetragonal_table :
    (1 : ZMod 4) + 1 = 2 ∧ (1 : ZMod 4) + 2 = 3 ∧ (1 : ZMod 4) + 3 = 0 ∧
      (2 : ZMod 4) + 1 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧ (2 : ZMod 4) + 3 = 1 ∧
      (3 : ZMod 4) + 1 = 0 ∧ (3 : ZMod 4) + 2 = 1 ∧ (3 : ZMod 4) + 3 = 2 ∧
      -(1 : ZMod 4) = 3 ∧ -(2 : ZMod 4) = 2 ∧ -(3 : ZMod 4) = 1 := by
  decide

theorem tetragonal_values :
    tetragonalCos 0 = 1 ∧ tetragonalCos 1 = 0 ∧ tetragonalCos 2 = -1 ∧ tetragonalCos 3 = 0 ∧
      tetragonalSin 0 = 0 ∧ tetragonalSin 1 = 1 ∧ tetragonalSin 2 = 0 ∧ tetragonalSin 3 = -1 := by
  obtain ⟨h01, h03, h10, h12, h20, h21, h23, h30, h31, h32⟩ := tetragonal_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tetragonalCos, ite_eq_left (rfl : (0 : ZMod 4) = 0)]
  · rw [tetragonalCos, ite_eq_right h10, ite_eq_right h12]
  · rw [tetragonalCos, ite_eq_right h20, ite_eq_left (rfl : (2 : ZMod 4) = 2)]
  · rw [tetragonalCos, ite_eq_right h30, ite_eq_right h32]
  · rw [tetragonalSin, ite_eq_right h01, ite_eq_right h03]
  · rw [tetragonalSin, ite_eq_left (rfl : (1 : ZMod 4) = 1)]
  · rw [tetragonalSin, ite_eq_right h21, ite_eq_right h23]
  · rw [tetragonalSin, ite_eq_right h31, ite_eq_left (rfl : (3 : ZMod 4) = 3)]

theorem tetragonal_sign_values :
    tetragonalSign 0 = 1 ∧ tetragonalSign 1 = -1 ∧ tetragonalSign 2 = 1 ∧
      tetragonalSign 3 = -1 := by
  obtain ⟨-, -, h10, h12, h20, -, -, h30, -, h32⟩ := tetragonal_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tetragonalSign, ite_eq_left (rfl : (0 : ZMod 4) = 0)]
  · rw [tetragonalSign, ite_eq_right h10, ite_eq_right h12]
  · rw [tetragonalSign, ite_eq_right h20, ite_eq_left (rfl : (2 : ZMod 4) = 2)]
  · rw [tetragonalSign, ite_eq_right h30, ite_eq_right h32]

theorem tetragonalCos_add (i j : ZMod 4) :
    tetragonalCos (i + j) =
      tetragonalCos i * tetragonalCos j - tetragonalSin i * tetragonalSin j := by
  obtain ⟨t11, t12, t13, t21, t22, t23, t31, t32, t33, -, -, -⟩ := tetragonal_table
  obtain ⟨c0, c1, c2, c3, s0, s1, s2, s3⟩ := tetragonal_values
  rcases tetragonal_cases i with rfl | rfl | rfl | rfl <;>
    rcases tetragonal_cases j with rfl | rfl | rfl | rfl <;>
    simp only [t11, t12, t13, t21, t22, t23, t31, t32, t33, c0, c1, c2, c3, s0, s1, s2, s3,
      zero_add, add_zero] <;> norm_num

theorem tetragonalSin_add (i j : ZMod 4) :
    tetragonalSin (i + j) =
      tetragonalSin i * tetragonalCos j + tetragonalCos i * tetragonalSin j := by
  obtain ⟨t11, t12, t13, t21, t22, t23, t31, t32, t33, -, -, -⟩ := tetragonal_table
  obtain ⟨c0, c1, c2, c3, s0, s1, s2, s3⟩ := tetragonal_values
  rcases tetragonal_cases i with rfl | rfl | rfl | rfl <;>
    rcases tetragonal_cases j with rfl | rfl | rfl | rfl <;>
    simp only [t11, t12, t13, t21, t22, t23, t31, t32, t33, c0, c1, c2, c3, s0, s1, s2, s3,
      zero_add, add_zero] <;> norm_num

theorem tetragonalSign_add (i j : ZMod 4) :
    tetragonalSign (i + j) = tetragonalSign i * tetragonalSign j := by
  obtain ⟨t11, t12, t13, t21, t22, t23, t31, t32, t33, -, -, -⟩ := tetragonal_table
  obtain ⟨g0, g1, g2, g3⟩ := tetragonal_sign_values
  rcases tetragonal_cases i with rfl | rfl | rfl | rfl <;>
    rcases tetragonal_cases j with rfl | rfl | rfl | rfl <;>
    simp only [t11, t12, t13, t21, t22, t23, t31, t32, t33, g0, g1, g2, g3,
      zero_add, add_zero] <;> norm_num

theorem tetragonalCos_neg (i : ZMod 4) : tetragonalCos (-i) = tetragonalCos i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, n1, n2, n3⟩ := tetragonal_table
  obtain ⟨c0, c1, c2, c3, -, -, -, -⟩ := tetragonal_values
  rcases tetragonal_cases i with rfl | rfl | rfl | rfl <;>
    simp only [n1, n2, n3, neg_zero, c0, c1, c2, c3]

theorem tetragonalSin_neg (i : ZMod 4) : tetragonalSin (-i) = -tetragonalSin i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, n1, n2, n3⟩ := tetragonal_table
  obtain ⟨-, -, -, -, s0, s1, s2, s3⟩ := tetragonal_values
  rcases tetragonal_cases i with rfl | rfl | rfl | rfl <;>
    simp only [n1, n2, n3, neg_zero, s0, s1, s2, s3, neg_neg]

theorem tetragonalSign_neg (i : ZMod 4) : tetragonalSign (-i) = tetragonalSign i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, n1, n2, n3⟩ := tetragonal_table
  obtain ⟨g0, g1, g2, g3⟩ := tetragonal_sign_values
  rcases tetragonal_cases i with rfl | rfl | rfl | rfl <;>
    simp only [n1, n2, n3, neg_zero, g0, g1, g2, g3]

theorem tetragonal_pythagoras (i : ZMod 4) : tetragonalCos i ^ 2 + tetragonalSin i ^ 2 = 1 := by
  obtain ⟨c0, c1, c2, c3, s0, s1, s2, s3⟩ := tetragonal_values
  rcases tetragonal_cases i with rfl | rfl | rfl | rfl <;>
    simp only [c0, c1, c2, c3, s0, s1, s2, s3] <;> norm_num

/-- `tetragonalE` is a group homomorphism. -/
theorem tetragonalE_mul (g h : DihedralGroup 4) :
    tetragonalE (g * h) = tetragonalE g * tetragonalE h := by
  rcases g with i | i <;> rcases h with j | j <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [tetragonalE, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, tetragonalCos_add,
      tetragonalSin_add, tetragonalCos_neg, tetragonalSin_neg] <;> ring

theorem tetragonalE_one : tetragonalE 1 = 1 := by
  obtain ⟨c0, -, -, -, s0, -, -, -⟩ := tetragonal_values
  rw [DihedralGroup.one_def]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tetragonalE, c0, s0]

/-- `tetragonalE g` is orthogonal. -/
theorem tetragonalE_mul_transpose (g : DihedralGroup 4) :
    tetragonalE g * (tetragonalE g)ᵀ = 1 := by
  rcases g with i | i <;> have hP := tetragonal_pythagoras i <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [tetragonalE, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- The half turn in the xy plane acts as `-1` on `E`. -/
theorem tetragonalE_r_two : tetragonalE (.r 2) = -1 := by
  obtain ⟨-, -, c2, -, -, -, s2, -⟩ := tetragonal_values
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tetragonalE, c2, s2]

/-- `tetragonalModes` is a group homomorphism. -/
theorem tetragonalModes_mul (g h : DihedralGroup 4) :
    tetragonalModes (g * h) = tetragonalModes g * tetragonalModes h := by
  simp only [tetragonalModes, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rcases g with i | i <;> rcases h with j | j <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr] <;>
    fin_cases a <;>
    simp [tetragonalB1, tetragonalB2, sub_eq_add_neg, tetragonalSign_add, tetragonalSign_neg] <;>
    ring

theorem tetragonalModes_one : tetragonalModes 1 = 1 := by
  obtain ⟨g0, -, -, -⟩ := tetragonal_sign_values
  rw [DihedralGroup.one_def]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tetragonalModes, tetragonalB1, tetragonalB2, g0]

/-- The quarter turn acts as `-1` on the `b₁ ⊕ b₂` coordinates. -/
theorem tetragonalModes_r_one : tetragonalModes (.r 1) = -1 := by
  obtain ⟨-, g1, -, -⟩ := tetragonal_sign_values
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tetragonalModes, tetragonalB1, tetragonalB2, g1]

/-- The `b₁ ⊕ b₂` multiplet has no totally symmetric component. -/
theorem tetragonalModes_no_fixed (x : Fin 2 → ℝ) (hx : ∀ g, tetragonalModes g *ᵥ x = x) :
    x = 0 := by
  have h := hx (.r 1)
  rw [tetragonalModes_r_one, Matrix.neg_mulVec, Matrix.one_mulVec] at h
  funext a
  have ha := congrFun h a
  rw [Pi.neg_apply] at ha
  rw [Pi.zero_apply]
  linarith

theorem tetragonalModes_mulVec_single (g : DihedralGroup 4) (α : Fin 2) :
    tetragonalModes g *ᵥ Pi.single α 1 = Pi.single α (![tetragonalB1 g, tetragonalB2 g] α) := by
  funext β
  rw [tetragonalModes, Matrix.mulVec_diagonal, Pi.single_apply, Pi.single_apply]
  split_ifs with hβ
  · subst hβ
    exact mul_one _
  · exact mul_zero _

/-- `tetragonalModes` as a monoid homomorphism. -/
private noncomputable def tetragonalModesHom : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun := tetragonalModes
  map_one' := tetragonalModes_one
  map_mul' := tetragonalModes_mul

/-- The electronic `E` representation as unitary matrices. -/
private noncomputable def tetragonalEUnitary (g : DihedralGroup 4) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(tetragonalE g).map ((↑) : ℝ → ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      trigonal_conjTranspose_map_ofReal, trigonal_map_ofReal_mul, tetragonalE_mul_transpose]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp⟩

/-- The real symmetric traceless coupling matrix `Q₁ σ_z + Q₂ σ_x`. -/
private def tetragonalRealCoupling (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q 0, q 1; q 1, -q 0]

private theorem tetragonalECoupling_sum (q : Fin 2 → ℝ) :
    ∑ α, ((q α : ℝ) : ℂ) • tetragonalECoupling α =
      (tetragonalRealCoupling q).map ((↑) : ℝ → ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tetragonalECoupling, tetragonalRealCoupling, Fin.sum_univ_two]

/-- The real form of SY-10.8, checked element by element: `D g · V(Q) · D gᵀ = V(B g Q)`. -/
private theorem tetragonalRealCoupling_equivariant (g : DihedralGroup 4) (q : Fin 2 → ℝ) :
    tetragonalE g * tetragonalRealCoupling q * (tetragonalE g)ᵀ =
      tetragonalRealCoupling (tetragonalModes g *ᵥ q) := by
  obtain ⟨c0, c1, c2, c3, s0, s1, s2, s3⟩ := tetragonal_values
  obtain ⟨g0, g1, g2, g3⟩ := tetragonal_sign_values
  rcases g with i | i <;> rcases tetragonal_cases i with rfl | rfl | rfl | rfl <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [tetragonalE, tetragonalModes, tetragonalB1, tetragonalB2, tetragonalRealCoupling,
      c0, c1, c2, c3, s0, s1, s2, s3, g0, g1, g2, g3, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec_diagonal]

/-- **SY-10.8 (proposed).** The linear `E ⊗ (b₁ + b₂)` coupling `Q₁ σ_z + Q₂ σ_x` of a
tetragonal molecule is symmetric: conjugating by the electronic `E` representation equals
transforming the mode coordinates by `b₁ ⊕ b₂`. Equivalently `[E²]` contains `B₁` and `B₂`, so
nonzero linear couplings of an `E` level to a `b₁` and to a `b₂` mode are symmetry-allowed. -/
theorem tetragonalECoupling_invariant (g : DihedralGroup 4) (q : Fin 2 → ℝ) :
    (tetragonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • tetragonalECoupling α) *
        ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
      ∑ α, (((tetragonalModes g *ᵥ q) α : ℝ) : ℂ) • tetragonalECoupling α := by
  rw [tetragonalECoupling_sum, tetragonalECoupling_sum, trigonal_conjTranspose_map_ofReal,
    trigonal_map_ofReal_mul, trigonal_map_ofReal_mul, tetragonalRealCoupling_equivariant]

/-- Summing coupling matrices against `c` times a basis vector picks out one of them. -/
theorem tetragonal_sum_single (α : Fin 2) (c : ℝ) (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ β, ((((Pi.single α c : Fin 2 → ℝ) β : ℝ)) : ℂ) • W β = (c : ℂ) • W α := by
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ])
    (fun h => absurd (Finset.mem_univ α) h)]
  simp

theorem tetragonal_conj_r_one_00 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((tetragonalE (.r 1)).map ((↑) : ℝ → ℂ) * M *
      ((tetragonalE (.r 1)).map ((↑) : ℝ → ℂ))ᴴ) 0 0 = M 1 1 := by
  obtain ⟨-, c1, -, -, -, s1, -, -⟩ := tetragonal_values
  simp [tetragonalE, c1, s1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem tetragonal_conj_r_one_01 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((tetragonalE (.r 1)).map ((↑) : ℝ → ℂ) * M *
      ((tetragonalE (.r 1)).map ((↑) : ℝ → ℂ))ᴴ) 0 1 = -M 1 0 := by
  obtain ⟨-, c1, -, -, -, s1, -, -⟩ := tetragonal_values
  simp [tetragonalE, c1, s1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem tetragonal_conj_sr_zero_00 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((tetragonalE (.sr 0)).map ((↑) : ℝ → ℂ) * M *
      ((tetragonalE (.sr 0)).map ((↑) : ℝ → ℂ))ᴴ) 0 0 = M 0 0 := by
  obtain ⟨c0, -, -, -, s0, -, -, -⟩ := tetragonal_values
  simp [tetragonalE, c0, s0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem tetragonal_conj_sr_zero_01 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((tetragonalE (.sr 0)).map ((↑) : ℝ → ℂ) * M *
      ((tetragonalE (.sr 0)).map ((↑) : ℝ → ℂ))ᴴ) 0 1 = -M 0 1 := by
  obtain ⟨c0, -, -, -, s0, -, -, -⟩ := tetragonal_values
  simp [tetragonalE, c0, s0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- Conjugation by the half turn `r 2` (acting as `-1`) is trivial. -/
theorem tetragonal_conj_r_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (tetragonalE (.r 2)).map ((↑) : ℝ → ℂ) * M *
      ((tetragonalE (.r 2)).map ((↑) : ℝ → ℂ))ᴴ = M := by
  rw [tetragonalE_r_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- **SY-10.9 (proposed).** Every Hermitian linear coupling of the electronic `E` doublet to a
`b₁` and a `b₂` mode that is symmetric under the tetragonal group is `(F₁ σ_z, F₂ σ_x)` with real
`F₁, F₂`: each of `B₁` and `B₂` occurs once in `[E²]`, so the coupling is two real constants. -/
theorem tetragonalECoupling_unique (V : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : ∀ α, (V α).IsHermitian)
    (hInvariant : ∀ (g : DihedralGroup 4) (q : Fin 2 → ℝ),
      (tetragonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) *
          ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
        ∑ α, (((tetragonalModes g *ᵥ q) α : ℝ) : ℂ) • V α) :
    ∃ F : Fin 2 → ℝ, ∀ α, V α = (F α : ℂ) • tetragonalECoupling α := by
  have hConj (g : DihedralGroup 4) (α : Fin 2) :
      (tetragonalE g).map ((↑) : ℝ → ℂ) * V α * ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
        ((![tetragonalB1 g, tetragonalB2 g] α : ℝ) : ℂ) • V α := by
    have h := hInvariant g (Pi.single α 1)
    rwa [tetragonal_sum_single, Complex.ofReal_one, one_smul, tetragonalModes_mulVec_single,
      tetragonal_sum_single] at h
  obtain ⟨g0, g1, -, -⟩ := tetragonal_sign_values
  have hR0 := hConj (.r 1) 0
  have hR1 := hConj (.r 1) 1
  have hP0 := hConj (.sr 0) 0
  have hP1 := hConj (.sr 0) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, tetragonalB1, tetragonalB2, g0, g1,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, one_smul] at hR0 hR1 hP0 hP1
  have e00 := congrFun (congrFun hR0 0) 0
  have e01 := congrFun (congrFun hR0 0) 1
  have f00 := congrFun (congrFun hR1 0) 0
  have f01 := congrFun (congrFun hR1 0) 1
  have p01 := congrFun (congrFun hP0 0) 1
  have p00 := congrFun (congrFun hP1 0) 0
  rw [tetragonal_conj_r_one_00, Matrix.neg_apply] at e00 f00
  rw [tetragonal_conj_r_one_01, Matrix.neg_apply] at e01 f01
  rw [tetragonal_conj_sr_zero_01] at p01
  rw [tetragonal_conj_sr_zero_00, Matrix.neg_apply] at p00
  -- e00 : V 0 1 1 = -V 0 0 0,  e01 : -V 0 1 0 = -V 0 0 1,  p01 : -V 0 0 1 = V 0 0 1
  -- f00 : V 1 1 1 = -V 1 0 0,  f01 : -V 1 1 0 = -V 1 0 1,  p00 : V 1 0 0 = -V 1 0 0
  have z01 : V 0 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * p01
  have z10 : V 0 1 0 = 0 := by linear_combination -e01 + z01
  have y00 : V 1 0 0 = 0 := by linear_combination p00 / 2
  have y11 : V 1 1 1 = 0 := by linear_combination f00 - y00
  have y10 : V 1 1 0 = V 1 0 1 := by linear_combination -f01
  have hReal0 : ((V 0 0 0).re : ℂ) = V 0 0 0 :=
    Complex.conj_eq_iff_re.mp ((hHerm 0).apply 0 0)
  have hReal1 : ((V 1 0 1).re : ℂ) = V 1 0 1 :=
    Complex.conj_eq_iff_re.mp (((hHerm 1).apply 1 0).trans y10)
  refine ⟨![(V 0 0 0).re, (V 1 0 1).re], fun α => ?_⟩
  ext i j
  fin_cases α <;> fin_cases i <;> fin_cases j <;>
    simp [tetragonalECoupling, hReal0, hReal1, z01, z10, e00, y00, y11, y10]

/-- **SY-10.10 (proposed).** In a tetragonal molecule an `E` level has no linear coupling to an
`e` mode: every coupling that is symmetric, with the electronic doublet and the mode both
transforming by `E`, vanishes (`E` is not in `[E²] = A₁ ⊕ B₁ ⊕ B₂`). The half turn `r 2` acts as
`-1` on both, so it fixes the electronic conjugation and reverses the mode coordinates. -/
theorem tetragonal_no_e_coupling (V : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hInvariant : ∀ (g : DihedralGroup 4) (q : Fin 2 → ℝ),
      (tetragonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) *
          ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
        ∑ α, (((tetragonalE g *ᵥ q) α : ℝ) : ℂ) • V α) :
    ∀ α, V α = 0 := by
  intro α
  have h := hInvariant (.r 2) (Pi.single α 1)
  rw [tetragonal_sum_single, Complex.ofReal_one, one_smul, tetragonal_conj_r_two,
    tetragonalE_r_two, Matrix.neg_mulVec, Matrix.one_mulVec, ← Pi.single_neg,
    tetragonal_sum_single, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
  ext i j
  have e := congrFun (congrFun h i) j
  rw [Matrix.neg_apply] at e
  rw [Matrix.zero_apply]
  linear_combination e / 2

/-- **SY-10.11 (proposed).** Jahn–Teller instability of the tetragonal `E ⊗ (b₁ + b₂)` problem.
For coupling constants `F₁, F₂` and a distortion `Q = (Q₁, Q₂)` with `F α ≠ 0` and `Q α ≠ 0` for
some mode `α`, the doubly degenerate level with the linear coupling `F₁ Q₁ σ_z + F₂ Q₂ σ_x` and
isotropic stiffness `k ≥ 0` splits into branches strictly below and above the original energy
for all sufficiently small positive displacements `t` along `Q`. -/
theorem jahn_teller_tetragonal_e_b (F q : Fin 2 → ℝ) (hActive : ∃ α, F α ≠ 0 ∧ q α ≠ 0)
    (E₀ k : ℝ) (hElastic : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ Elo Ehi : ℝ, Elo < E₀ ∧ E₀ < Ehi ∧
        ∃ vlo vhi : Fin 2 → ℂ, vlo ≠ 0 ∧ vhi ≠ 0 ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (t : ℂ) • ∑ α, ((q α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α)) *ᵥ vlo =
            (Elo : ℂ) • vlo) ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (t : ℂ) • ∑ α, ((q α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α)) *ᵥ vhi =
            (Ehi : ℂ) • vhi) := by
  have hW (p : Fin 2 → ℝ) :
      ∑ α, ((p α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α) =
        ∑ α, ((F α * p α : ℝ) : ℂ) • tetragonalECoupling α :=
    Finset.sum_congr rfl fun α _ => by
      rw [smul_smul, Complex.ofReal_mul, mul_comm ((p α : ℝ) : ℂ)]
  have hMul (g : DihedralGroup 4) (p : Fin 2 → ℝ) (α : Fin 2) :
      F α * (tetragonalModes g *ᵥ p) α = (tetragonalModes g *ᵥ fun β => F β * p β) α := by
    simp only [tetragonalModes, Matrix.mulVec_diagonal]
    ring
  have hInvariant (g : DihedralGroup 4) (p : Fin 2 → ℝ) :
      (tetragonalEUnitary g : Matrix (Fin 2) (Fin 2) ℂ) *
          (∑ α, ((p α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α)) *
          star (tetragonalEUnitary g : Matrix (Fin 2) (Fin 2) ℂ) =
        ∑ α, (((tetragonalModesHom g *ᵥ p) α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α) := by
    have key : (tetragonalE g).map ((↑) : ℝ → ℂ) *
          (∑ α, ((p α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α)) *
          ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
        ∑ α, (((tetragonalModes g *ᵥ p) α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α) := by
      rw [hW p, hW (tetragonalModes g *ᵥ p)]
      simp only [hMul g p]
      exact tetragonalECoupling_invariant g _
    exact key
  have hSymm := jahn_teller_symmetry_average_eq_zero tetragonalEUnitary tetragonalModesHom
    (fun α => (F α : ℂ) • tetragonalECoupling α) hInvariant
    (fun x hx => tetragonalModes_no_fixed x hx) q
  have hReal : ∑ α, ((q α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α) =
      (tetragonalRealCoupling fun α => F α * q α).map ((↑) : ℝ → ℂ) := by
    rw [hW q]
    exact tetragonalECoupling_sum _
  have hHerm : (∑ α, ((q α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α)).IsHermitian := by
    rw [hReal, Matrix.IsHermitian, trigonal_conjTranspose_map_ofReal]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [tetragonalRealCoupling]
  have hNonzero : ∑ α, ((q α : ℝ) : ℂ) • ((F α : ℂ) • tetragonalECoupling α) ≠ 0 := by
    obtain ⟨α, hFα, hqα⟩ := hActive
    rw [hReal]
    intro hZero
    have hEntry (β : Fin 2) : ((F β * q β : ℝ) : ℂ) = 0 := by
      fin_cases β
      · simpa [tetragonalRealCoupling] using congrFun (congrFun hZero 0) 0
      · simpa [tetragonalRealCoupling] using congrFun (congrFun hZero 0) 1
    exact mul_ne_zero hFα hqα (Complex.ofReal_eq_zero.mp (hEntry α))
  exact jahn_teller_block_instability (by simp) _ hHerm hNonzero tetragonalEUnitary hSymm E₀ k
    hElastic

end Coelestis.Symmetry
