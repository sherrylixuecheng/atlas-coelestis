import Coelestis.Symmetry.JahnTellerModes
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# SY-10 · The E ⊗ e Jahn–Teller problem of a trigonal molecule

A nonlinear molecule with a threefold axis and vertical mirror planes (point group C₃ᵥ, or the
rotational part D₃ of D₃ₕ; all three are isomorphic to the dihedral group of order six) has
two-dimensional irreducible representations `E`. This module treats a doubly degenerate
electronic level of symmetry `E` coupled linearly to a doubly degenerate vibrational mode `e`.

Setting.
* The group is `DihedralGroup 3`: `r i` is the rotation by `2π i / 3` about the threefold axis
  and `sr i` a vertical reflection.
* `trigonalE g` is the real orthogonal `E` representation on a pair `(x, y)` of components:
  rotations by `2π i / 3` and reflections `diag(1, -1)` times them. It is used both for the
  electronic doublet (real orbitals `|x⟩, |y⟩`) and for the mode coordinates `(Q_x, Q_y)`.
* `trigonalECoupling` gives the two coupling matrices `σ_z` and `-σ_x`, so that the linear
  vibronic coupling is `V(Q) = Q_x σ_z - Q_y σ_x`. These span the real symmetric traceless
  matrices, i.e. the `E` part of the symmetric square `[E²] = A₁ ⊕ E`.

Results.
* Helpers: `trigonalE` is a group homomorphism into the orthogonal matrices and has no nonzero
  fixed vector (the `e` mode has no totally symmetric component).
* SY-10.5: the coupling is symmetric, `U g V(Q) U g† = V(D g Q)`; i.e. `[E²]` contains `E` and a
  nonzero linear `E ⊗ e` coupling is symmetry-allowed.
* SY-10.6: conversely every symmetric Hermitian linear coupling is `F · (σ_z, -σ_x)` with real
  `F` (`E` occurs once in `[E²]`), so the coupling of this problem is one real constant.
* SY-10.7: for every nonzero coupling constant `F` and every nonzero distortion direction `Q`,
  the doublet splits into branches below and above the original energy for all small positive
  displacements along `Q`. The zero symmetry average and the Hermiticity and nonvanishing of the
  coupling matrix of SY-10.2 are derived here; only `F ≠ 0` stays an input.

Not covered: that the coupling constant `F` of an actual molecule is nonzero (a physical
quantity that symmetry allows but does not force); spin (the time-reversal Kramers doublet is a
different problem); quadratic coupling and the warping of the trough; other point groups.

Catalogue: SY-10 (proposed SY-10.5–SY-10.7).
-/
namespace Coelestis.Symmetry

open Matrix

set_option autoImplicit false

/-- `cos (2π i / 3)` for `i : ZMod 3`. -/
noncomputable def trigonalCos (i : ZMod 3) : ℝ := if i = 0 then 1 else -1 / 2

/-- `sin (2π i / 3)` for `i : ZMod 3`. -/
noncomputable def trigonalSin (i : ZMod 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)

/-- The two-dimensional real irreducible representation `E` of the trigonal group
`C₃ᵥ ≅ D₃ ≅ DihedralGroup 3`: rotations by `2π i / 3` and reflections `diag(1,-1) · rotation`. -/
noncomputable def trigonalE : DihedralGroup 3 → Matrix (Fin 2) (Fin 2) ℝ
  | .r i => !![trigonalCos i, -trigonalSin i; trigonalSin i, trigonalCos i]
  | .sr i => !![trigonalCos i, -trigonalSin i; -trigonalSin i, -trigonalCos i]

/-- The linear `E ⊗ e` coupling matrices `σ_z` and `-σ_x`, for the mode components `Q_x, Q_y`. -/
def trigonalECoupling : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, -1], !![0, -1; -1, 0]]

theorem trigonal_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

theorem trigonal_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i; decide

theorem trigonal_table :
    (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) + 2 = 0 ∧ (2 : ZMod 3) + 1 = 0 ∧ (2 : ZMod 3) + 2 = 1 ∧
      -(1 : ZMod 3) = 2 ∧ -(2 : ZMod 3) = 1 := by
  decide

theorem trigonal_values :
    trigonalCos 0 = 1 ∧ trigonalCos 1 = -1 / 2 ∧ trigonalCos 2 = -1 / 2 ∧
      trigonalSin 0 = 0 ∧ trigonalSin 1 = Real.sqrt 3 / 2 ∧ trigonalSin 2 = -(Real.sqrt 3 / 2) := by
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [trigonalCos, trigonalSin, h10, h20, h21]

theorem trigonalCos_add (i j : ZMod 3) :
    trigonalCos (i + j) = trigonalCos i * trigonalCos j - trigonalSin i * trigonalSin j := by
  have h := trigonal_sqrt_three
  obtain ⟨t1, t2, t3, t4, -, -⟩ := trigonal_table
  obtain ⟨c0, c1, c2, s0, s1, s2⟩ := trigonal_values
  rcases trigonal_cases i with rfl | rfl | rfl <;> rcases trigonal_cases j with rfl | rfl | rfl <;>
    simp only [t1, t2, t3, t4, c0, c1, c2, s0, s1, s2, zero_add, add_zero] <;> nlinarith

theorem trigonalSin_add (i j : ZMod 3) :
    trigonalSin (i + j) = trigonalSin i * trigonalCos j + trigonalCos i * trigonalSin j := by
  have h := trigonal_sqrt_three
  obtain ⟨t1, t2, t3, t4, -, -⟩ := trigonal_table
  obtain ⟨c0, c1, c2, s0, s1, s2⟩ := trigonal_values
  rcases trigonal_cases i with rfl | rfl | rfl <;> rcases trigonal_cases j with rfl | rfl | rfl <;>
    simp only [t1, t2, t3, t4, c0, c1, c2, s0, s1, s2, zero_add, add_zero] <;> nlinarith

theorem trigonalCos_neg (i : ZMod 3) : trigonalCos (-i) = trigonalCos i := by
  obtain ⟨-, -, -, -, n1, n2⟩ := trigonal_table
  obtain ⟨c0, c1, c2, -, -, -⟩ := trigonal_values
  rcases trigonal_cases i with rfl | rfl | rfl <;> simp only [n1, n2, neg_zero, c0, c1, c2]

theorem trigonalSin_neg (i : ZMod 3) : trigonalSin (-i) = -trigonalSin i := by
  obtain ⟨-, -, -, -, n1, n2⟩ := trigonal_table
  obtain ⟨-, -, -, s0, s1, s2⟩ := trigonal_values
  rcases trigonal_cases i with rfl | rfl | rfl <;> simp only [n1, n2, neg_zero, s0, s1, s2, neg_neg]

/-- Double-angle identities special to `2π i / 3`: `cos 2θ = cos θ`, `sin 2θ = -sin θ`. -/
theorem trigonal_double (i : ZMod 3) :
    trigonalCos i ^ 2 - trigonalSin i ^ 2 = trigonalCos i ∧
      2 * trigonalCos i * trigonalSin i = -trigonalSin i := by
  have h := trigonal_sqrt_three
  obtain ⟨c0, c1, c2, s0, s1, s2⟩ := trigonal_values
  rcases trigonal_cases i with rfl | rfl | rfl <;> simp only [c0, c1, c2, s0, s1, s2] <;>
    constructor <;> nlinarith

theorem trigonal_pythagoras (i : ZMod 3) : trigonalCos i ^ 2 + trigonalSin i ^ 2 = 1 := by
  have h := trigonal_sqrt_three
  obtain ⟨c0, c1, c2, s0, s1, s2⟩ := trigonal_values
  rcases trigonal_cases i with rfl | rfl | rfl <;> simp only [c0, c1, c2, s0, s1, s2] <;> nlinarith

theorem trigonalE_sr (i : ZMod 3) :
    trigonalE (.sr i) = !![1, 0; 0, -1] * trigonalE (.r i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [trigonalE, Matrix.mul_apply, Fin.sum_univ_two]

/-- `trigonalE` is a group homomorphism. -/
theorem trigonalE_mul (g h : DihedralGroup 3) :
    trigonalE (g * h) = trigonalE g * trigonalE h := by
  rcases g with i | i <;> rcases h with j | j <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [trigonalE, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, trigonalCos_add,
      trigonalSin_add, trigonalCos_neg, trigonalSin_neg] <;> ring

theorem trigonalE_one : trigonalE 1 = 1 := by
  rw [DihedralGroup.one_def]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [trigonalE, trigonal_values.1, trigonal_values.2.2.2.1]

/-- `trigonalE` as a monoid homomorphism. -/
private noncomputable def trigonalEHom : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun := trigonalE
  map_one' := trigonalE_one
  map_mul' := trigonalE_mul

/-- `trigonalE g` is orthogonal. -/
theorem trigonalE_mul_transpose (g : DihedralGroup 3) : trigonalE g * (trigonalE g)ᵀ = 1 := by
  rcases g with i | i <;> have hP := trigonal_pythagoras i <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [trigonalE, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- The `e` mode has no totally symmetric component: no nonzero vector is fixed by every
`trigonalE g`. -/
theorem trigonalE_no_fixed (x : Fin 2 → ℝ) (hx : ∀ g, trigonalE g *ᵥ x = x) : x = 0 := by
  have h₁ := congrFun (hx (.sr 0)) 1
  have h₀ := congrFun (hx (.r 1)) 0
  obtain ⟨c0, c1, -, s0, s1, -⟩ := trigonal_values
  simp [trigonalE, c0, c1, s0, s1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at h₀ h₁
  have hy : x 1 = 0 := by linarith
  rw [hy] at h₀
  funext a
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]; linarith
  · simpa using hy

/-- The real symmetric traceless coupling matrix `Q_x σ_z - Q_y σ_x`. -/
private def trigonalRealCoupling (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q 0, -q 1; -q 1, -q 0]

private theorem trigonalRealCoupling_rot (c s : ℝ) (hdc : c ^ 2 - s ^ 2 = c) (hds : 2 * c * s = -s)
    (q : Fin 2 → ℝ) :
    !![c, -s; s, c] * trigonalRealCoupling q * (!![c, -s; s, c])ᵀ =
      trigonalRealCoupling (!![c, -s; s, c] *ᵥ q) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [trigonalRealCoupling, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct] <;>
    first
    | linear_combination (q 0) * hdc + (q 1) * hds
    | linear_combination (q 0) * hds - (q 1) * hdc
    | linear_combination -(q 0) * hdc - (q 1) * hds

private theorem trigonalRealCoupling_refl (q : Fin 2 → ℝ) :
    !![1, 0; 0, -1] * trigonalRealCoupling q * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      trigonalRealCoupling (!![1, 0; 0, -1] *ᵥ q) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [trigonalRealCoupling, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]

/-- The real form of SY-10.5: `D g · V(Q) · D gᵀ = V(D g Q)`. -/
private theorem trigonalRealCoupling_equivariant (g : DihedralGroup 3) (q : Fin 2 → ℝ) :
    trigonalE g * trigonalRealCoupling q * (trigonalE g)ᵀ =
      trigonalRealCoupling (trigonalE g *ᵥ q) := by
  have hRot (i : ZMod 3) (p : Fin 2 → ℝ) :
      trigonalE (.r i) * trigonalRealCoupling p * (trigonalE (.r i))ᵀ =
        trigonalRealCoupling (trigonalE (.r i) *ᵥ p) :=
    trigonalRealCoupling_rot _ _ (trigonal_double i).1 (trigonal_double i).2 p
  rcases g with i | i
  · exact hRot i q
  · rw [trigonalE_sr, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    calc !![1, 0; 0, -1] * trigonalE (.r i) * trigonalRealCoupling q *
            ((trigonalE (.r i))ᵀ * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)
        = !![1, 0; 0, -1] * (trigonalE (.r i) * trigonalRealCoupling q *
            (trigonalE (.r i))ᵀ) * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRot, trigonalRealCoupling_refl]

theorem trigonal_map_ofReal_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    M.map ((↑) : ℝ → ℂ) * N.map ((↑) : ℝ → ℂ) = (M * N).map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem trigonal_conjTranspose_map_ofReal (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.map ((↑) : ℝ → ℂ))ᴴ = Mᵀ.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private theorem trigonalECoupling_sum (q : Fin 2 → ℝ) :
    ∑ α, ((q α : ℝ) : ℂ) • trigonalECoupling α =
      (trigonalRealCoupling q).map ((↑) : ℝ → ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [trigonalECoupling, trigonalRealCoupling, Fin.sum_univ_two]

/-- **SY-10.5 (proposed).** The linear `E ⊗ e` coupling `Q_x σ_z - Q_y σ_x` of a trigonal molecule
is symmetric: conjugating by the electronic `E` representation equals transforming the mode
coordinates by the vibrational `E` representation. Equivalently `[E²]` contains `E`, so a
nonzero linear coupling of an `E` level to an `e` mode is symmetry-allowed. -/
theorem trigonalECoupling_invariant (g : DihedralGroup 3) (q : Fin 2 → ℝ) :
    (trigonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • trigonalECoupling α) *
        ((trigonalE g).map ((↑) : ℝ → ℂ))ᴴ =
      ∑ α, (((trigonalE g *ᵥ q) α : ℝ) : ℂ) • trigonalECoupling α := by
  rw [trigonalECoupling_sum, trigonalECoupling_sum, trigonal_conjTranspose_map_ofReal,
    trigonal_map_ofReal_mul, trigonal_map_ofReal_mul, trigonalRealCoupling_equivariant]

/-- **SY-10.6 (proposed).** Multiplicity one: every Hermitian linear coupling of the electronic
`E` doublet to the `e` mode that is symmetric under the trigonal group is a real multiple `F` of
`(σ_z, -σ_x)`. So the symmetry-allowed linear `E ⊗ e` coupling is a single real constant `F`, and
the nonvanishing of the coupling along any nonzero direction is exactly `F ≠ 0`. -/
theorem trigonalECoupling_unique (V : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : ∀ α, (V α).IsHermitian)
    (hInvariant : ∀ (g : DihedralGroup 3) (q : Fin 2 → ℝ),
      (trigonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) *
          ((trigonalE g).map ((↑) : ℝ → ℂ))ᴴ =
        ∑ α, (((trigonalE g *ᵥ q) α : ℝ) : ℂ) • V α) :
    ∃ F : ℝ, ∀ α, V α = (F : ℂ) • trigonalECoupling α := by
  obtain ⟨c0, c1, -, s0, s1, -⟩ := trigonal_values
  have h1 := hInvariant (.sr 0) (Pi.single 0 1)
  have h2 := hInvariant (.sr 0) (Pi.single 1 1)
  have h3 := hInvariant (.r 1) (Pi.single 0 1)
  simp only [Fin.sum_univ_two, trigonalE, c0, c1, s0, s1] at h1 h2 h3
  have e1 := congrFun (congrFun h1 0) 1
  have e2 := congrFun (congrFun h2 0) 0
  have e3 := congrFun (congrFun h3 0) 0
  have e4 := congrFun (congrFun h3 0) 1
  have e5 := congrFun (congrFun h2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply] at e1 e2 e3 e4 e5
  have hC : ((Real.sqrt 3 : ℝ) : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, trigonal_sqrt_three]; norm_num
  have z01 : V 0 0 1 = 0 := by linear_combination -e1 / 2
  have z10 : V 0 1 0 = 0 := by rw [← (hHerm 0).apply 1 0, z01, star_zero]
  have y00 : V 1 0 0 = 0 := by linear_combination e2 / 2
  have y11 : V 1 1 1 = 0 := by linear_combination e5 / 2
  rw [z01, z10, y00] at e3
  rw [z01, z10] at e4
  have d11 : V 0 1 1 = -V 0 0 0 := by
    linear_combination (4 / 3 : ℂ) * e3 - (V 0 1 1 / 3) * hC
  rw [d11] at e4
  have y01 : V 1 0 1 = -V 0 0 0 := by
    linear_combination (-2 / 3 * ((Real.sqrt 3 : ℝ) : ℂ)) * e4 - ((V 1 0 1 + V 0 0 0) / 3) * hC
  have hReal : ((V 0 0 0).re : ℂ) = V 0 0 0 :=
    Complex.conj_eq_iff_re.mp ((hHerm 0).apply 0 0)
  have y10 : V 1 1 0 = -V 0 0 0 := by
    rw [← (hHerm 1).apply 1 0, y01, ← hReal]
    simp
  refine ⟨(V 0 0 0).re, fun α => ?_⟩
  rw [hReal]
  ext i j
  fin_cases α <;> fin_cases i <;> fin_cases j <;>
    simp [trigonalECoupling, z01, z10, d11, y00, y11, y01, y10]
/-- The electronic `E` representation as unitary matrices. -/
private noncomputable def trigonalEUnitary (g : DihedralGroup 3) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(trigonalE g).map ((↑) : ℝ → ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      trigonal_conjTranspose_map_ofReal, trigonal_map_ofReal_mul, trigonalE_mul_transpose]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp⟩

/-- **SY-10.7 (proposed).** Jahn–Teller instability of the trigonal `E ⊗ e` problem. For a
nonzero coupling constant `F` and a nonzero distortion direction `Q`, the doubly degenerate
level with the linear coupling `F (Q_x σ_z - Q_y σ_x)` and isotropic stiffness `k ≥ 0` splits into
branches strictly below and above the original energy for all sufficiently small positive
displacements `t` along `Q`. -/
theorem jahn_teller_trigonal_e_e (F : ℝ) (hF : F ≠ 0) (q : Fin 2 → ℝ) (hq : q ≠ 0)
    (E₀ k : ℝ) (hElastic : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ Elo Ehi : ℝ, Elo < E₀ ∧ E₀ < Ehi ∧
        ∃ vlo vhi : Fin 2 → ℂ, vlo ≠ 0 ∧ vhi ≠ 0 ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (t : ℂ) • ∑ α, ((q α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α)) *ᵥ vlo =
            (Elo : ℂ) • vlo) ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (t : ℂ) • ∑ α, ((q α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α)) *ᵥ vhi =
            (Ehi : ℂ) • vhi) := by
  have hScaled (p : Fin 2 → ℝ) :
      ∑ α, ((p α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α) =
        (F : ℂ) • ∑ α, ((p α : ℝ) : ℂ) • trigonalECoupling α := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ => smul_comm _ _ _
  have hInvariant (g : DihedralGroup 3) (p : Fin 2 → ℝ) :
      (trigonalEUnitary g : Matrix (Fin 2) (Fin 2) ℂ) *
          (∑ α, ((p α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α)) *
          star (trigonalEUnitary g : Matrix (Fin 2) (Fin 2) ℂ) =
        ∑ α, (((trigonalEHom g *ᵥ p) α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α) := by
    rw [hScaled, hScaled, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg _ (trigonalECoupling_invariant g p)
  have hSymm := jahn_teller_symmetry_average_eq_zero trigonalEUnitary trigonalEHom
    (fun α => (F : ℂ) • trigonalECoupling α) hInvariant (fun x hx => trigonalE_no_fixed x hx) q
  have hReal : ∑ α, ((q α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α) =
      (F • trigonalRealCoupling q).map ((↑) : ℝ → ℂ) := by
    rw [hScaled, trigonalECoupling_sum]
    ext a b
    simp
  have hHerm : (∑ α, ((q α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α)).IsHermitian := by
    rw [hReal, Matrix.IsHermitian, trigonal_conjTranspose_map_ofReal]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [trigonalRealCoupling]
  have hActive : ∑ α, ((q α : ℝ) : ℂ) • ((F : ℂ) • trigonalECoupling α) ≠ 0 := by
    rw [hReal]
    intro hZero
    apply hq
    have h00 := congrFun (congrFun hZero 0) 0
    have h01 := congrFun (congrFun hZero 0) 1
    simp [trigonalRealCoupling, hF] at h00 h01
    funext a
    fin_cases a
    · simpa using h00
    · simpa using h01
  exact jahn_teller_block_instability (by simp) _ hHerm hActive trigonalEUnitary hSymm E₀ k
    hElastic

end Coelestis.Symmetry
