import Coelestis.CriticalPhenomena.IsingParitySector
import Mathlib.Analysis.Complex.Trigonometric

/-!
# CP-05 · Walsh diagonalization of the vertical Ising factor

For any real coupling and periodic width `w + 1`, factor the actual
transfer into its horizontal source weight and vertical bond matrix.
The vertical matrix acts diagonally on the product characters. The
product-of-sums identity also gives the inverse change of basis.
See Kastening, arXiv:cond-mat/0111380v2, equations (3)–(8).
-/

set_option autoImplicit false
open Matrix
open CondensedMatter (IsingModel)
namespace Coelestis.CriticalPhenomena

/-- Matrix of the vertical bonds between two successive rows. -/
noncomputable def isingVertical (w : ℕ) (K : ℝ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  fun a b => Real.exp (K * ∑ i, IsingModel.spin (a i) * IsingModel.spin (b i))

/-- Horizontal bonds charged to the source row, including the wrap bond. -/
noncomputable def isingHorizontalWeight (w : ℕ) (K : ℝ) (a : Fin (w + 1) → Bool) : ℝ :=
  Real.exp (K * ∑ i, IsingModel.spin (a i) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ i)))

/-- A true mask bit selects the spin character at that site. -/
noncomputable def isingWalsh (w : ℕ) (m a : Fin (w + 1) → Bool) : ℝ :=
  ∏ i, if m i then IsingModel.spin (a i) else 1

/-- The eigenvalue of the vertical factor at mask `m`. -/
noncomputable def isingVerticalRate (w : ℕ) (K : ℝ) (m : Fin (w + 1) → Bool) : ℝ :=
  ∏ i, if m i then 2 * Real.sinh K else 2 * Real.cosh K

/-- The character table, with row configurations indexing its rows. -/
noncomputable def isingWalshMatrix (w : ℕ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  fun a m => isingWalsh w m a

/-- Toggle one mask bit. Two successive toggles cancel at a self-bond. -/
def isingWalshToggle {w : ℕ} (i : Fin (w + 1)) (m : Fin (w + 1) → Bool) :
    Fin (w + 1) → Bool := fun j => if j = i then !(m j) else m j

/-- Permutation matrix for the two mask toggles of a periodic horizontal bond. -/
def isingWalshBond (w : ℕ) (i : Fin (w + 1)) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  fun p m => if p = isingWalshToggle i (isingWalshToggle (Fin.lastCases 0 Fin.succ i) m)
    then 1 else 0

theorem ising_transfer_horizontal_vertical (w : ℕ) (K : ℝ) :
    isingTorusTransfer w K = diagonal (isingHorizontalWeight w K) * isingVertical w K := by
  ext a b
  rw [Matrix.diagonal_mul, isingTorusTransfer, isingHorizontalWeight, isingVertical,
    Finset.sum_add_distrib, mul_add, Real.exp_add]

theorem ising_vertical_walsh_action (w : ℕ) (K : ℝ) (m : Fin (w + 1) → Bool) :
    isingVertical w K *ᵥ isingWalsh w m = isingVerticalRate w K m • isingWalsh w m := by
  funext a
  simp only [Matrix.mulVec, dotProduct, isingVertical, isingWalsh, isingVerticalRate,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  let f := fun (i : Fin (w + 1)) (b : Bool) =>
    Real.exp (K * (IsingModel.spin (a i) * IsingModel.spin b)) *
      (if m i then IsingModel.spin b else 1)
  change (∑ b : Fin (w + 1) → Bool, ∏ i, f i (b i)) = _
  rw [← Fintype.prod_sum f]
  apply Finset.prod_congr rfl
  intro i _
  unfold f
  cases ha : a i <;> cases hm : m i <;>
    simp [ha, hm, IsingModel.spin, Real.cosh_eq, Real.sinh_eq] <;> ring

theorem ising_walsh_flip (w : ℕ) (m a : Fin (w + 1) → Bool) :
    isingWalsh w m (isingRowFlip a) =
      (∏ i, if m i then (-1 : ℝ) else 1) * isingWalsh w m a := by
  unfold isingWalsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hm : m i <;> cases ha : a i <;> simp [hm, ha, isingRowFlip, IsingModel.spin]

theorem ising_walsh_orthogonality (w : ℕ) (m p : Fin (w + 1) → Bool) :
    ∑ a, isingWalsh w m a * isingWalsh w p a =
      if m = p then (2 : ℝ) ^ (w + 1) else 0 := by
  let f := fun (i : Fin (w + 1)) (b : Bool) =>
    (if m i then IsingModel.spin b else 1) * (if p i then IsingModel.spin b else 1)
  simp only [isingWalsh, ← Finset.prod_mul_distrib]
  change (∑ a : Fin (w + 1) → Bool, ∏ i, f i (a i)) = _
  rw [← Fintype.prod_sum f]
  have site (i : Fin (w + 1)) : ∑ b, f i b = if m i = p i then 2 else 0 := by
    cases hm : m i <;> cases hp : p i <;> norm_num [f, hm, hp, IsingModel.spin]
  simp_rw [site]
  split
  · rename_i eq
    simp [eq]
  · rename_i ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem ising_walsh_inverse (w : ℕ) :
    ((2 : ℝ) ^ (w + 1))⁻¹ • (isingWalshMatrix w)ᵀ * isingWalshMatrix w = 1 ∧
    isingWalshMatrix w * (((2 : ℝ) ^ (w + 1))⁻¹ • (isingWalshMatrix w)ᵀ) = 1 := by
  have rows (a b : Fin (w + 1) → Bool) :
      ∑ m, isingWalsh w m a * isingWalsh w m b =
        if a = b then (2 : ℝ) ^ (w + 1) else 0 := by
    let f := fun (i : Fin (w + 1)) (z : Bool) =>
      (if z then IsingModel.spin (a i) else 1) * (if z then IsingModel.spin (b i) else 1)
    simp only [isingWalsh, ← Finset.prod_mul_distrib]
    change (∑ m : Fin (w + 1) → Bool, ∏ i, f i (m i)) = _
    rw [← Fintype.prod_sum f]
    have site (i : Fin (w + 1)) : ∑ z, f i z = if a i = b i then 2 else 0 := by
      cases ha : a i <;> cases hb : b i <;> norm_num [f, ha, hb, IsingModel.spin]
    simp_rw [site]
    split
    · rename_i eq
      simp [eq]
    · rename_i ne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  constructor
  · ext m p
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, isingWalshMatrix, smul_eq_mul]
    rw [ising_walsh_orthogonality]
    split <;> simp
  · ext a b
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, isingWalshMatrix, smul_eq_mul]
    rw [rows]
    split <;> simp

theorem ising_vertical_walsh_diagonal (w : ℕ) (K : ℝ) :
    isingVertical w K * isingWalshMatrix w =
      isingWalshMatrix w * diagonal (isingVerticalRate w K) := by
  ext a m
  rw [Matrix.mul_diagonal]
  exact (congrFun (ising_vertical_walsh_action w K m) a).trans (mul_comm _ _)

theorem ising_transfer_walsh_action (w : ℕ) (K : ℝ) (m : Fin (w + 1) → Bool)
    (a : Fin (w + 1) → Bool) :
    (isingTorusTransfer w K *ᵥ isingWalsh w m) a =
      isingHorizontalWeight w K a * (isingVerticalRate w K m * isingWalsh w m a) := by
  rw [ising_transfer_horizontal_vertical, ← Matrix.mulVec_mulVec, ising_vertical_walsh_action,
    Matrix.mulVec_diagonal]
  rfl

theorem ising_walsh_toggle (w : ℕ) (i : Fin (w + 1)) (m a : Fin (w + 1) → Bool) :
    isingWalsh w (isingWalshToggle i m) a = IsingModel.spin (a i) * isingWalsh w m a := by
  unfold isingWalsh
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have rest : ∏ j ∈ Finset.univ.erase i, (if isingWalshToggle i m j then IsingModel.spin (a j) else 1) =
      ∏ j ∈ Finset.univ.erase i, (if m j then IsingModel.spin (a j) else 1) := by
    exact Finset.prod_congr rfl fun j hj => by simp [isingWalshToggle, (Finset.mem_erase.mp hj).1]
  rw [rest, ← mul_assoc]
  cases hm : m i <;> cases ha : a i <;> simp [isingWalshToggle, hm, ha, IsingModel.spin]

theorem ising_walsh_horizontal_bond (w : ℕ) (i : Fin (w + 1)) :
    diagonal (fun a : Fin (w + 1) → Bool =>
      IsingModel.spin (a i) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ i))) *
      isingWalshMatrix w = isingWalshMatrix w * isingWalshBond w i := by
  ext a m
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp [isingWalshMatrix, isingWalshBond, ising_walsh_toggle, mul_assoc]

theorem ising_walsh_horizontal_exp (w : ℕ) (K : ℝ) (i : Fin (w + 1)) :
    diagonal (fun a : Fin (w + 1) → Bool =>
      Real.exp (K * (IsingModel.spin (a i) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ i))))) *
      isingWalshMatrix w = isingWalshMatrix w *
        (Real.cosh K • (1 : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ) +
          Real.sinh K • isingWalshBond w i) := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    ← ising_walsh_horizontal_bond]
  ext a m
  rw [Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.diagonal_mul]
  simp only [smul_eq_mul]
  cases ha : a i <;> cases hb : a (Fin.lastCases 0 Fin.succ i) <;>
    simp [ha, hb, IsingModel.spin, Real.cosh_eq, Real.sinh_eq] <;> ring

end Coelestis.CriticalPhenomena
