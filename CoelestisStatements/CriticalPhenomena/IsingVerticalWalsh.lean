import CoelestisStatements.CriticalPhenomena.IsingParitySector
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
  sorry

theorem ising_vertical_walsh_action (w : ℕ) (K : ℝ) (m : Fin (w + 1) → Bool) :
    isingVertical w K *ᵥ isingWalsh w m = isingVerticalRate w K m • isingWalsh w m := by
  sorry

theorem ising_walsh_flip (w : ℕ) (m a : Fin (w + 1) → Bool) :
    isingWalsh w m (isingRowFlip a) =
      (∏ i, if m i then (-1 : ℝ) else 1) * isingWalsh w m a := by
  sorry

theorem ising_walsh_orthogonality (w : ℕ) (m p : Fin (w + 1) → Bool) :
    ∑ a, isingWalsh w m a * isingWalsh w p a =
      if m = p then (2 : ℝ) ^ (w + 1) else 0 := by
  sorry

theorem ising_walsh_inverse (w : ℕ) :
    ((2 : ℝ) ^ (w + 1))⁻¹ • (isingWalshMatrix w)ᵀ * isingWalshMatrix w = 1 ∧
    isingWalshMatrix w * (((2 : ℝ) ^ (w + 1))⁻¹ • (isingWalshMatrix w)ᵀ) = 1 := by
  sorry

theorem ising_vertical_walsh_diagonal (w : ℕ) (K : ℝ) :
    isingVertical w K * isingWalshMatrix w =
      isingWalshMatrix w * diagonal (isingVerticalRate w K) := by
  sorry

theorem ising_transfer_walsh_action (w : ℕ) (K : ℝ) (m : Fin (w + 1) → Bool)
    (a : Fin (w + 1) → Bool) :
    (isingTorusTransfer w K *ᵥ isingWalsh w m) a =
      isingHorizontalWeight w K a * (isingVerticalRate w K m * isingWalsh w m a) := by
  sorry

theorem ising_walsh_toggle (w : ℕ) (i : Fin (w + 1)) (m a : Fin (w + 1) → Bool) :
    isingWalsh w (isingWalshToggle i m) a = IsingModel.spin (a i) * isingWalsh w m a := by
  sorry

theorem ising_walsh_horizontal_bond (w : ℕ) (i : Fin (w + 1)) :
    diagonal (fun a : Fin (w + 1) → Bool =>
      IsingModel.spin (a i) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ i))) *
      isingWalshMatrix w = isingWalshMatrix w * isingWalshBond w i := by
  sorry

theorem ising_walsh_horizontal_exp (w : ℕ) (K : ℝ) (i : Fin (w + 1)) :
    diagonal (fun a : Fin (w + 1) → Bool =>
      Real.exp (K * (IsingModel.spin (a i) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ i))))) *
      isingWalshMatrix w = isingWalshMatrix w *
        (Real.cosh K • (1 : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ) +
          Real.sinh K • isingWalshBond w i) := by
  sorry

end Coelestis.CriticalPhenomena
