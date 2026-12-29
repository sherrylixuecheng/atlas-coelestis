import Coelestis.CriticalPhenomena.IsingEvenRate
import Coelestis.CriticalPhenomena.IsingVerticalWalsh

/-!
# CP-05 · Ordered Walsh representation of the periodic transfer

For an arbitrary real coupling, combine the horizontal bond factors in
site order and apply the diagonal vertical factor on the right. The same
change of basis carries the spin-flip projector to diagonal mask parity,
giving the projected trace of every power. These identities implement the
factorization in Kastening, arXiv:cond-mat/0111380v2, equations (3)–(8).
The spectrum of the product remains a separate problem.
-/

set_option autoImplicit false
open Matrix
open CondensedMatter (IsingModel)
namespace Coelestis.CriticalPhenomena

/-- Horizontal factors in increasing site order, followed by the vertical factor. -/
noncomputable def isingWalshTransfer (w : ℕ) (K : ℝ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  ((List.finRange (w + 1)).map (fun i =>
    Real.cosh K • (1 : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ) +
      Real.sinh K • isingWalshBond w i)).prod * diagonal (isingVerticalRate w K)

/-- The even-sector projector in the character basis. -/
noncomputable def isingWalshEven (w : ℕ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  diagonal (fun m => (1 + ∏ i, if m i then (-1 : ℝ) else 1) / 2)

/-- Matrix of the spin-flip projector in the physical row basis. -/
noncomputable def isingEvenMatrix (w : ℕ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  fun a b => isingEvenProjector (fun c => if c = b then 1 else 0) a

theorem ising_transfer_walsh_intertwines (w : ℕ) (K : ℝ) :
    isingTorusTransfer w K * isingWalshMatrix w =
      isingWalshMatrix w * isingWalshTransfer w K := by
  let b := fun (i : Fin (w + 1)) (a : Fin (w + 1) → Bool) =>
    IsingModel.spin (a i) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ i))
  let F := fun i => Real.cosh K •
    (1 : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ) +
      Real.sinh K • isingWalshBond w i
  have ordered (l : List (Fin (w + 1))) :
      diagonal (fun a => Real.exp (K * (l.map (fun i => b i a)).sum)) *
        isingWalshMatrix w = isingWalshMatrix w * (l.map F).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, ← ising_walsh_horizontal_exp,
        mul_assoc, ← ih, ← mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 1
      congr 1
      funext a
      rw [List.map_cons, List.sum_cons, mul_add, Real.exp_add]
  have full := ordered (List.finRange (w + 1))
  simp only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] at full
  rw [ising_transfer_horizontal_vertical, mul_assoc, ising_vertical_walsh_diagonal,
    ← mul_assoc, isingWalshTransfer, ← mul_assoc]
  exact congrArg (fun M => M * diagonal (isingVerticalRate w K)) full

theorem ising_transfer_walsh_conjugation (w : ℕ) (K : ℝ) :
    isingTorusTransfer w K = isingWalshMatrix w * isingWalshTransfer w K *
      (((2 : ℝ) ^ (w + 1))⁻¹ • (isingWalshMatrix w)ᵀ) := by
  rw [← ising_transfer_walsh_intertwines, mul_assoc, (ising_walsh_inverse w).2, mul_one]

theorem ising_even_walsh_intertwines (w : ℕ) :
    isingEvenMatrix w * isingWalshMatrix w = isingWalshMatrix w * isingWalshEven w := by
  ext a m
  rw [Matrix.mul_apply, isingWalshEven, Matrix.mul_diagonal]
  simp only [isingEvenMatrix, isingEvenProjector, isingWalshMatrix, div_mul_eq_mul_div,
    add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
  simp [ising_walsh_flip]
  ring

theorem ising_even_trace_walsh (w : ℕ) (K : ℝ) (n : ℕ) :
    isingEvenTrace w K n = Matrix.trace (isingWalshTransfer w K ^ n * isingWalshEven w) := by
  let W := isingWalshMatrix w
  let U := ((2 : ℝ) ^ (w + 1))⁻¹ • Wᵀ
  let M := isingWalshTransfer w K
  let T := isingTorusTransfer w K
  have power (k : ℕ) : T ^ k * W = W * M ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, ising_transfer_walsh_intertwines, ← mul_assoc, ih,
        mul_assoc, pow_succ]
  have proj : isingEvenMatrix w * W = W * isingWalshEven w := ising_even_walsh_intertwines w
  have inv : W * U = 1 := (ising_walsh_inverse w).2
  have inv' : U * W = 1 := (ising_walsh_inverse w).1
  calc
    isingEvenTrace w K n = trace (T ^ n * isingEvenMatrix w) := by
      simp only [isingEvenTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        isingEvenMatrix, Matrix.mulVec, dotProduct, T]
    _ = trace (T ^ n * isingEvenMatrix w * W * U) := by rw [mul_assoc, inv, mul_one]
    _ = trace (W * (M ^ n * isingWalshEven w) * U) := by
      rw [mul_assoc (T ^ n) (isingEvenMatrix w), proj, ← mul_assoc, power, mul_assoc W (M ^ n)]
    _ = trace (M ^ n * isingWalshEven w) := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, inv', one_mul]

end Coelestis.CriticalPhenomena
