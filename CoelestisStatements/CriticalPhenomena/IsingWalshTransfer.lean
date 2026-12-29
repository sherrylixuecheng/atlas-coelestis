import CoelestisStatements.CriticalPhenomena.IsingEvenRate
import CoelestisStatements.CriticalPhenomena.IsingVerticalWalsh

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
  sorry

theorem ising_transfer_walsh_conjugation (w : ℕ) (K : ℝ) :
    isingTorusTransfer w K = isingWalshMatrix w * isingWalshTransfer w K *
      (((2 : ℝ) ^ (w + 1))⁻¹ • (isingWalshMatrix w)ᵀ) := by
  sorry

theorem ising_even_walsh_intertwines (w : ℕ) :
    isingEvenMatrix w * isingWalshMatrix w = isingWalshMatrix w * isingWalshEven w := by
  sorry

theorem ising_even_trace_walsh (w : ℕ) (K : ℝ) (n : ℕ) :
    isingEvenTrace w K n = Matrix.trace (isingWalshTransfer w K ^ n * isingWalshEven w) := by
  sorry

end Coelestis.CriticalPhenomena
