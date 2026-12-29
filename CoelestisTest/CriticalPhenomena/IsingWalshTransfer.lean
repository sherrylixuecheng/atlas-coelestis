import Coelestis.CriticalPhenomena.IsingWalshTransfer

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example (w : ℕ) :
    isingWalshEven w (fun _ => false) (fun _ => false) = 1 := by
  simp [isingWalshEven]

example (w : ℕ) (K : ℝ) (n : ℕ) :
    Matrix.trace (isingWalshTransfer w K ^ n * isingWalshEven w) = isingEvenTrace w K n :=
  (ising_even_trace_walsh w K n).symm

example (K : ℝ) :
    Matrix.trace (isingWalshTransfer 0 K ^ 0 * isingWalshEven 0) = 1 := by
  rw [← ising_even_trace_walsh]
  have flip (a : Fin 1 → Bool) : isingRowFlip a ≠ a := by
    intro eq
    have atZero := congrFun eq 0
    cases h : a 0 <;> simp [isingRowFlip, h] at atZero
  simp [isingEvenTrace, isingEvenProjector, flip]

end Coelestis.CriticalPhenomena
