import Coelestis.CriticalPhenomena.IsingEvenRate

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example (K : ℝ) (hK : 0 < K) (w h : ℕ) :
    0 < isingEvenSignSum w K (h + 1) :=
  (pow_pos (Real.exp_pos _) _).trans_le (ising_even_sign_sum_bounds K hK w h).1

example (K : ℝ) (n : ℕ) :
    isingEvenSignSum 0 K n = Real.exp (isingEvenLogRate 0 K) ^ n := by
  have sets : (Finset.range (0 + 1)).powerset.filter (fun s => Even s.card) = {∅} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨sub, even⟩
      rcases Finset.subset_singleton_iff.mp sub with eq | eq
      · exact eq
      · simp [eq] at even
    · rintro rfl
      simp
  rw [isingEvenSignSum, sets]
  simp [isingEvenLogRate]

example (w : ℕ) (K : ℝ) :
    isingEvenTrace w K 0 = (2 : ℝ) ^ w := by
  have flip (a : Fin (w + 1) → Bool) : isingRowFlip a ≠ a := by
    intro eq
    have atZero := congrFun eq 0
    cases h : a 0 <;> simp [isingRowFlip, h] at atZero
  simp [isingEvenTrace, isingEvenProjector, flip, pow_succ]

end Coelestis.CriticalPhenomena
