import Coelestis.CriticalPhenomena.IsingOrderedSymbolRoot

/-! CP-84 tests: the ordered-phase square root of the diagonal symbol at `k = 1/2`. -/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

example (x : AddCircle (1 : ℝ)) :
    Complex.exp (isingDiagonalLogSymbol 0 x) = 1 := by
  simp [isingDiagonalLogSymbol]

private lemma abs_half_lt_one : |(1 / 2 : ℝ)| < 1 := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- Non-vacuity witness: at `k = 1/2` the hypothesis `|k| < 1` holds and the theorem gives a
unimodular square root of the squared symbol at every momentum. -/
example (x : AddCircle (1 : ℝ)) :
    ‖Complex.exp (isingDiagonalLogSymbol (1 / 2) x)‖ = 1 ∧
      Complex.exp (isingDiagonalLogSymbol (1 / 2) x) ^ 2 = isingSquaredSymbol (1 / 2) x := by
  obtain ⟨-, hNorm, hSquare⟩ := ising_ordered_symbol_root abs_half_lt_one x
  exact ⟨hNorm, hSquare⟩

/-- Known answer: at zero momentum the squared symbol is `(1 - 1/2)/(1 - 1/2) = 1`. -/
private lemma squaredSymbol_half_zero : isingSquaredSymbol (1 / 2) 0 = 1 := by
  rw [isingSquaredSymbol, AddCircle.fourier_eval_zero, AddCircle.fourier_eval_zero]
  exact div_self (by norm_num)

/-- Known answer through the theorem: at zero momentum, `a = 1/2` is real and positive,
so the branch `‖a‖/a` equals 1. -/
example : Complex.exp (isingDiagonalLogSymbol (1 / 2) 0) = 1 := by
  obtain ⟨hRoot, -, -⟩ := ising_ordered_symbol_root abs_half_lt_one 0
  rw [hRoot, AddCircle.fourier_eval_zero]
  have ha : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * 1 = ((1 / 2 : ℝ) : ℂ) := by
    push_cast <;> ring
  rw [ha, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact div_self (by norm_num)

/-- The square of the root at zero momentum agrees with the squared symbol value 1. -/
example : Complex.exp (isingDiagonalLogSymbol (1 / 2) 0) ^ 2 = 1 := by
  obtain ⟨-, -, hSquare⟩ := ising_ordered_symbol_root abs_half_lt_one 0
  rw [hSquare, squaredSymbol_half_zero]

end Coelestis.CriticalPhenomena
