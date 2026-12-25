import Coelestis.ManyBody.WickFourOperatorNormalOrder

/-! # Two-mode checks of the fully normal-ordered four-letter Wick identity

The instance `a₀ a₁ c†₁ c†₀` keeps only the contractions `δ₁₁` and `δ₀₀`, so its normal-ordered
form has two number operators and the double contraction `1`; its vacuum expectation is `1`,
and swapping the two creators flips the sign. -/
namespace CoelestisTest.ManyBody

open Coelestis.ManyBody QM.ManyBody

example : ann (0 : Fin 2) * ann 1 * cre 1 * cre 0 =
    cre 1 * cre 0 * ann 0 * ann 1 - cre 0 * ann 0 - cre 1 * ann 1 + 1 := by
  simpa [wickContraction] using wick_four_normal_order_full (0 : Fin 2) 1 1 0

example : (ann (0 : Fin 2) * ann 1 * cre 1 * cre 0 : FockOp 2) ∅ ∅ = 1 := by
  simpa using wick_four_vacuum_expectation (0 : Fin 2) 1 1 0

example : (ann (0 : Fin 2) * ann 1 * cre 0 * cre 1 : FockOp 2) ∅ ∅ = -1 := by
  simpa using wick_four_vacuum_expectation (0 : Fin 2) 1 0 1

/-- With a repeated annihilator the word vanishes, and so does its vacuum expectation. -/
example : (ann (0 : Fin 2) * ann 0 * cre 0 * cre 1 : FockOp 2) ∅ ∅ = 0 := by
  simpa using wick_four_vacuum_expectation (0 : Fin 2) 0 0 1

end CoelestisTest.ManyBody
