import Lightlike.Spacetime.RiemannSymmetry

/-!
# Coordinate calculations for GR-19 and GR-24

Expanding a direction in the coordinate basis expresses the Fréchet derivative through
partial derivatives. Exchanging finite sums rotates the three indices of a contraction.

Statement mirror of `Coelestis.GeneralRelativity.ChartCalculus`; awaiting the owner's statement
review.
-/

namespace Coelestis.GeneralRelativity

open Lightlike

variable {n : ℕ}

/-- Apply the Fréchet derivative by summing the coordinate partials weighted by the direction. -/
lemma fderiv_apply_eq_sum_pd (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ m, v m * pd m f x := by
  sorry

/-- Bring the outermost summation index to the innermost position. -/
lemma sum3_rot (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  sorry

end Coelestis.GeneralRelativity
