import Lightlike.Spacetime.RiemannSymmetry

/-!
# Coordinate calculations for GR-19 and GR-24

Expanding a direction in the coordinate basis expresses the Fréchet derivative through
partial derivatives. Exchanging finite sums rotates the three indices of a contraction.
-/

namespace Coelestis.GeneralRelativity

open Lightlike

variable {n : ℕ}

/-- Apply the Fréchet derivative by summing the coordinate partials weighted by the direction. -/
lemma fderiv_apply_eq_sum_pd (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ m, v m * pd m f x := by
  conv_lhs => rw [show v = ∑ m, v m • (Pi.single m (1 : ℝ) : Fin n → ℝ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul, pd]

/-- Bring the outermost summation index to the innermost position. -/
lemma sum3_rot (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Coelestis.GeneralRelativity
