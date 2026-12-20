import Coelestis.CriticalPhenomena.IsingParitySector
namespace Coelestis.CriticalPhenomena
open Matrix
open scoped Matrix
example (w : ℕ) (K : ℝ) (a b : Fin (w + 1) → Bool) :
    isingTorusTransfer w K (isingRowFlip a) (isingRowFlip b) = isingTorusTransfer w K a b := by
  exact isingTorusTransfer_flip_rows w K a b

example (w : ℕ) (K : ℝ) (a : Fin (w + 1) → Bool)
    (f : (Fin (w + 1) → Bool) → ℝ)
    (hEven : ∀ a, f (isingRowFlip a) = f a) :
    (isingTorusTransfer w K *ᵥ f) (isingRowFlip a) =
      (isingTorusTransfer w K *ᵥ f) a := by
  exact isingTorusTransfer_even_invariant w K f hEven a

example (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) (a : Fin (w + 1) → Bool) :
    isingEvenProjector f a + isingOddProjector f a = f a := by
  exact isingProjector_decomposition w f a

example (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) (a : Fin (w + 1) → Bool) :
    isingEvenProjector f a + isingOddProjector f a = f a := by
  exact isingProjector_decomposition w f a

example (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) (a : Fin (w + 1) → Bool) :
    isingEvenProjector f (isingRowFlip a) = isingEvenProjector f a := by
  exact isingEvenProjector_even w f a

example (w : ℕ) (K : ℝ) (f : (Fin (w + 1) → Bool) → ℝ) (a : Fin (w + 1) → Bool) :
    (isingTorusTransfer w K *ᵥ f) a =
      (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) a +
        (isingTorusTransfer w K *ᵥ (isingOddProjector f)) a := by
  exact isingTorusTransfer_projector_decomposition w K f a

example (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingEvenProjector (isingEvenProjector f) = isingEvenProjector f := by
  exact isingEvenProjector_idempotent w f

example (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingOddProjector (isingOddProjector f) = isingOddProjector f := by
  exact isingOddProjector_idempotent w f

example (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingEvenProjector (isingOddProjector f) = 0 := by
  exact isingEvenProjector_odd_part_zero w f

example (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingOddProjector (isingEvenProjector f) = 0 := by
  exact isingOddProjector_even_part_zero w f

example (w : ℕ) (K : ℝ) (f : (Fin (w + 1) → Bool) → ℝ)
    (a : Fin (w + 1) → Bool) :
    (isingTorusTransfer w K *ᵥ (isingOddProjector f)) a =
      isingOddProjector (isingTorusTransfer w K *ᵥ f) a := by
  exact isingTorusTransfer_commutes_odd_projector w K f a

example (w : ℕ) (K : ℝ) (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ)
    (a : Fin (w + 1) → Bool) :
    ((isingTorusTransfer w K) ^ n *ᵥ (isingEvenProjector f)) a =
      isingEvenProjector ((isingTorusTransfer w K) ^ n *ᵥ f) a := by
  exact isingTorusTransfer_power_commutes_even_projector w K f n a

example (w : ℕ) (K : ℝ) (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ)
    (a : Fin (w + 1) → Bool) :
    ((isingTorusTransfer w K) ^ n *ᵥ (isingOddProjector f)) a =
      isingOddProjector ((isingTorusTransfer w K) ^ n *ᵥ f) a := by
  exact isingTorusTransfer_power_commutes_odd_projector w K f n a

example (w : ℕ) (K : ℝ) (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ)
    (a : Fin (w + 1) → Bool) :
    ((isingTorusTransfer w K) ^ n *ᵥ f) a =
      ((isingTorusTransfer w K) ^ n *ᵥ (isingEvenProjector f)) a +
        ((isingTorusTransfer w K) ^ n *ᵥ (isingOddProjector f)) a := by
  exact isingTorusTransfer_power_projector_decomposition w K f n a

example (w : ℕ) (K : ℝ) (f : (Fin (w + 1) → Bool) → ℝ)
    (a : Fin (w + 1) → Bool) :
    (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) a =
      isingEvenProjector (isingTorusTransfer w K *ᵥ f) a := by
  exact isingTorusTransfer_commutes_even_projector w K f a

example (w : ℕ) (K : ℝ) (n : ℕ) :
    Matrix.trace ((isingTorusTransfer w K) ^ n) =
      ∑ a, ((isingTorusTransfer w K) ^ n *ᵥ
        (isingEvenProjector (fun b => if b = a then 1 else 0))) a +
      ∑ a, ((isingTorusTransfer w K) ^ n *ᵥ
        (isingOddProjector (fun b => if b = a then 1 else 0))) a := by
  exact isingTorusTransfer_power_trace_sector_decomposition w K n

end Coelestis.CriticalPhenomena
