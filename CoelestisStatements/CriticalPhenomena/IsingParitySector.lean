import CoelestisStatements.CriticalPhenomena.IsingTorusTransfer
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena
open CondensedMatter (IsingModel)
open Matrix
open scoped Matrix
def isingRowFlip {w : ℕ} (a : Fin (w + 1) → Bool) : Fin (w + 1) → Bool := fun x => !(a x)
theorem isingTorusTransfer_flip_rows (w : ℕ) (K : ℝ)
    (a b : Fin (w + 1) → Bool) :
    isingTorusTransfer w K (isingRowFlip a) (isingRowFlip b) =
      isingTorusTransfer w K a b := by sorry
theorem isingTorusTransfer_flip_commutes (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    isingTorusTransfer w K *ᵥ (fun a => f (isingRowFlip a)) =
      (fun a => (isingTorusTransfer w K *ᵥ f) (isingRowFlip a)) := by sorry
theorem isingTorusTransfer_even_invariant (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ)
    (hEven : ∀ a, f (isingRowFlip a) = f a) :
    ∀ a, (isingTorusTransfer w K *ᵥ f) (isingRowFlip a) =
      (isingTorusTransfer w K *ᵥ f) a := by sorry
theorem isingTorusTransfer_odd_invariant (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ)
    (hOdd : ∀ a, f (isingRowFlip a) = -f a) :
    ∀ a, (isingTorusTransfer w K *ᵥ f) (isingRowFlip a) =
      -(isingTorusTransfer w K *ᵥ f) a := by sorry

noncomputable def isingEvenProjector {w : ℕ} (f : (Fin (w + 1) → Bool) → ℝ) :
    (Fin (w + 1) → Bool) → ℝ :=
  fun a => (f a + f (isingRowFlip a)) / 2

noncomputable def isingOddProjector {w : ℕ} (f : (Fin (w + 1) → Bool) → ℝ) :
    (Fin (w + 1) → Bool) → ℝ :=
  fun a => (f a - f (isingRowFlip a)) / 2

theorem isingEvenProjector_even (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, isingEvenProjector f (isingRowFlip a) = isingEvenProjector f a := by sorry

theorem isingOddProjector_odd (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, isingOddProjector f (isingRowFlip a) = -isingOddProjector f a := by sorry

theorem isingProjector_decomposition (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, isingEvenProjector f a + isingOddProjector f a = f a := by sorry

theorem isingEvenProjector_idempotent (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingEvenProjector (isingEvenProjector f) = isingEvenProjector f := by sorry

theorem isingOddProjector_idempotent (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingOddProjector (isingOddProjector f) = isingOddProjector f := by sorry

theorem isingEvenProjector_odd_part_zero (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingEvenProjector (isingOddProjector f) = 0 := by sorry

theorem isingOddProjector_even_part_zero (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingOddProjector (isingEvenProjector f) = 0 := by sorry

theorem isingTorusTransfer_preserves_even_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) (isingRowFlip a) =
      (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) a := by sorry

theorem isingTorusTransfer_preserves_odd_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ (isingOddProjector f)) (isingRowFlip a) =
      -(isingTorusTransfer w K *ᵥ (isingOddProjector f)) a := by sorry

theorem isingTorusTransfer_projector_decomposition (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ f) a =
      (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) a +
        (isingTorusTransfer w K *ᵥ (isingOddProjector f)) a := by sorry

theorem isingTorusTransfer_commutes_even_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) a =
      isingEvenProjector (isingTorusTransfer w K *ᵥ f) a := by sorry

theorem isingTorusTransfer_commutes_odd_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ (isingOddProjector f)) a =
      isingOddProjector (isingTorusTransfer w K *ᵥ f) a := by sorry

theorem isingTorusTransfer_power_commutes_even_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ) :
    ∀ a, ((isingTorusTransfer w K) ^ n *ᵥ (isingEvenProjector f)) a =
      isingEvenProjector ((isingTorusTransfer w K) ^ n *ᵥ f) a := by sorry

theorem isingTorusTransfer_power_commutes_odd_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ) :
    ∀ a, ((isingTorusTransfer w K) ^ n *ᵥ (isingOddProjector f)) a =
      isingOddProjector ((isingTorusTransfer w K) ^ n *ᵥ f) a := by sorry

theorem isingTorusTransfer_power_projector_decomposition (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ) :
    ∀ a, ((isingTorusTransfer w K) ^ n *ᵥ f) a =
      ((isingTorusTransfer w K) ^ n *ᵥ (isingEvenProjector f)) a +
        ((isingTorusTransfer w K) ^ n *ᵥ (isingOddProjector f)) a := by sorry

theorem isingTorusTransfer_power_trace_sector_decomposition
    (w : ℕ) (K : ℝ) (n : ℕ) :
    Matrix.trace ((isingTorusTransfer w K) ^ n) =
      ∑ a, ((isingTorusTransfer w K) ^ n *ᵥ
        (isingEvenProjector (fun b => if b = a then 1 else 0))) a +
      ∑ a, ((isingTorusTransfer w K) ^ n *ᵥ
        (isingOddProjector (fun b => if b = a then 1 else 0))) a := by
  sorry

end Coelestis.CriticalPhenomena
