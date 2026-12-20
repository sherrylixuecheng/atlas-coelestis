import Coelestis.CriticalPhenomena.IsingTorusTransfer

/-!
# CP-05 · Global spin-flip parity of the finite row transfer

The zero-field row transfer is invariant under simultaneous complementation of
both rows.  This is the first finite-width parity-sector interface used by the
Jordan–Wigner/Kaufman diagonalization: the transfer commutes with the global
spin-flip involution, so its finite row space splits into even and odd sectors.
The free-fermion diagonalization inside those sectors remains separate.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)
open scoped Matrix

/-- Complement all spins in a row. -/
def isingRowFlip {w : ℕ} (a : Fin (w + 1) → Bool) : Fin (w + 1) → Bool :=
  fun x => !(a x)

/-- Global spin flip is an involution on the finite row configuration space. -/
theorem isingRowFlip_involutive {w : ℕ} (a : Fin (w + 1) → Bool) :
    isingRowFlip (isingRowFlip a) = a := by
  funext x
  simp [isingRowFlip]

private theorem ising_spin_flip (b : Bool) : IsingModel.spin (!b) = -IsingModel.spin b := by
  cases b <;> rfl

/-- Simultaneous global spin flip leaves every zero-field transfer entry invariant. -/
theorem isingTorusTransfer_flip_rows (w : ℕ) (K : ℝ)
    (a b : Fin (w + 1) → Bool) :
    isingTorusTransfer w K (isingRowFlip a) (isingRowFlip b) =
      isingTorusTransfer w K a b := by
  unfold isingTorusTransfer isingRowFlip
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  simp only [ising_spin_flip]
  ring

theorem isingTorusTransfer_flip_commutes (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    isingTorusTransfer w K *ᵥ (fun a => f (isingRowFlip a)) =
      (fun a => (isingTorusTransfer w K *ᵥ f) (isingRowFlip a)) := by
  funext a
  simp only [Matrix.mulVec, dotProduct]
  classical
  calc
    ∑ b, isingTorusTransfer w K a b * f (isingRowFlip b) =
        ∑ b, isingTorusTransfer w K a (isingRowFlip b) * f b := by
      apply Finset.sum_bij (fun b _ => isingRowFlip b)
      · intro b hb
        simp
      · intro b₁ h₁ b₂ h₂ hEq
        have := congrArg isingRowFlip hEq
        simpa [isingRowFlip_involutive] using this
      · intro b hb
        refine ⟨isingRowFlip b, by simp, ?_⟩
        simp [isingRowFlip_involutive]
      · intro b hb
        simp [isingRowFlip_involutive]
    _ = ∑ b, isingTorusTransfer w K (isingRowFlip a) b * f b := by
      apply Finset.sum_congr rfl
      intro b hb
      have h := isingTorusTransfer_flip_rows w K (isingRowFlip a) b
      simp [isingRowFlip_involutive] at h
      rw [h]

/-! The commutation identity gives the invariant parity sectors directly. -/

/-- The zero-field transfer preserves the even global-spin-flip subspace.

This is the finite-row sector statement used before the Kaufman/Jordan--Wigner
block diagonalization.  An even vector is a function fixed by composition with
the row-flip involution, and its transfer image is fixed by the same involution.
-/
theorem isingTorusTransfer_even_invariant (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ)
    (hEven : ∀ a, f (isingRowFlip a) = f a) :
    ∀ a, (isingTorusTransfer w K *ᵥ f) (isingRowFlip a) =
      (isingTorusTransfer w K *ᵥ f) a := by
  intro a
  have hcomm := isingTorusTransfer_flip_commutes w K f
  have hfixed : (fun b => f (isingRowFlip b)) = f := by
    funext b
    exact hEven b
  have hpoint := congrFun hcomm a
  rw [hfixed] at hpoint
  exact hpoint.symm

/-- The zero-field transfer also preserves the odd global-spin-flip subspace. -/
theorem isingTorusTransfer_odd_invariant (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ)
    (hOdd : ∀ a, f (isingRowFlip a) = -f a) :
    ∀ a, (isingTorusTransfer w K *ᵥ f) (isingRowFlip a) =
      -(isingTorusTransfer w K *ᵥ f) a := by
  intro a
  have hcomm := isingTorusTransfer_flip_commutes w K f
  have hpoint := congrFun hcomm a
  have hneg : (fun b => f (isingRowFlip b)) = (fun b => -f b) := by
    funext b
    exact hOdd b
  rw [hneg] at hpoint
  simpa [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using hpoint.symm

/-! The two elementary projectors onto the Kaufman parity sectors. -/

/-- Even part of a row observable under global spin flip. -/
noncomputable def isingEvenProjector {w : ℕ} (f : (Fin (w + 1) → Bool) → ℝ) :
    (Fin (w + 1) → Bool) → ℝ :=
  fun a => (f a + f (isingRowFlip a)) / 2

/-- Odd part of a row observable under global spin flip. -/
noncomputable def isingOddProjector {w : ℕ} (f : (Fin (w + 1) → Bool) → ℝ) :
    (Fin (w + 1) → Bool) → ℝ :=
  fun a => (f a - f (isingRowFlip a)) / 2

theorem isingEvenProjector_even (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, isingEvenProjector f (isingRowFlip a) = isingEvenProjector f a := by
  intro a
  simp [isingEvenProjector, isingRowFlip_involutive]
  ring

theorem isingOddProjector_odd (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, isingOddProjector f (isingRowFlip a) = -isingOddProjector f a := by
  intro a
  simp [isingOddProjector, isingRowFlip_involutive]
  ring

theorem isingProjector_decomposition (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, isingEvenProjector f a + isingOddProjector f a = f a := by
  intro a
  simp [isingEvenProjector, isingOddProjector]
  ring

/-! The projectors are genuine complementary idempotents, so the two invariant
blocks are a direct-sum decomposition rather than merely two parity-labelled
observables. -/

theorem isingEvenProjector_idempotent (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingEvenProjector (isingEvenProjector f) = isingEvenProjector f := by
  funext a
  simp [isingEvenProjector, isingRowFlip_involutive]
  ring

theorem isingOddProjector_idempotent (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingOddProjector (isingOddProjector f) = isingOddProjector f := by
  funext a
  simp [isingOddProjector, isingRowFlip_involutive]
  ring

theorem isingEvenProjector_odd_part_zero (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingEvenProjector (isingOddProjector f) = 0 := by
  funext a
  simp [isingEvenProjector, isingOddProjector, isingRowFlip_involutive]
  ring

theorem isingOddProjector_even_part_zero (w : ℕ) (f : (Fin (w + 1) → Bool) → ℝ) :
    isingOddProjector (isingEvenProjector f) = 0 := by
  funext a
  simp [isingEvenProjector, isingOddProjector, isingRowFlip_involutive]
  ring

theorem isingTorusTransfer_preserves_even_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) (isingRowFlip a) =
      (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) a := by
  exact isingTorusTransfer_even_invariant w K (isingEvenProjector f)
    (isingEvenProjector_even w f)

theorem isingTorusTransfer_preserves_odd_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ (isingOddProjector f)) (isingRowFlip a) =
      -(isingTorusTransfer w K *ᵥ (isingOddProjector f)) a := by
  exact isingTorusTransfer_odd_invariant w K (isingOddProjector f)
    (isingOddProjector_odd w f)

theorem isingTorusTransfer_projector_decomposition (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ f) a =
      (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) a +
        (isingTorusTransfer w K *ᵥ (isingOddProjector f)) a := by
  intro a
  simp only [Matrix.mulVec, dotProduct]
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  simp [isingEvenProjector, isingOddProjector]
  ring

theorem isingTorusTransfer_commutes_even_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ (isingEvenProjector f)) a =
      isingEvenProjector (isingTorusTransfer w K *ᵥ f) a := by
  intro a
  have hflip := congrFun (isingTorusTransfer_flip_commutes w K f) a
  have hEven : isingEvenProjector f =
      (1 / 2 : ℝ) • (f + fun b => f (isingRowFlip b)) := by
    funext b
    change (f b + f (isingRowFlip b)) / 2 =
      (1 / 2 : ℝ) * (f b + f (isingRowFlip b))
    ring
  rw [hEven, Matrix.mulVec_smul, Matrix.mulVec_add]
  simp only [isingEvenProjector]
  rw [← hflip]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem isingTorusTransfer_commutes_odd_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) :
    ∀ a, (isingTorusTransfer w K *ᵥ (isingOddProjector f)) a =
      isingOddProjector (isingTorusTransfer w K *ᵥ f) a := by
  intro a
  have hflip := congrFun (isingTorusTransfer_flip_commutes w K f) a
  have hOdd : isingOddProjector f =
      (1 / 2 : ℝ) • (f - fun b => f (isingRowFlip b)) := by
    funext b
    change (f b - f (isingRowFlip b)) / 2 =
      (1 / 2 : ℝ) * (f b - f (isingRowFlip b))
    ring
  rw [hOdd, Matrix.mulVec_smul, Matrix.mulVec_sub]
  simp only [isingOddProjector]
  rw [← hflip]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem isingTorusTransfer_power_commutes_even_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ) :
    ∀ a, ((isingTorusTransfer w K) ^ n *ᵥ (isingEvenProjector f)) a =
      isingEvenProjector ((isingTorusTransfer w K) ^ n *ᵥ f) a := by
  induction n generalizing f with
  | zero =>
      intro a
      simp
  | succ n ih =>
      have hT : isingTorusTransfer w K *ᵥ (isingEvenProjector f) =
          isingEvenProjector (isingTorusTransfer w K *ᵥ f) := by
        funext a
        exact isingTorusTransfer_commutes_even_projector w K f a
      intro a
      rw [pow_succ, ← Matrix.mulVec_mulVec, hT]
      have hI : ((isingTorusTransfer w K) ^ n *ᵥ
          isingEvenProjector (isingTorusTransfer w K *ᵥ f)) =
          isingEvenProjector ((isingTorusTransfer w K) ^ n *ᵥ
            (isingTorusTransfer w K *ᵥ f)) := by
        funext b
        exact ih (show (Fin (w + 1) → Bool) → ℝ from
          isingTorusTransfer w K *ᵥ f) b
      rw [hI]
      rw [← Matrix.mulVec_mulVec]

theorem isingTorusTransfer_power_commutes_odd_projector (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ) :
    ∀ a, ((isingTorusTransfer w K) ^ n *ᵥ (isingOddProjector f)) a =
      isingOddProjector ((isingTorusTransfer w K) ^ n *ᵥ f) a := by
  induction n generalizing f with
  | zero =>
      intro a
      simp
  | succ n ih =>
      have hT : isingTorusTransfer w K *ᵥ (isingOddProjector f) =
          isingOddProjector (isingTorusTransfer w K *ᵥ f) := by
        funext a
        exact isingTorusTransfer_commutes_odd_projector w K f a
      intro a
      rw [pow_succ, ← Matrix.mulVec_mulVec, hT]
      have hI : ((isingTorusTransfer w K) ^ n *ᵥ
          isingOddProjector (isingTorusTransfer w K *ᵥ f)) =
          isingOddProjector ((isingTorusTransfer w K) ^ n *ᵥ
            (isingTorusTransfer w K *ᵥ f)) := by
        funext b
        exact ih (show (Fin (w + 1) → Bool) → ℝ from
          isingTorusTransfer w K *ᵥ f) b
      rw [hI]
      rw [← Matrix.mulVec_mulVec]

theorem isingTorusTransfer_power_projector_decomposition (w : ℕ) (K : ℝ)
    (f : (Fin (w + 1) → Bool) → ℝ) (n : ℕ) :
    ∀ a, ((isingTorusTransfer w K) ^ n *ᵥ f) a =
      ((isingTorusTransfer w K) ^ n *ᵥ (isingEvenProjector f)) a +
        ((isingTorusTransfer w K) ^ n *ᵥ (isingOddProjector f)) a := by
  have hdecomp : f = isingEvenProjector f + isingOddProjector f := by
    funext b
    exact (isingProjector_decomposition w f b).symm
  intro a
  calc
    ((isingTorusTransfer w K) ^ n *ᵥ f) a =
        ((isingTorusTransfer w K) ^ n *ᵥ
          (isingEvenProjector f + isingOddProjector f)) a := by
      exact congrArg (fun g => ((isingTorusTransfer w K) ^ n *ᵥ g) a) hdecomp
    _ = ((isingTorusTransfer w K) ^ n *ᵥ (isingEvenProjector f)) a +
        ((isingTorusTransfer w K) ^ n *ᵥ (isingOddProjector f)) a := by
      change ((isingTorusTransfer w K) ^ n *ᵥ
        (isingEvenProjector f + isingOddProjector f)) a = _
      rw [Matrix.mulVec_add]
      rfl

/-- The finite transfer trace splits into the diagonal contributions of the
Kaufman even and odd projectors at every height. -/
theorem isingTorusTransfer_power_trace_sector_decomposition
    (w : ℕ) (K : ℝ) (n : ℕ) :
    Matrix.trace ((isingTorusTransfer w K) ^ n) =
      ∑ a, ((isingTorusTransfer w K) ^ n *ᵥ
        (isingEvenProjector (fun b => if b = a then 1 else 0))) a +
      ∑ a, ((isingTorusTransfer w K) ^ n *ᵥ
        (isingOddProjector (fun b => if b = a then 1 else 0))) a := by
  classical
  calc
    Matrix.trace ((isingTorusTransfer w K) ^ n) =
        ∑ a, ((isingTorusTransfer w K) ^ n) a a := by
      simp [Matrix.trace, Matrix.diag]
    _ = ∑ a, (((isingTorusTransfer w K) ^ n *ᵥ
        (isingEvenProjector (fun b => if b = a then 1 else 0))) a +
        ((isingTorusTransfer w K) ^ n *ᵥ
        (isingOddProjector (fun b => if b = a then 1 else 0))) a) := by
      apply Finset.sum_congr rfl
      intro a ha
      have h := isingTorusTransfer_power_projector_decomposition w K
        (fun b => if b = a then 1 else 0) n a
      simpa [Matrix.mulVec, dotProduct] using h
    _ = _ := by rw [Finset.sum_add_distrib]

end Coelestis.CriticalPhenomena
