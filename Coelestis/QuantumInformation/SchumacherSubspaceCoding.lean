import Mathlib

/-!
# QI-29 · Subspace compression with a replacement symbol

Decompose the source basis into retained and discarded indices.
The encoder preserves the entire retained block coherently and replaces
each discarded basis state by one fixed retained symbol, using a Kraus
operator per discarded index. The decoder includes the retained block
back into the source. We verify trace-preserving Kraus completeness
and lower bound the entanglement-fidelity Kraus expression by the
square of the source weight retained. The asymptotic rate and converse
for arbitrary channels are separate.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

open Matrix
open scoped BigOperators

variable {κ η : Type*} [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]

/-- The success Kraus operator keeps all retained basis coordinates coherently. -/
def schumacherKeep : Matrix κ (κ ⊕ η) ℂ :=
  fun k i => if i = Sum.inl k then 1 else 0

/-- A discarded basis state is replaced by the designated retained symbol. -/
def schumacherDrop (k₀ : κ) (j : η) : Matrix κ (κ ⊕ η) ℂ :=
  fun k i => if k = k₀ ∧ i = Sum.inr j then 1 else 0

/-- Retained spectral block, represented as an orthogonal projection. -/
def schumacherProjection : Matrix (κ ⊕ η) (κ ⊕ η) ℂ :=
  Matrix.diagonal fun i => Sum.elim (fun _ : κ => 1) (fun _ : η => 0) i

/-- The retained block operation is the expected projection after decoding. -/
theorem schumacher_keep_projection :
    (schumacherKeep (κ := κ) (η := η))ᴴ * schumacherKeep = schumacherProjection := by
  classical
  ext i j
  change (∑ k : κ, star (schumacherKeep k i) * schumacherKeep k j) =
    schumacherProjection i j
  cases i with
  | inr i =>
    cases j <;> simp [schumacherKeep, schumacherProjection, Matrix.diagonal_apply]
  | inl i =>
    cases j with
    | inr j =>
      simp [schumacherKeep, schumacherProjection, Matrix.diagonal_apply]
    | inl j =>
      by_cases hij : i = j
      · subst j
        calc
          _ = ∑ k : κ, (if k = i then 1 else 0 : ℂ) := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases hk : k = i
            · subst k
              simp [schumacherKeep]
            · simp [schumacherKeep, hk, Ne.symm hk]
          _ = _ := by simp [schumacherProjection, Matrix.diagonal_apply]
      · rw [show schumacherProjection (Sum.inl i) (Sum.inl j) = 0 by
          simp [schumacherProjection, Matrix.diagonal_apply, hij]]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k = i
        · subst k
          simp [schumacherKeep, Ne.symm hij]
        · simp [schumacherKeep, Ne.symm hk]

/-- The embedding decoder and the compression encoder satisfy Kraus completeness. -/
theorem schumacher_kraus_complete (k₀ : κ) :
    (schumacherKeep (κ := κ) (η := η))ᴴ * schumacherKeep +
      (∑ j : η, (schumacherDrop k₀ j)ᴴ * schumacherDrop k₀ j) = 1 ∧
      schumacherKeep (κ := κ) (η := η) * (schumacherKeep (κ := κ) (η := η))ᴴ = 1 := by
  classical
  have hDrop (l : η) (i j : κ ⊕ η) :
      ((schumacherDrop k₀ l)ᴴ * schumacherDrop k₀ l) i j =
        if i = Sum.inr l ∧ j = Sum.inr l then 1 else 0 := by
    change (∑ k : κ, star (schumacherDrop k₀ l k i) * schumacherDrop k₀ l k j) =
      if i = Sum.inr l ∧ j = Sum.inr l then 1 else 0
    by_cases hi : i = Sum.inr l
    · by_cases hj : j = Sum.inr l
      · rw [if_pos ⟨hi, hj⟩]
        calc
          _ = ∑ k : κ, (if k = k₀ then 1 else 0 : ℂ) := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases hk : k = k₀ <;> simp [schumacherDrop, hk, hi, hj]
          _ = 1 := by simp
      · simp [schumacherDrop, hj]
    · simp [schumacherDrop, hi]
  constructor
  · rw [schumacher_keep_projection]
    ext i j
    simp only [Matrix.add_apply, Matrix.sum_apply, hDrop]
    cases i with
    | inl i =>
      cases j <;> simp [schumacherProjection, Matrix.diagonal_apply, Matrix.one_apply]
    | inr i =>
      cases j with
      | inl j => simp [schumacherProjection, Matrix.diagonal_apply, Matrix.one_apply]
      | inr j =>
        by_cases hij : i = j
        · subst j
          simp [schumacherProjection, Matrix.diagonal_apply, Matrix.one_apply, eq_comm]
        · have hNo (k : η) : ¬ (i = k ∧ j = k) := fun hk => hij (hk.1.trans hk.2.symm)
          simp [schumacherProjection, Matrix.diagonal_apply, Matrix.one_apply, hNo, hij]
  · ext k l
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [schumacherKeep, Matrix.conjTranspose_apply, Sum.inr_ne_inl, if_false,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
    by_cases hkl : k = l
    · subst l
      calc
        _ = ∑ i : κ, (if i = k then 1 else 0 : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i = k <;> simp [hi]
        _ = _ := by simp [Matrix.one_apply]
    · rw [Matrix.one_apply, if_neg hkl]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = k
      · subst i
        simp [hkl]
      · simp [hi]

/-- Contribution of the success branch gives the compression fidelity bound. -/
theorem schumacher_entanglement_fidelity_lower (k₀ : κ) (ρ : Matrix (κ ⊕ η) (κ ⊕ η) ℂ) :
    ‖∑ k : κ, ρ (Sum.inl k) (Sum.inl k)‖ ^ 2 ≤
      ‖Matrix.trace (ρ * ((schumacherKeep (κ := κ) (η := η))ᴴ * schumacherKeep))‖ ^ 2 +
        ∑ j : η, ‖Matrix.trace
          (ρ * ((schumacherKeep (κ := κ) (η := η))ᴴ * schumacherDrop k₀ j))‖ ^ 2 := by
  have hTrace : Matrix.trace (ρ * ((schumacherKeep (κ := κ) (η := η))ᴴ * schumacherKeep)) =
      ∑ k : κ, ρ (Sum.inl k) (Sum.inl k) := by
    rw [schumacher_keep_projection]
    simp [schumacherProjection, Matrix.trace, Matrix.mul_diagonal, Fintype.sum_sum_type]
  rw [hTrace]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)

end Coelestis.QuantumInformation
