import Coelestis.QuantumFieldTheory.GoldstoneSoftExcitations

open Coelestis.QuantumFieldTheory

-- A single visible state saturates the gap estimate.
example (δ : ℝ) (hδ : 0 < δ) :
    δ * ‖∑ _ : Unit, (1 : ℂ) * 1‖ ^ 2 ≤
      (∑ _ : Unit, δ * ‖(1 : ℂ)‖ ^ 2) * ∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2 :=
  goldstone_joint_gap_bound (fun _ : Unit => δ) (fun _ => 1) (fun _ => 1)
    hδ (fun _ => hδ.le) (fun _ _ => le_rfl)

/-- Three levels with energies `(1, 2, 4)`, charge overlaps `q = (1, 1, 0)`, field overlaps
`a = (1, 2, 5)` and gap `δ = 1`; the third level is invisible (`q = 0`).
Known answers: the pairing is `|1 + 2|² = 9` and the bound is `(1 + 2)·(1 + 4 + 25) = 90`. -/
example : (1 : ℝ) * ‖∑ i, (![1, 1, 0] : Fin 3 → ℂ) i * (![1, 2, 5] : Fin 3 → ℂ) i‖ ^ 2 ≤
    (∑ i, (![1, 2, 4] : Fin 3 → ℝ) i * ‖(![1, 1, 0] : Fin 3 → ℂ) i‖ ^ 2) *
      ∑ i, ‖(![1, 2, 5] : Fin 3 → ℂ) i‖ ^ 2 ∧
    ‖∑ i, (![1, 1, 0] : Fin 3 → ℂ) i * (![1, 2, 5] : Fin 3 → ℂ) i‖ ^ 2 = 9 ∧
    (∑ i, (![1, 2, 4] : Fin 3 → ℝ) i * ‖(![1, 1, 0] : Fin 3 → ℂ) i‖ ^ 2) *
      ∑ i, ‖(![1, 2, 5] : Fin 3 → ℂ) i‖ ^ 2 = 90 := by
  refine ⟨goldstone_joint_gap_bound _ _ _ one_pos (fun i => by fin_cases i <;> norm_num)
    (fun i h => by fin_cases i <;> simp at h ⊢ <;> norm_num), ?_⟩
  simp [Fin.sum_univ_three]
  norm_num
