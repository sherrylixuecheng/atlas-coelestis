import Coelestis.QuantumFieldTheory.GoldstoneSoftExcitations

open Coelestis.QuantumFieldTheory

-- A single visible state saturates the gap estimate.
example (δ : ℝ) (hδ : 0 < δ) :
    δ * ‖∑ _ : Unit, (1 : ℂ) * 1‖ ^ 2 ≤
      (∑ _ : Unit, δ * ‖(1 : ℂ)‖ ^ 2) * ∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2 :=
  goldstone_joint_gap_bound (fun _ : Unit => δ) (fun _ => 1) (fun _ => 1)
    hδ (fun _ => hδ.le) (fun _ _ => le_rfl)

example (δ : ℝ) : δ * ‖∑ _ : Unit, (1 : ℂ) * 1‖ ^ 2 = δ := by simp

-- The lower level is invisible. Only the upper level has a gap of two.
example : ∀ i : Bool, (1 : ℂ) * (if i then 1 else 0) ≠ 0 →
    (2 : ℝ) ≤ (if i then 2 else 1) := by
  intro i
  cases i <;> simp
