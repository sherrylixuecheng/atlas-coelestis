import CoelestisStatements.CondensedMatter.LSMHigherSpinHalfFilling

/-! The two-site spin-3/2 example tests a nonzero asymmetric occupation
and its complementary occupation under reversal. -/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

private def exampleConfig : LSMHigherSpinConfig 1 3 := ![1, 3]

private def basisState (σ : LSMHigherSpinConfig 1 3) : ℂ :=
  if σ = exampleConfig then 1 else 0

example : lsmSpinOccupation exampleConfig = 4 ∧
    lsmSpinOccupation (lsmHigherSpinReverse exampleConfig) = 2 := by
  constructor
  · unfold lsmSpinOccupation
    rw [Fin.sum_univ_two]
    decide
  · unfold lsmSpinOccupation
    rw [Fin.sum_univ_two]
    decide

example : (∑ σ, ‖basisState σ‖ ^ 2) = 1 ∧
    lsmHigherSpinRingEnergy 1 (fun σ => basisState (lsmHigherSpinReverse σ)) =
      lsmHigherSpinRingEnergy 1 basisState ∧
    lsmHigherSpinRingEnergy 1 (fun σ => basisState (lsmSpinShift σ)) =
      lsmHigherSpinRingEnergy 1 basisState := by
  refine ⟨?_, lsm_higher_spin_reversal_energy (by decide) 1 basisState,
    lsm_higher_spin_translation_energy 1 basisState⟩
  rw [Finset.sum_eq_single exampleConfig]
  · simp [basisState]
  · intro σ _ hσ
    simp [basisState, hσ]
  · simp

-- A one-dimensional occupation space gives an explicit simple ground ray.
-- The half-filling selection itself requires no odd-spin hypothesis.
example : let ψ : LSMHigherSpinConfig 1 0 → ℂ := fun _ => 1
    (∀ σ, ψ σ ≠ 0 → 2 * lsmSpinOccupation σ = 0 * (1 + 1)) ∧
    (∀ σ, ‖ψ (lsmSpinShift σ)‖ = ‖ψ σ‖) := by
  dsimp only
  let σ₀ : LSMHigherSpinConfig 1 0 := fun _ => 0
  have hEnergy (v : LSMHigherSpinConfig 1 0 → ℂ) : lsmHigherSpinRingEnergy 0 v = 0 := by
    simp [lsmHigherSpinRingEnergy, lsmWeightedLadderHop, lsmHeisenbergLadderWeight]
  refine lsm_higher_spin_simple_ground_half_filling (by decide) 0 (fun _ => 1) ?_ ?_ ?_
  · have hCard : Fintype.card (LSMHigherSpinConfig 1 0) = 1 := by simp [LSMHigherSpinConfig]
    simp [hCard]
  · intro χ
    simp [hEnergy]
  · intro χ _
    refine ⟨χ σ₀, ?_⟩
    funext σ
    have hEq : σ = σ₀ := by
      funext i
      apply Fin.ext
      have h := (σ i).isLt
      change (σ i).val = 0
      omega
    rw [hEq]
    simp

end Coelestis.CondensedMatter
