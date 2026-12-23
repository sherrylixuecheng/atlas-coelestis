import Coelestis.CondensedMatter.LSMHigherSpinExchange

/-!
# CD-09 · Tests for the higher-spin ladder transfer and opposite-twist cost

* Phase check: a single ladder transfer between two spin-3/2 sites shifts the twist
  exponent by one.
* Non-vacuity of `lsm_higher_spin_opposite_twist_cost`: a two-site spin-1/2 ring with a
  genuine nearest-neighbour transfer on each bond (a raised site lowers and its right
  neighbour rises), hopping weight `-1`, bound `B = 1`, and a normalized basis state.
* Known answers: the twist exponent of `(0, 2)` is `2`; the weighted hop of a single
  self-transfer of a normalized basis state with weight `2` equals `2`.
-/

set_option autoImplicit false

namespace CoelestisTest.CondensedMatter
open Coelestis.CondensedMatter

example :
    (-1 : ℂ) ^ lsmSpinTwistExponent (n := 1) (q := 3) ![0, 2] =
    (-1 : ℂ) * (-1 : ℂ) ^ lsmSpinTwistExponent (n := 1) (q := 3) ![1, 1] := by
  apply lsm_ladder_transfer_twist_phase (-1) (by norm_num) (0 : Fin 2) (1 : Fin 2)
  · decide
  · exact Or.inl rfl
  · decide
  · decide
  · intro k h₀ h₁
    fin_cases k <;> contradiction

example : lsmSpinTwistExponent (n := 1) (q := 3) ![0, 2] = 2 := by
  decide

/-- The right neighbour on the two-site ring. -/
private def nextSite : Fin (1 + 1) → Fin (1 + 1) := ![1, 0]

private theorem nextSite_ne : ∀ i, i ≠ nextSite i := by decide

private theorem nextSite_adjacent :
    ∀ i, (nextSite i).val = i.val + 1 ∨ (i.val = 1 ∧ (nextSite i).val = 0) := by decide

/-- Sources of the transfer across bond `i`: site `i` raised, its neighbour lowered. -/
private def hopSources (i : Fin (1 + 1)) : Finset (LSMHigherSpinConfig 1 1) :=
  Finset.univ.filter fun σ => σ i = 1 ∧ σ (nextSite i) = 0

/-- Move one occupation unit from site `i` to its right neighbour. -/
private def hopTarget (i : Fin (1 + 1)) (σ : LSMHigherSpinConfig 1 1) :
    LSMHigherSpinConfig 1 1 :=
  fun k => if k = i then 0 else if k = nextSite i then 1 else σ k

private theorem hop_transfer : ∀ i σ, σ ∈ hopSources i →
    ((hopTarget i σ) i).val + 1 = (σ i).val ∧
      (σ (nextSite i)).val + 1 = ((hopTarget i σ) (nextSite i)).val ∧
      ∀ k, k ≠ i → k ≠ nextSite i → hopTarget i σ k = σ k := by
  intro i σ hσ
  simp only [hopSources, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  have hne : nextSite i ≠ i := fun h => nextSite_ne i h.symm
  refine ⟨?_, ?_, fun k hk hjk => ?_⟩
  · simp [hopTarget, hσ.1]
  · simp [hopTarget, hσ.2, hne]
  · simp [hopTarget, hk, hjk]

/-- A normalized basis state: site 0 raised, site 1 lowered. -/
private noncomputable def basisState (σ : LSMHigherSpinConfig 1 1) : ℂ := if σ = ![1, 0] then 1 else 0

private theorem basisState_normalized : (∑ σ, ‖basisState σ‖ ^ 2) = 1 := by
  rw [Finset.sum_eq_single_of_mem (![1, 0] : LSMHigherSpinConfig 1 1) (Finset.mem_univ _)
    (fun b _ hb => by simp [basisState, hb])]
  simp [basisState]

/-- Non-vacuity: every hypothesis of the opposite-twist cost bound holds on a nontrivial
transfer model. -/
example :=
  lsm_higher_spin_opposite_twist_cost basisState basisState_normalized (fun _ => 0)
    hopSources hopTarget (fun _ _ => -1) 1 zero_le_one nextSite nextSite_ne nextSite_adjacent
    hop_transfer (fun _ _ _ => by norm_num)

/-- Known answer: a single self-transfer of a normalized basis state with weight 2. -/
example :
    lsmWeightedLadderHop ({![1, 0]} : Finset (LSMHigherSpinConfig 1 1)) id (fun _ => 2)
      basisState = 2 := by
  simp [lsmWeightedLadderHop, basisState]

end CoelestisTest.CondensedMatter
