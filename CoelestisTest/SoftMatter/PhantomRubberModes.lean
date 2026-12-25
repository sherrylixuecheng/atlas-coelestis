import Coelestis.SoftMatter.PhantomRubberModes

/-!
Tests for the fixed-density limit of phantom-network mode elasticity (PS-12).

The family is a ring of `n + 1` four-functional junctions: strand `inl k` joins
junction `k` to `k + 1` (cyclically) and strand `inr k` is a loop at junction `k`.
It has `n + 1` junctions and `2(n + 1)` strands, so `f |J| = 2 |E|` with `f = 4`.
-/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter.PhantomRubberModesTest

open Coelestis.SoftMatter Filter Topology

/-- Strands of the looped ring with `n + 1` junctions. -/
abbrev Strand (n : ℕ) := Fin (n + 1) ⊕ Fin (n + 1)

def tail (n : ℕ) : Strand n → Fin (n + 1)
  | .inl k => k
  | .inr k => k

def head (n : ℕ) : Strand n → Fin (n + 1)
  | .inl k => k + 1
  | .inr k => k

lemma card_strand (n : ℕ) : (Fintype.card (Strand n) : ℝ) = 2 * ((n : ℝ) + 1) := by
  simp [Fintype.card_sum]
  ring

/-- The ring is connected: every junction is reached from `0` along ring strands. -/
lemma connected (n : ℕ) (j : Fin (n + 1)) :
    Relation.EqvGen (TubeStrandAdjacent (tail n) (head n)) 0 j := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => exact Relation.EqvGen.refl _
  | succ m ih =>
    refine Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ ⟨.inl ⟨m, by omega⟩, rfl, ?_⟩)
    ext
    simp [head, Fin.val_add, Nat.mod_eq_of_lt hm]

/-- Known answer: the network with three junctions and six strands has
`6 - 3 + 1 = 4` cycle modes (one ring cycle and three loops). -/
example : Module.finrank ℝ ((Strand 2 → ℝ) ⧸ (phantomJunctionDifference (tail 2) (head 2)).range) = 4 := by
  have h := phantomCycleModeCount (tail 2) (head 2) 0 (connected 2)
  simp [Fintype.card_sum] at h
  omega

/-- Witness of the fixed-density limit with `f = 4`, `θ = 1`, `ν = 1`: the modulus
per strand density tends to the phantom value `ν θ (1 - 2/f) = 1/2`. -/
example : Tendsto (fun n => (1 : ℝ) * (Module.finrank ℝ ((Strand n → ℝ) ⧸
      (phantomJunctionDifference (tail n) (head n)).range) : ℝ) /
        ((Fintype.card (Strand n) : ℝ) / 1)) atTop (𝓝 (1 * 1 * (1 - 2 / 4))) := by
  refine phantomShearModulus_atTop (J := fun n => Fin (n + 1)) (E := Strand) tail head
    (fun _ => 0) connected 4 1 1 (by norm_num) (by norm_num) (fun n => ?_) (fun n => ?_) ?_
  · rw [card_strand]
    positivity
  · rw [card_strand]
    simp
    ring
  · simp only [card_strand]
    exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop
      two_pos

end CoelestisTest.SoftMatter.PhantomRubberModesTest
