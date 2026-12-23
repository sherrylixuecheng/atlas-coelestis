import Coelestis.SoftMatter.SquareSAWGrowth

/-! Square-lattice self-avoiding walks at short lengths and the growth estimate at length two. -/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW

namespace Coelestis.SoftMatter

-- One step along each positive axis gives a two-step self-avoiding walk.
example : IsSAW (mkWalk 1 3) := by
  rw [isSAW_two_iff, mkWalk_zero, mkWalk_one]
  decide

example : sawCount 0 = 1 := sawCount_zero

example : sawCount 1 = 4 := sawCount_one

example : sawCount 2 = 12 := sawCount_two

-- Submultiplicativity at `m = 1, n = 2`: `sawCount 3 ≤ 4 · 12 = 48`.
example : sawCount 3 ≤ 48 := by
  have h := square_saw_count_submultiplicative 1 2
  rw [sawCount_one, sawCount_two] at h
  simpa using h

-- Directed-walk lower bound at `n = 2` is consistent with the exact count: `4 ≤ 12`.
example : 2 ^ 2 ≤ sawCount 2 ∧ sawCount 2 = 12 :=
  ⟨square_saw_count_two_pow_le 2, sawCount_two⟩

-- The growth theorem bounds the squared connective constant by the exact two-step count.
example : ∃ μ : ℝ, 2 ≤ μ ∧ μ ^ 2 ≤ 12 := by
  obtain ⟨μ, hlower, _, _, hpower⟩ := square_saw_connective_constant
  refine ⟨μ, hlower, ?_⟩
  have h := hpower 2 (by decide)
  simpa only [sawCount_two, Nat.cast_ofNat] using h

end Coelestis.SoftMatter
