import Conjectures.SquareLatticeSAW

/-!
# A strict square-lattice connective-constant bound (PS-04)

For nearest-neighbour self-avoiding walks on the integer square lattice, encode the
first step and subsequent relative turns. Three consecutive quarter turns in the
same direction close a unit square, so each disjoint block of three turns has
at most 25 possibilities. This yields a finite count bound and a strict upper
bound on the connective constant. The exponent and amplitude in the scaling
conjecture remain open.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

def turnLeft : Fin 4 → Fin 4
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0

/-- Turn codes 0, 1, 2 stand for straight, left, and right. -/
def turnStep (d : Fin 4) (t : Fin 3) : Fin 4 :=
  if t = 0 then d else if t = 1 then turnLeft d else flipStep (turnLeft d)

def turnCode (d e : Fin 4) : Fin 3 :=
  if e = d then 0 else if e = turnLeft d then 1 else 2

def turnAt {n : ℕ} (walk : Fin (n + 1) → Fin 4) (j : Fin n) : Fin 3 :=
  turnCode (walk j.castSucc) (walk j.succ)

theorem turnAt_decode {n : ℕ} {walk : Fin (n + 1) → Fin 4}
    (hwalk : IsSAW walk) (j : Fin n) :
    turnStep (walk j.castSucc) (turnAt walk j) = walk j.succ := by
  sorry

/-- The forbidden square can start at any step, including across block boundaries. -/
theorem square_saw_no_three_equal_turns {n : ℕ} {walk : Fin (n + 1) → Fin 4}
    (hwalk : IsSAW walk) (j : ℕ) (hj : j + 2 < n) (t : Fin 3) (ht : t = 1 ∨ t = 2) :
    ¬ (turnAt walk ⟨j, by omega⟩ = t ∧ turnAt walk ⟨j + 1, by omega⟩ = t ∧
       turnAt walk ⟨j + 2, hj⟩ = t) := by
  sorry

/-- Each block of three relative turns has at most 25 possibilities. -/
theorem square_saw_count_le_four_mul_twenty_five_pow (k : ℕ) :
    sawCount (3 * k + 1) ≤ 4 * 25 ^ k := by
  sorry

/-- The connective constant cubed is at most 25, hence the constant is below 3. -/
theorem square_saw_connective_constant_lt_three :
    ∃ μ : ℝ, 2 ≤ μ ∧ μ ^ 3 ≤ 25 ∧ μ < 3 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  sorry

end Coelestis.SoftMatter
