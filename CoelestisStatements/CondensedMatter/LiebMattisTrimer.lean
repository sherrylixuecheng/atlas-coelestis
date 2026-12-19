import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# CD-53 · Equal-exchange antiferromagnetic spin-half trimer

In units with ℏ = 1, take the open chain of three spin-half sites with
equal, positive nearest-neighbor exchange. Use real amplitudes, ordered
as the two polarized states followed by the three one-down and the
three one-up states, with the minority spin at site 3, 2, 1 respectively.
Completing squares in both three-dimensional magnetization sectors gives
ground energy −J. The ground vectors have total spin 1/2, in agreement
with the sublattice spins 1 and 1/2. The proof treats this open trimer only.
-/

namespace Coelestis.CondensedMatter

/-- Squared norm in the ordered spin basis. -/
def trimerNormSq (v : Fin 8 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2

/-- Exchange energy for two equal bonds, J(S₁·S₂ + S₂·S₃). In each
minority-spin block the off-diagonals on the path are J/2, and the
middle diagonal is −J/2. -/
noncomputable def trimerExchangeEnergy (J : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  J / 2 * (v 0 ^ 2 + v 1 ^ 2 - v 3 ^ 2 - v 6 ^ 2) +
    J * (v 2 * v 3 + v 3 * v 4 + v 5 * v 6 + v 6 * v 7)

/-- Action of total-spin squared. The two three-dimensional blocks are
three-fourths times the identity plus the all-ones matrix. -/
noncomputable def trimerTotalSpinSq (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let t := v 2 + v 3 + v 4
  let u := v 5 + v 6 + v 7
  ![15 / 4 * v 0, 15 / 4 * v 1,
    3 / 4 * v 2 + t, 3 / 4 * v 3 + t, 3 / 4 * v 4 + t,
    3 / 4 * v 5 + u, 3 / 4 * v 6 + u, 3 / 4 * v 7 + u]

/-- The trimer Rayleigh quotient is bounded below by −J, attained by
a nonzero state. Equality vectors are in the spin-half sector. -/
theorem trimer_exchange_ground_spin_half {J : ℝ} (hJ : 0 < J) :
    (∀ v, -J * trimerNormSq v ≤ trimerExchangeEnergy J v) ∧
    (∃ v : Fin 8 → ℝ, v ≠ 0 ∧ trimerExchangeEnergy J v = -J * trimerNormSq v) ∧
    (∀ v, trimerExchangeEnergy J v = -J * trimerNormSq v →
      trimerTotalSpinSq v = fun i => 3 / 4 * v i) := by
  sorry

/-- In the spin-three-halves sector the trimer energy is J/2 times the squared
norm, giving the ordering of the two total-spin sector minima for J > 0. -/
theorem trimer_exchange_spin_three_halves (J : ℝ) (v : Fin 8 → ℝ)
    (hspin : trimerTotalSpinSq v = fun i => 15 / 4 * v i) :
    trimerExchangeEnergy J v = J / 2 * trimerNormSq v := by
  sorry

end Coelestis.CondensedMatter
