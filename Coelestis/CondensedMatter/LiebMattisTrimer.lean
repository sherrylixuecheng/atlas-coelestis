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
  have hsquares (v : Fin 8 → ℝ) :
      trimerExchangeEnergy J v + J * trimerNormSq v =
        J / 4 * (6 * v 0 ^ 2 + 6 * v 1 ^ 2 +
          (2 * v 2 + v 3) ^ 2 + (2 * v 4 + v 3) ^ 2 +
          (2 * v 5 + v 6) ^ 2 + (2 * v 7 + v 6) ^ 2) := by
    unfold trimerExchangeEnergy trimerNormSq
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hsum : 0 ≤ 6 * v 0 ^ 2 + 6 * v 1 ^ 2 +
        (2 * v 2 + v 3) ^ 2 + (2 * v 4 + v 3) ^ 2 +
        (2 * v 5 + v 6) ^ 2 + (2 * v 7 + v 6) ^ 2 := by positivity
    have h := mul_nonneg (show 0 ≤ J / 4 by positivity) hsum
    rw [← hsquares] at h
    linarith
  · refine ⟨![0, 0, 1, -2, 1, 0, 0, 0], ?_, ?_⟩
    · intro hv
      have := congrFun hv (2 : Fin 8)
      norm_num at this
    · norm_num [trimerExchangeEnergy, trimerNormSq]
      ring
  · intro v h
    have hzero := hsquares v
    rw [h, neg_mul, neg_add_cancel] at hzero
    have hsum := (mul_eq_zero.mp hzero.symm).resolve_left (by positivity : J / 4 ≠ 0)
    have hs0 := sq_nonneg (v 0)
    have hs1 := sq_nonneg (v 1)
    have hs2 := sq_nonneg (2 * v 2 + v 3)
    have hs4 := sq_nonneg (2 * v 4 + v 3)
    have hs5 := sq_nonneg (2 * v 5 + v 6)
    have hs7 := sq_nonneg (2 * v 7 + v 6)
    have hn0 : v 0 = 0 := eq_zero_of_pow_eq_zero
      (show v 0 ^ 2 = 0 by nlinarith only [hsum, hs0, hs1, hs2, hs4, hs5, hs7])
    have hn1 : v 1 = 0 := eq_zero_of_pow_eq_zero
      (show v 1 ^ 2 = 0 by nlinarith only [hsum, hs0, hs1, hs2, hs4, hs5, hs7])
    have h2 : 2 * v 2 + v 3 = 0 := eq_zero_of_pow_eq_zero
      (show (2 * v 2 + v 3) ^ 2 = 0 by nlinarith only [hsum, hs0, hs1, hs2, hs4, hs5, hs7])
    have h4 : 2 * v 4 + v 3 = 0 := eq_zero_of_pow_eq_zero
      (show (2 * v 4 + v 3) ^ 2 = 0 by nlinarith only [hsum, hs0, hs1, hs2, hs4, hs5, hs7])
    have h5 : 2 * v 5 + v 6 = 0 := eq_zero_of_pow_eq_zero
      (show (2 * v 5 + v 6) ^ 2 = 0 by nlinarith only [hsum, hs0, hs1, hs2, hs4, hs5, hs7])
    have h7 : 2 * v 7 + v 6 = 0 := eq_zero_of_pow_eq_zero
      (show (2 * v 7 + v 6) ^ 2 = 0 by nlinarith only [hsum, hs0, hs1, hs2, hs4, hs5, hs7])
    have ht : v 2 + v 3 + v 4 = 0 := by linarith
    have hu : v 5 + v 6 + v 7 = 0 := by linarith
    funext i
    fin_cases i <;> norm_num [trimerTotalSpinSq, hn0, hn1, ht, hu]

/-- In the spin-three-halves sector the trimer energy is J/2 times the squared
norm, giving the ordering of the two total-spin sector minima for J > 0. -/
theorem trimer_exchange_spin_three_halves (J : ℝ) (v : Fin 8 → ℝ)
    (hspin : trimerTotalSpinSq v = fun i => 15 / 4 * v i) :
    trimerExchangeEnergy J v = J / 2 * trimerNormSq v := by
  have h2 := congrFun hspin (2 : Fin 8)
  have h3 := congrFun hspin (3 : Fin 8)
  have h4 := congrFun hspin (4 : Fin 8)
  have h5 := congrFun hspin (5 : Fin 8)
  have h6 := congrFun hspin (6 : Fin 8)
  have h7 := congrFun hspin (7 : Fin 8)
  norm_num [trimerTotalSpinSq] at h2 h3 h4 h5 h6 h7
  have h23 : v 2 = v 3 := by linarith only [h2, h3]
  have h43 : v 4 = v 3 := by linarith only [h4, h3]
  have h56 : v 5 = v 6 := by linarith only [h5, h6]
  have h76 : v 7 = v 6 := by linarith only [h7, h6]
  simp only [trimerExchangeEnergy, trimerNormSq, h23, h43, h56, h76]
  ring

end Coelestis.CondensedMatter
