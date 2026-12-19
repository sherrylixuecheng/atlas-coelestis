import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# FL-04 · Cauchy traction from local tetrahedral balance

At a fixed point, tractions on opposite coordinate faces obey action and reaction.
For each inclined unit normal, the local force balance on a shrinking tetrahedron
has one inclined face of unit relative area and coordinate faces of relative
areas equal to the absolute normal components. These hypotheses determine the
traction tensor uniquely. If the local traction couple also vanishes, the tensor
is symmetric. The local force and torque identities are premises; passing to
them from integral balances and limiting regularity is outside the statement.
-/

namespace Coelestis.ContinuumMechanics

open scoped BigOperators

/-- Cartesian unit vector along a coordinate axis. -/
def cauchyAxis (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The sum of the three coordinate-normal traction couples. -/
def cauchyTractionCouple (T : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  ![T (cauchyAxis 1) 2 - T (cauchyAxis 2) 1,
    T (cauchyAxis 2) 0 - T (cauchyAxis 0) 2,
    T (cauchyAxis 0) 1 - T (cauchyAxis 1) 0]

/-- A tetrahedral force balance determines the tensor on all unit normals, and
vanishing local torque gives its symmetry. -/
theorem cauchy_stress_of_tetrahedral_balance (T : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hopposite : ∀ i, T (-cauchyAxis i) = -T (cauchyAxis i))
    (hforce : ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 →
      T n + ∑ i, |n i| • T (if 0 ≤ n i then -cauchyAxis i else cauchyAxis i) = 0)
    (htorque : cauchyTractionCouple T = 0) :
    ∃! σ : Matrix (Fin 3) (Fin 3) ℝ,
      σ.transpose = σ ∧ ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = T n := by
  let σ : Matrix (Fin 3) (Fin 3) ℝ := fun i j => T (cauchyAxis j) i
  have hunit (n : Fin 3 → ℝ) (hn : (∑ i, n i ^ 2) = 1) : σ.mulVec n = T n := by
    have hface (j : Fin 3) :
        |n j| • T (if 0 ≤ n j then -cauchyAxis j else cauchyAxis j) =
          -(n j • T (cauchyAxis j)) := by
      by_cases hj : 0 ≤ n j
      · simp [hj, hopposite, abs_of_nonneg]
      · simp [hj, abs_of_neg (lt_of_not_ge hj)]
    have h := hforce n hn
    simp_rw [hface, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at h
    ext i
    rw [h]
    simp [σ, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hsym : σ.transpose = σ := by
    have hx := congrFun htorque (0 : Fin 3)
    have hy := congrFun htorque (1 : Fin 3)
    have hz := congrFun htorque (2 : Fin 3)
    simp [cauchyTractionCouple] at hx hy hz
    ext i j
    change σ j i = σ i j
    fin_cases i <;> fin_cases j <;> dsimp [σ] <;> linarith
  refine ⟨σ, ⟨hsym, hunit⟩, fun τ hτ => ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  have hj : (∑ i, cauchyAxis j i ^ 2) = 1 := by
    simp [cauchyAxis, Pi.single_apply, Finset.sum_ite_eq']
  exact (hτ.2 (cauchyAxis j) hj).trans (hunit (cauchyAxis j) hj).symm

end Coelestis.ContinuumMechanics
