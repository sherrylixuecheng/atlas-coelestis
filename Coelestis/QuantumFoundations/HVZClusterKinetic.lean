import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QM-26 · Unequal-mass kinetic separation for two HVZ clusters

For arbitrary positive cluster masses the two free cluster momenta
separate into a total momentum and a mass-weighted relative momentum.
The kinetic symbol splits exactly into center-of-mass and relative
terms. This supplies a kinematic part of moving-cluster separation,
without identifying the essential spectrum of a many-body operator.
-/
namespace Coelestis.QuantumFoundations

open Finset

/-- Fourier kinetic symbols separate in the relative and total momenta
of two clusters with possibly unequal masses. -/
theorem hvz_two_cluster_kinetic_split {ι : Type*} [Fintype ι] {mA mB : ℝ}
    (hA : 0 < mA) (hB : 0 < mB) (pA pB : ι → ℝ) :
    (∑ i, (pA i ^ 2 / (2 * mA) + pB i ^ 2 / (2 * mB))) =
    ∑ i, ((pA i + pB i) ^ 2 / (2 * (mA + mB)) +
      ((mB * pA i - mA * pB i) / (mA + mB)) ^ 2 / (2 * (mA * mB / (mA + mB)))) := by
  have hSum : mA + mB ≠ 0 := (add_pos hA hB).ne'
  apply sum_congr rfl
  intro i hi
  field_simp [hA.ne', hB.ne', hSum]
  ring

end Coelestis.QuantumFoundations
