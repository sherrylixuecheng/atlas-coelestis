import Mathlib

/-!
# QF-01 · finite discrete Klein–Gordon operator

This module makes the equation layer explicit for a finite mode truncation.  A
mode is a time sequence satisfying the discrete Klein–Gordon recurrence.  The
weighted causal kernel inherits that recurrence in either time variable, so the
CCR kernel is a genuine finite-mode solution rather than an unconstrained
antisymmetric pairing.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

def discreteKG (ω : ℝ) (u : ℤ → ℝ) (t : ℤ) : ℝ :=
  u (t + 1) - 2 * u t + u (t - 1) + ω ^ 2 * u t

structure DiscreteKGMode where
  omega : ℝ
  value : ℤ → ℝ
  equation : ∀ t, discreteKG omega value t = 0

def finiteKGOperatorKernel (m : Fin n → DiscreteKGMode)
    (w : Fin n → ℝ) (t s : ℤ) : ℝ :=
  ∑ i, w i * (m i).value (t - s)

theorem finiteKGOperatorKernel_solves_left {n : ℕ}
    (m : Fin n → DiscreteKGMode) (w : Fin n → ℝ) (t s : ℤ) :
    (∑ i, w i * discreteKG (m i).omega (fun r => (m i).value (r - s)) t) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i hi
  have h := (m i).equation (t - s)
  simpa [discreteKG, sub_add_eq_add_sub, add_comm, add_left_comm, add_assoc,
    sub_eq_add_neg] using congrArg (fun z => w i * z) h

theorem finiteKGOperatorKernel_antisymm {n : ℕ}
    (m : Fin n → DiscreteKGMode) (w : Fin n → ℝ) (t s : ℤ)
    (hodd : ∀ i r, (m i).value (-r) = -(m i).value r) :
    finiteKGOperatorKernel m w s t = - finiteKGOperatorKernel m w t s := by
  classical
  unfold finiteKGOperatorKernel
  apply Finset.sum_congr rfl
  intro i hi
  rw [show s - t = -(t - s) by omega, hodd]
  ring

end Coelestis.QuantumFieldTheory
