import Coelestis.QuantumFieldTheory.FiniteModeKGOperator

/-!
# QF-01 · finite-mode Green identity

This file records the source identity needed before a causal kernel can be
called a Green propagator.  Each mode carries its own discrete Klein--Gordon
source.  The weighted kernel solves the summed source equation, and a separate
normalisation hypothesis identifies that source with a Kronecker delta.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

structure DiscreteKGGreenMode where
  omega : ℝ
  value : ℤ → ℝ
  source : ℤ → ℝ
  equation : ∀ t, discreteKG omega value t = source t

noncomputable def finiteKGGreenKernel {n : ℕ}
    (m : Fin n → DiscreteKGGreenMode) (w : Fin n → ℝ) (t s : ℤ) : ℝ :=
  ∑ i, w i * (m i).value (t - s)

theorem finiteKGGreenKernel_source_identity {n : ℕ}
    (m : Fin n → DiscreteKGGreenMode) (w : Fin n → ℝ) (t s : ℤ) :
    (∑ i, w i * discreteKG (m i).omega (fun r => (m i).value (r - s)) t) =
      ∑ i, w i * (m i).source (t - s) := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  have h := (m i).equation (t - s)
  simpa [discreteKG, sub_add_eq_add_sub, add_comm, add_left_comm, add_assoc,
    sub_eq_add_neg] using congrArg (fun z => w i * z) h

theorem finiteKGGreenKernel_is_green
    {n : ℕ} (m : Fin n → DiscreteKGGreenMode) (w : Fin n → ℝ)
    (hδ : ∀ t, (∑ i, w i * (m i).source t) = if t = 0 then 1 else 0)
    (t s : ℤ) :
    (∑ i, w i * discreteKG (m i).omega
      (fun r => (m i).value (r - s)) t) =
      if t = s then 1 else 0 := by
  rw [finiteKGGreenKernel_source_identity]
  simpa [sub_eq_zero] using hδ (t - s)

end Coelestis.QuantumFieldTheory
