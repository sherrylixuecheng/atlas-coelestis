import Mathlib

/-!
# Finite Lieb–Schultz–Mattis twist momentum shift (CD-47)

A spin-1/2 configuration on a periodic chain is represented by its down-spin
occupation bits. The twist multiplies a configuration by (z^{∑_j j n_j}).
A left translation reduces the weighted occupation by the total occupation,
apart from a boundary term equal to the chain length times the wrapped bit.
For (z^L=1) and (z^Q=-1), including half filling for the fundamental root,
this gives the sign change under translation used in the LSM argument.
The gap estimate and existence of a ground state of the required momentum
and filling are outside this result.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- One left cyclic shift of the periodic chain. -/
def lsmShift {n : ℕ} (σ : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (fun i : Fin n => σ i.succ) (σ 0)

/-- Total number of down spins. -/
def lsmOccupation {n : ℕ} (σ : Fin (n + 1) → Bool) : ℕ :=
  ∑ i, if σ i then 1 else 0

/-- Diagonal twist on a configuration, with site labels starting at zero. -/
noncomputable def lsmTwistPhase {n : ℕ} (z : ℂ) (σ : Fin (n + 1) → Bool) : ℂ :=
  z ^ (∑ i : Fin (n + 1), i.val * (if σ i then 1 else 0))

/-- The phase of a translated configuration at half filling changes sign. -/
theorem lsmTwistPhase_shift_neg {n : ℕ} (σ : Fin (n + 1) → Bool) (z : ℂ)
    (hPeriodic : z ^ (n + 1) = 1) (hHalf : z ^ lsmOccupation σ = -1) :
    lsmTwistPhase z (lsmShift σ) = -lsmTwistPhase z σ := by
  let w : Fin (n + 1) → ℕ := fun i => if σ i then 1 else 0
  have hExponent :
      (∑ i : Fin (n + 1), i.val * (if lsmShift σ i then 1 else 0)) +
          lsmOccupation σ =
        (∑ i : Fin (n + 1), i.val * w i) + (n + 1) * w 0 := by
    rw [Fin.sum_univ_castSucc]
    change ((∑ i : Fin n, i.castSucc.val * (if lsmShift σ i.castSucc then 1 else 0)) +
        (Fin.last n).val * (if lsmShift σ (Fin.last n) then 1 else 0)) +
        (∑ i, w i) = _
    simp only [lsmShift, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    change ((∑ i : Fin n, i.val * w i.succ) + n * w 0) + (∑ i, w i) =
      (∑ i, i.val * w i) + (n + 1) * w 0
    rw [Fin.sum_univ_succ (fun i => w i), Fin.sum_univ_succ (fun i => i.val * w i)]
    simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ, Nat.add_mul, one_mul,
      Finset.sum_add_distrib]
    ring
  have hPhase := congrArg (fun exponent : ℕ => z ^ exponent) hExponent
  rw [pow_add z _ _, pow_add z _ _, pow_mul, hPeriodic, one_pow, mul_one, hHalf] at hPhase
  change lsmTwistPhase z (lsmShift σ) * (-1) = lsmTwistPhase z σ at hPhase
  linear_combination -hPhase

end Coelestis.CondensedMatter
