import Coelestis.CriticalPhenomena.MerminWagnerSpinHalfRing

/-! CP-65 · Tests for the spin-half Heisenberg ring.

* Known answer: on the two-site ring the mode `k = 1` has squared bond weight
  2(1 − cos π) = 4.
* Non-vacuity: for every ring size n + 1, field b and inverse temperature β the
  structure `MWRingSpinHalf (n + 1) β b ι` is inhabited by the genuine spin-½
  Heisenberg ring: tensor-product spin matrices on `ZMod (n + 1) → Fin 2`,
  conjugated into an eigenbasis of the Hamiltonian, with normalized Gibbs weights.
  Hence the family hypothesis `S` of `mw_ring_spin_half_fixed_field` and
  `mw_ring_spin_half_zero_field` is satisfiable, and `mw_ring_spin_half_finite`
  applies to every genuine ring. The remaining hypothesis `hM` (existence of the
  fixed-field thermodynamic limit) is an input of the module and is not witnessed
  here.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix

namespace Coelestis.CriticalPhenomena

/-- Known answer: on the two-site ring the bond weight of the mode k = 1 is 4. -/
example (x : ZMod 2) :
    ‖mwRingCharacter (1 : ZMod 2) x - mwRingCharacter 1 (x + 1)‖ ^ 2 = 4 := by
  rw [mw_ring_shift_weight 1 x 1 (by simp)]
  have h : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  rw [h, Real.cos_pi]
  norm_num

/-- Non-vacuity of the family hypothesis of the headline: genuine spin-½ rings
exist at every size, field and inverse temperature. -/
example (β : ℝ) :
    Nonempty (∀ n (b : ℝ), MWRingSpinHalf (n + 1) β b (ZMod (n + 1) → Fin 2)) :=
  ⟨fun n b => (ring_spin_half_exists n β b).some⟩

/-- The finite-volume bound applies to every genuine ring (here with the largest cut-off). -/
example (n : ℕ) (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) :
    let q := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    (mwRingMagnetization (ring_spin_half_exists n β b).some)^2 *
        merminWagnerLineResolvent n q b ≤ β * Real.pi / 2 :=
  mw_ring_spin_half_finite _ hβ hb n (Nat.lt_succ_self n)

/-- The fixed-field and zero-field theorems apply to the genuine ring family as
soon as its thermodynamic limits are supplied. -/
example (β : ℝ) (hβ : 0 < β) (M : ℝ → ℝ)
    (hM : ∀ b > 0, Filter.Tendsto
      (fun n => mwRingMagnetization (ring_spin_half_exists n β b).some)
      Filter.atTop (nhds (M b))) :
    Filter.Tendsto M (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  mw_ring_spin_half_zero_field β hβ (fun n => ZMod (n + 1) → Fin 2)
    (fun n b => (ring_spin_half_exists n β b).some) M hM

end Coelestis.CriticalPhenomena
