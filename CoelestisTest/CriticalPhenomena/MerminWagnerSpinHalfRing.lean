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
* Limit-free theorems: `mw_ring_spin_half_eventually` and
  `mw_ring_spin_half_zero_field_limsup` apply to the same genuine ring family
  with no limit hypothesis. Known answer: at b = 1/4 the fixed-field bound reads
  m² ≤ βπ, since √(1/4) = 1/2.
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

open Filter Topology

/-- Known answer at b = 1/4 on the genuine ring family: eventually m² ≤ βπ. -/
example (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ n in atTop,
      (mwRingMagnetization (ring_spin_half_exists n β (1/4)).some) ^ 2 ≤ β * Real.pi := by
  have hs : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  filter_upwards [mw_ring_spin_half_eventually β (1/4) hβ (by norm_num) (by norm_num)
    (fun n => ZMod (n + 1) → Fin 2) (fun n => (ring_spin_half_exists n β (1/4)).some)]
    with n hn
  rw [hs] at hn
  linarith

/-- The headline applies to the genuine spin-½ ring family with no limit hypothesis. -/
example (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun b => limsup
      (fun n => |mwRingMagnetization (ring_spin_half_exists n β b).some|) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  mw_ring_spin_half_zero_field_limsup β hβ (fun n => ZMod (n + 1) → Fin 2)
    (fun n b => (ring_spin_half_exists n β b).some)

end Coelestis.CriticalPhenomena
