import Coelestis.AdvancedQuantum.JostPartialWaveOneZeros

/-!
# Tests for `JostPartialWaveOneZeros` (`jostFunction1_upper_zero_bound_state`, `jostFunction1_upper_zero_simple`, `jostFunction1_upper_zeros_finite`, `jostFunction1_levinson_of_tendsto`)

1. Witness: the free potential `V = 0` on `[0, 1]` satisfies the standing hypotheses (continuous
   and real), so `jostFunction1_upper_zero_bound_state`, `jostFunction1_upper_zero_simple`, `jostFunction1_upper_zeros_finite` apply to it.
2. Known answer: the free `ℓ = 1` problem has no bound states. From the energy bound of `jostFunction1_upper_zero_bound_state`
   with `M = 0`, a zero with `Im k > 0` would need `(Im k)² < 0`; so the zero set in the open upper
   half-plane is empty (consistent with `jostFunction1_upper_zeros_finite`).
3. Known answer: a square-well-type check of the bound: for the constant potential `V = -2` on
   `[0, 1]`, every bound-state zero `k = iκ` has `κ² < 2`, hence `|k| < 2`.
-/

set_option autoImplicit false

open Set Complex Filter Topology

namespace Coelestis.AdvancedQuantum.JostPartialWaveOneZerosTest

open Coelestis.AdvancedQuantum

/-- The free potential satisfies the hypotheses of the module. -/
lemma free_hypotheses : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 1) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ((fun _ : ℝ => (0 : ℂ)) r).im = 0 :=
  ⟨continuousOn_const, fun _ _ => rfl⟩

/-- The free `ℓ = 1` Jost function has no zeros in the open upper half-plane. -/
lemma free_no_bound_states :
    {k : ℂ | 0 < k.im ∧ jostFunction1 1 (fun _ => 0) k = 0} = ∅ := by
  ext k
  simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
  intro hk hz
  have h := (jostFunction1_upper_zero_bound_state 1 (fun _ => 0) one_pos continuousOn_const
    (fun _ _ => rfl) hk hz).2 0 (fun _ _ => by simp)
  nlinarith [sq_nonneg k.im]

/-- For `V = -2` on `[0, 1]` every bound state `k = iκ` has `κ² < 2`. -/
lemma well_bound (k : ℂ) (hk : 0 < k.im)
    (hz : jostFunction1 1 (fun _ => (-2 : ℂ)) k = 0) : k.re = 0 ∧ k.im ^ 2 < 2 := by
  obtain ⟨hre, hb⟩ := jostFunction1_upper_zero_bound_state 1 (fun _ => (-2 : ℂ)) one_pos
    continuousOn_const (fun _ _ => by simp) hk hz
  exact ⟨hre, hb 2 (fun _ _ => by norm_num)⟩

end Coelestis.AdvancedQuantum.JostPartialWaveOneZerosTest
