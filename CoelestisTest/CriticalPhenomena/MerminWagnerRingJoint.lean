import Coelestis.CriticalPhenomena.MerminWagnerRingJoint

/-! CP-131 · An exact resolvent value and a genuine joint ring limit below the squared mesh scale. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace CoelestisTest.CriticalPhenomena

open Coelestis.CriticalPhenomena

/-- At `L = 2`, the only positive mode has gap four and the field adds one. -/
example : merminWagnerLineResolvent 1 Real.pi 1 = Real.pi * (5 : ℝ)⁻¹ := by
  norm_num [merminWagnerLineResolvent, Finset.Icc_self, Real.cos_pi]

private noncomputable def inverseSizeSquared (n : ℕ) : ℝ :=
  (1 / ((n + 1 : ℕ) : ℝ)) ^ 2

private noncomputable def genuineRing (n : ℕ) (b : ℝ) :
    MWRingSpinHalf (n + 1) 2 b (ZMod (n + 1) → Fin 2) :=
  (ring_spin_half_exists n 2 b).some

/-- For a genuine family at inverse temperature two, the squared inverse-size
field remains below the squared mesh scale as the rings grow. -/
example : Tendsto (fun n : ℕ =>
    mwRingMagnetization (genuineRing n (inverseSizeSquared n))) atTop (𝓝 0) := by
  have hField : Tendsto inverseSizeSquared atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · change Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0)
      simpa only [Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).pow 2
    · change 0 < inverseSizeSquared n
      unfold inverseSizeSquared
      positivity
  have hPath : Tendsto (fun n : ℕ => (n, inverseSizeSquared n)) atTop
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_id.prodMk hField
  have hJoint := mw_ring_spin_half_joint_zero_field 2 (by norm_num)
    (fun n => ZMod (n + 1) → Fin 2) genuineRing
  simpa only [Function.comp_def] using hJoint.comp hPath

end CoelestisTest.CriticalPhenomena
