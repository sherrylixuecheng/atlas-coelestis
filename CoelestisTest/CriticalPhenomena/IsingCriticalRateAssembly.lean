import Coelestis.CriticalPhenomena.IsingCriticalRateAssembly

set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

example : Tendsto (fun w : ℕ =>
    Real.log (isingEvenTrace w criticalCoupling (w + 1)) / ((w : ℝ) + 1) ^ 2)
    atTop (𝓝 (sqGridFreeEnergy criticalCoupling)) :=
  ising_even_square_pressure_tendsto criticalCoupling

example : sqGridFreeEnergy 0 = Real.log 2 := by
  have h := ising_joint_pressure_tendsto_sqGrid 0 id id tendsto_id tendsto_id
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr fun w => ?_
  simp only [id_eq, isingPeriodicPressure, isingTorusPartition, zero_mul, Real.exp_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Nat.cast_add, Nat.cast_one]
  field_simp

end Coelestis.CriticalPhenomena
