import Coelestis.QuantumFieldTheory.SpacelikeAnalyticContinuation

open Set Filter Topology
namespace Coelestis.QuantumFieldTheory

example : EqOn (fun z : ℂ => z) id univ := by
  apply equal_time_scalar_continuation analyticOnNhd_id analyticOnNhd_id
    isPreconnected_univ (mem_univ _)
  intro r _
  rfl

example : -((2 : ℂ)^2) = -4 := by norm_num

end Coelestis.QuantumFieldTheory
