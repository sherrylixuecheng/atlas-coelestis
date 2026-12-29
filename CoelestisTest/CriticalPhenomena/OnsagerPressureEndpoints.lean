import CoelestisStatements.CriticalPhenomena.OnsagerPressureEndpoints

/-! CP-05 · Pressure endpoints exercised with nonzero temperature tolerances. -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.CriticalPhenomena

example : ∃ K : ℝ, K ∈ Ioo 0 (1 / 10) ∧ 0 < onsagerPressureFormula K := by
  have hPressure : ∀ᶠ K in 𝓝[>] (0 : ℝ), 0 < onsagerPressureFormula K :=
    onsager_pressure_high_temperature.eventually (Ioi_mem_nhds (Real.log_pos (by norm_num)))
  have hSmall : ∀ᶠ K : ℝ in 𝓝[>] (0 : ℝ), K ∈ Ioo 0 (1 / 10) :=
    Ioo_mem_nhdsGT (by norm_num)
  exact (hSmall.and hPressure).exists

example : ∀ᶠ K : ℝ in atTop, |onsagerPressureFormula K - 2 * K| < 1 / 10 := by
  have h := (Metric.tendsto_nhds.mp onsager_pressure_low_temperature) (1 / 10) (by norm_num)
  simpa only [Real.dist_eq, sub_zero] using h

end Coelestis.CriticalPhenomena
