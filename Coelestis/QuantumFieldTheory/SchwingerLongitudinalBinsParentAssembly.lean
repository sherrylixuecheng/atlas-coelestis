import Coelestis.QuantumFieldTheory.SchwingerLongitudinalBins
set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.QuantumFieldTheory
/-- QF-25 parent assembly: finite-box counting converges and gives the independent-mode log rate. -/
theorem schwinger_longitudinal_parent_assembly (b L p : ℝ) (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun t : ℝ => ((schwingerLongitudinalBins b L t).card : ℝ) / t) atTop
      (𝓝 (b * L / (2 * Real.pi))) ∧
    Tendsto (fun t : ℝ => -Real.log ((1 - p) ^ (schwingerLongitudinalBins b L t).card) / t) atTop
      (𝓝 ((b * L / (2 * Real.pi)) * (-Real.log (1 - p)))) := by
  exact ⟨schwinger_longitudinal_count_limit b L hb hL,
    schwinger_longitudinal_log_rate b L p hb hL⟩
end Coelestis.QuantumFieldTheory
