import Coelestis.QuantumFieldTheory.SchwingerLongitudinalBinsParentAssembly
open Filter
open scoped Topology
namespace Coelestis.QuantumFieldTheory
example : Tendsto (fun t : ℝ => ((schwingerLongitudinalBins (2 * Real.pi) 1 t).card : ℝ) / t) atTop (𝓝 1) := by
  simpa using schwinger_longitudinal_count_limit (2 * Real.pi) 1 (by positivity) (by positivity)
end Coelestis.QuantumFieldTheory
