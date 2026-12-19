import Coelestis.Nonequilibrium.CramerTiltedMeasure

open Set Filter Topology
open MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

example : (1 : ℝ) - 1 / (4 * (1 : ℝ)^2) = 3 / 4 := by norm_num
example : (1 : ℝ) - 1 / (8 * (1 : ℝ)^2) > 3 / 4 := by norm_num

end Coelestis.Nonequilibrium
