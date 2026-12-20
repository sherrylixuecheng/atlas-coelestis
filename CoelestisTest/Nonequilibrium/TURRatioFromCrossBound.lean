import Coelestis.Nonequilibrium.TURRatioFromCrossBound
namespace Coelestis.Nonequilibrium
example : 2 / (4 : ℝ) ≤ 2 / (2 : ℝ)^2 := by
  apply tur_ratio_of_cross_bound (μ := 2) (V := 2) (sigma := 4) <;> norm_num
end Coelestis.Nonequilibrium
