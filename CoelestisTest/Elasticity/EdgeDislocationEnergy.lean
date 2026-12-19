import Coelestis.Elasticity.EdgeDislocationEnergy

namespace Coelestis.Elasticity

open MeasureTheory intervalIntegral

/-- In a nonzero-stress material with μ = b = 1 and ν = 0 the line energy
between radii 1 and 2 is log 2/(4π). -/
example :
    (∫ r in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), r * edgeDislocationEnergyDensity 1 1 0 r θ) =
      (4 * Real.pi)⁻¹ * Real.log 2 := by
  simpa [one_div] using edge_dislocation_annular_line_energy 1 1 0 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Coelestis.Elasticity
