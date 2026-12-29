import Coelestis.ParticlePhysics.AxialAnomalySignedT4Closure

/-! Unit products with one quantum per plane, testing the mixed-sign and double-negative sectors. -/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

noncomputable section

private instance positiveUnitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev Kpos : ℝ := 2 * Real.pi
private abbrev Kneg : ℝ := -Kpos

private theorem fluxPos : Kpos * 1 * 1 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by simp
private theorem fluxNeg : Kneg * 1 * 1 = 2 * Real.pi * ((-1 : ℤ) : ℝ) := by simp [Kneg]

example : Module.finrank ℂ
    ((productZeroModes (l2Dirac Kpos 1 1) (l2Dirac Kneg 1 1)).map
      (t4Embed Kpos 1 1 Kneg 1 1).toLinearMap) = 1 :=
  (signed_torus_four_dim_cell_zero_modes 1 (-1) (by norm_num) (by norm_num) fluxPos fluxNeg).2.2

example : Module.finrank ℂ
    ((productZeroModes (l2Dirac Kneg 1 1) (l2Dirac Kpos 1 1)).map
      (t4Embed Kneg 1 1 Kpos 1 1).toLinearMap) = 1 :=
  (signed_torus_four_dim_cell_zero_modes (-1) 1 (by norm_num) (by norm_num) fluxNeg fluxPos).2.2

example : Module.finrank ℂ
    ((productZeroModes (l2Dirac Kneg 1 1) (l2Dirac Kneg 1 1)).map
      (t4Embed Kneg 1 1 Kneg 1 1).toLinearMap) = 1 :=
  (signed_torus_four_dim_cell_zero_modes (-1) (-1) (by norm_num) (by norm_num) fluxNeg fluxNeg).2.2

example :
    _root_.closure (smoothTwistedT4Graph Kneg 1 1 Kneg 1 1 (dirac4Field Kneg Kneg)) =
      ((transportOp (dirac4 (l2Dirac Kneg 1 1) (l2Chirality Kneg 1 1) (l2Dirac Kneg 1 1))
        (t4Embed Kneg 1 1 Kneg 1 1)).closure.graph : Set (CellL2Four 1 1 1 1 × CellL2Four 1 1 1 1)) :=
  signed_smooth_twisted_torus_dirac_graph_closure (-1) (-1)
    (by norm_num) (by norm_num) fluxNeg fluxNeg

end

end CoelestisTest.ParticlePhysics
