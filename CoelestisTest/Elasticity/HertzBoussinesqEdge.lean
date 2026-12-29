import CoelestisStatements.Elasticity.HertzBoussinesqEdge

/-! EA-42 · A positive radius and nonzero pressure at the rim. -/

set_option autoImplicit false

open Real MeasureTheory ContinuumMechanics.Contact ContinuumMechanics.Torsion
  Coelestis.Elasticity

example : ∫ q in disk 1, hertzPressure 4 1 q / √((q.1 - 1) ^ 2 + q.2 ^ 2) = π ^ 2 := by
  rw [hertz_boussinesq_integral_edge 4 1 one_pos]
  ring
