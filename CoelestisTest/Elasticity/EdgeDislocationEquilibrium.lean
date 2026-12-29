import Coelestis.Elasticity.EdgeDislocationEquilibrium

/-! EA-20 · Tests for the edge-dislocation equilibrium module: known stress values at
(1, 1), and instances of the assembly with μ = b = 1, ν = 0 at (1, 1). -/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Known answer: with C = 1, σxx(1, 1) = −1 · 1 · (3 + 1) / 2² = −1. -/
example : edgeStressXX 1 1 1 = -1 := by
  norm_num [edgeStressXX]

/-- Known answer: on the diagonal x = y the shear and σyy vanish. -/
example : edgeStressXY 1 1 1 = 0 ∧ edgeStressYY 1 1 1 = 0 := by
  norm_num [edgeStressXY, edgeStressYY]

/-- Known answer: the Hooke stress of the charted displacement with μ = b = 1, ν = 0
gives σxx(1, 1) = −1/(2π). -/
example : edgeHookeStressXX 1 1 0 1 1 = -1 / (2 * Real.pi) := by
  rw [(edgeHookeStress_eq 1 1 0 1 1 one_ne_zero one_ne_zero (by norm_num)).1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [edgeStressXX]
  field_simp
  ring

/-- Non-vacuity: the hypotheses of the assembly hold together (μ = b = 1, ν = 0),
and its equilibrium clauses apply at (1, 1), a point off the core and off both axes. -/
example :
    deriv (fun s => edgeHookeStressXX 1 1 0 s 1) 1 +
        deriv (fun t => edgeHookeStressXY 1 1 0 1 t) 1 = 0 ∧
      deriv (fun s => edgeStressXY (1 * 1 / (2 * Real.pi * (1 - 0))) s 1) 1 +
        deriv (fun t => edgeStressYY (1 * 1 / (2 * Real.pi * (1 - 0))) 1 t) 1 = 0 := by
  have h := edgeDislocation_assembly 1 1 0 one_pos (by norm_num)
  exact ⟨(h.2.2.2.2.2.1 1 1 one_ne_zero one_ne_zero).1,
    (h.2.2.2.2.1 1 1 (by simp)).2⟩

/-- Equilibrium also holds on an axis, where the Hooke draft gives no value:
the point (0, 1) lies on ℝ² ∖ {0}. -/
example (C : ℝ) :
    deriv (fun s => edgeStressXX C s 1) 0 + deriv (fun t => edgeStressXY C 0 t) 1 = 0 :=
  (edgeStress_equilibrium C 0 1 (by simp)).1

/-! ## Single-cut Volterra displacement (EA-20, EA-55) -/

/-- Known answer: the Hooke stress of the Volterra displacement with μ = b = 1, ν = 0
gives σxx(1, 1) = −1/(2π). -/
example : edgeHookeStressXX_singleCut 1 1 0 1 1 = -1 / (2 * Real.pi) := by
  rw [(edgeHookeStress_eq_singleCut 1 1 0 1 1 (Or.inl one_pos) (by norm_num)).1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [edgeStressXX]
  field_simp
  ring

/-- Non-vacuity: the hypotheses of the assembly hold together (μ = b = 1, ν = 0),
and its equilibrium clauses apply at (1, 1), a point off the core and off both axes. -/
example :
    deriv (fun s => edgeHookeStressXX_singleCut 1 1 0 s 1) 1 +
        deriv (fun t => edgeHookeStressXY_singleCut 1 1 0 1 t) 1 = 0 ∧
      deriv (fun s => edgeStressXY (1 * 1 / (2 * Real.pi * (1 - 0))) s 1) 1 +
        deriv (fun t => edgeStressYY (1 * 1 / (2 * Real.pi * (1 - 0))) 1 t) 1 = 0 := by
  have h := edgeDislocation_assembly_singleCut 1 1 0 one_pos (by norm_num)
  exact ⟨(h.2.2.2.2.2.2.1 1 1 (Or.inl one_pos)).1,
    (h.2.2.2.2.2.1 1 1 (by simp)).2⟩

/-- Equilibrium of the explicit field on an axis: the point (0, 1) lies on ℝ² ∖ {0}. -/
example (C : ℝ) :
    deriv (fun s => edgeStressXX C s 1) 0 + deriv (fun t => edgeStressXY C 0 t) 1 = 0 :=
  (edgeStress_equilibrium C 0 1 (by simp)).1

/-- The Hooke stress is now in equilibrium on the positive x-axis, at (1, 0), off the cut. -/
example :
    deriv (fun s => edgeHookeStressXX_singleCut 1 1 0 s 0) 1 +
        deriv (fun t => edgeHookeStressXY_singleCut 1 1 0 1 t) 0 = 0 :=
  (edgeHookeStress_equilibrium_singleCut 1 1 0 1 0 (Or.inl one_pos) (by norm_num)).1

end Coelestis.Elasticity
