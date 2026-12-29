import Coelestis.Elasticity.EdgeDislocationHookeStress

/-! EA-20 · The Cartesian shear is zero on the first-quadrant diagonal. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

example : 2 * (1 : ℝ) * ((deriv (edgeDisplacementX 1 0 1) 1 +
    deriv (fun x => edgeDisplacementY 1 0 x 1) 1) / 2) = 0 := by
  have h := (edge_displacement_Hooke_stress 1 1 0 1 1 (by norm_num) (by norm_num)
    (by norm_num)).2.2.1
  simpa using h


/-- Off-diagonal point `(x, y) = (2, 1)` with `ν = 1/4`, `μ = b = 1`: `C = 2/(3π)`, so the shear is
`2μ ε_xy = C·2·3/25 = 4/(25π)` and the trace term is `λ(ε_xx + ε_yy) = −2·(1/4)·C/5 = −1/(15π)`. -/
example : 2 * (1 : ℝ) * ((deriv (edgeDisplacementX 1 (1 / 4) 2) 1 +
    deriv (fun x => edgeDisplacementY 1 (1 / 4) x 1) 2) / 2) = 4 / (25 * Real.pi) := by
  have h := (edge_displacement_Hooke_stress 1 1 (1 / 4) 2 1 (by norm_num) (by norm_num)
    (by norm_num)).2.2.1
  refine h.trans ?_
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

example : 2 * 1 * (1 / 4 : ℝ) / (1 - 2 * (1 / 4)) *
    (deriv (fun s => edgeDisplacementX 1 (1 / 4) s 1) 2 +
      deriv (edgeDisplacementY 1 (1 / 4) 2) 1) = -1 / (15 * Real.pi) := by
  have h := (edge_displacement_Hooke_stress 1 1 (1 / 4) 2 1 (by norm_num) (by norm_num)
    (by norm_num)).2.2.2
  refine h.trans ?_
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ## Single-cut Volterra displacement (EA-20, EA-55) -/

example : 2 * (1 : ℝ) * ((deriv (edgeDisplacementX_singleCut 1 0 1) 1 +
    deriv (fun x => edgeDisplacementY 1 0 x 1) 1) / 2) = 0 := by
  have h := (edge_displacement_Hooke_stress_singleCut 1 1 0 1 1 (Or.inl one_pos) (by norm_num)).2.2.1
  simpa using h


/-- Off-diagonal point `(x, y) = (2, 1)` with `ν = 1/4`, `μ = b = 1`: `C = 2/(3π)`, so the shear is
`2μ ε_xy = C·2·3/25 = 4/(25π)` and the trace term is `λ(ε_xx + ε_yy) = −2·(1/4)·C/5 = −1/(15π)`. -/
example : 2 * (1 : ℝ) * ((deriv (edgeDisplacementX_singleCut 1 (1 / 4) 2) 1 +
    deriv (fun x => edgeDisplacementY 1 (1 / 4) x 1) 2) / 2) = 4 / (25 * Real.pi) := by
  have h := (edge_displacement_Hooke_stress_singleCut 1 1 (1 / 4) 2 1 (Or.inl two_pos) (by norm_num)).2.2.1
  refine h.trans ?_
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

example : 2 * 1 * (1 / 4 : ℝ) / (1 - 2 * (1 / 4)) *
    (deriv (fun s => edgeDisplacementX_singleCut 1 (1 / 4) s 1) 2 +
      deriv (edgeDisplacementY 1 (1 / 4) 2) 1) = -1 / (15 * Real.pi) := by
  have h := (edge_displacement_Hooke_stress_singleCut 1 1 (1 / 4) 2 1 (Or.inl two_pos) (by norm_num)).2.2.2
  refine h.trans ?_
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- On the positive y-axis, (0, 1), which the cut no longer excludes: ν = 0, μ = b = 1,
C = 1/(2π), so σxx = −C · 1 · 1 / 1 = −1/(2π). -/
example : 2 * (1 : ℝ) * deriv (fun s => edgeDisplacementX_singleCut 1 0 s 1) 0 +
    2 * 1 * 0 / (1 - 2 * 0) * (deriv (fun s => edgeDisplacementX_singleCut 1 0 s 1) 0 +
      deriv (edgeDisplacementY 1 0 0) 1) = -1 / (2 * Real.pi) := by
  have h := (edge_displacement_Hooke_stress_singleCut 1 1 0 0 1 (Or.inr one_ne_zero) (by norm_num)).1
  refine h.trans ?_
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end Coelestis.Elasticity
