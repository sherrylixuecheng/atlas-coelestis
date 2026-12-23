import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality

/-! Tests for CE-10 (`GraetzSturmOrthogonality`).

Known answers for the Graetz weight `r (1 - r²)`. The non-vacuity witness for
`graetz_radial_orthogonality` uses the zero mode with distinct separation
constants `λ = 1`, `μ = 2`: every hypothesis, including `λ ≠ μ`, holds together.
Nonzero Graetz modes are confluent hypergeometric functions (no polynomial
solves `(r R')' = -λ r (1 - r²) R` with `R 1 = 0` unless `R = 0`), so no
closed-form nonzero witness is given here. -/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set

example : graetzRadialWeight (1 / 2) = 3 / 8 := by norm_num [graetzRadialWeight]

/-- The weight vanishes at the wall and is negative outside the pipe. -/
example : graetzRadialWeight 1 = 0 ∧ graetzRadialWeight 2 = -6 := by
  norm_num [graetzRadialWeight]

/-- Witness: all hypotheses of the orthogonality theorem hold for the zero mode
with distinct separation constants. -/
example : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (fun _ : ℝ => (0 : ℝ)) r *
    (fun _ : ℝ => (0 : ℝ)) r) = 0 :=
  graetz_radial_orthogonality (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) 1 2 continuous_const continuous_const
    (fun r _ => hasDerivAt_const r 0) (fun r _ => hasDerivAt_const r 0)
    (fun r _ => by simp) (fun r _ => by simp)
    (fun r _ => by simpa using hasDerivAt_const r (0 : ℝ))
    (fun r _ => by simpa using hasDerivAt_const r (0 : ℝ))
    rfl rfl rfl rfl (by norm_num)

end Coelestis.ChemicalEngineering
