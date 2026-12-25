import Coelestis.Inorganic.OrgelDiagramAssembly

/-!
# IC-06 assembly tests: the IC-05 Tanabe–Sugano block from the cubic field

Non-vacuity: the zero field `H = 0` commutes with C₄ and C₃, has zero trace and gap `10 · 0`.
Known answer: at `Dq = 0`, `E_F = 0`, `B = 1` the upper ³T₁g level is the free-ion ³P energy
`15 B = 15`.
-/

set_option autoImplicit false

namespace CoelestisTest.Inorganic.IC05

open Coelestis.Inorganic Matrix

private theorem gap_at_zero_field : d2TanabeSuganoGap 1 0 = 15 := by
  unfold d2TanabeSuganoGap
  rw [show ((15 : ℝ) * 1 + 6 * 0) ^ 2 + 64 * 0 ^ 2 = 15 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Known answer: the upper branch at zero field is `15 B`. -/
example : d2TanabeSuganoUpper 1 0 = 15 := by
  rw [d2TanabeSuganoUpper, gap_at_zero_field]
  norm_num

/-- Non-vacuity and known answer: for the zero field the derived block has the root `E = 15`. -/
example : ((weakFieldBasisInv * d2Hamiltonian 0 0 1 * weakFieldBasis).submatrix ![4, 5] ![4, 5] -
    (15 : ℝ) • 1).det = 0 := by
  refine (tanabeSugano_t1g_levels_of_cubic_field 0 0 0 1 15 (by simp) (by simp) (by simp)
    (by simp)).2 (Or.inr ?_)
  rw [d2TanabeSuganoUpper, gap_at_zero_field]
  norm_num

end CoelestisTest.Inorganic.IC05
