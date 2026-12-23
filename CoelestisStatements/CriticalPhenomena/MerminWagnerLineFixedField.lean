import Mathlib

/-!
# CP-11 · One-dimensional mesh estimate at fixed positive field

For a fixed mass `b > 0`, count all lattice momenta up to `√b`.
Each contributes at least `1/(2b)`. As soon as the mesh is at most
`√b/2`, the total normalized contribution is at least `1/(4√b)`.
This yields a volume-uniform squared-magnetization bound compatible
with sending the mesh to zero before sending the field to zero, once
the finite-volume spin inequality is supplied.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

/-- One-sided normalized one-dimensional lattice resolvent sum. -/
noncomputable def merminWagnerLineResolvent (N : ℕ) (q b : ℝ) : ℝ :=
  q * ∑ j ∈ Finset.Icc 1 N, (b + 2 * (1 - Real.cos (q * j)))⁻¹

/-- The fixed-field infrared estimate is uniform in sufficiently fine meshes. -/
theorem merminWagner_line_fixed_field_lower (N : ℕ) (q b : ℝ)
    (hq : 0 < q) (hb : 0 < b) (hfine : q ≤ Real.sqrt b / 2)
    (hcutoff : Real.sqrt b ≤ q * N) :
    (4 * Real.sqrt b)⁻¹ ≤ merminWagnerLineResolvent N q b := by
  sorry

/-- The model's finite-volume infrared inequality implies a fourth-root
magnetization bound uniform over sufficiently fine meshes at fixed field. -/
theorem merminWagner_line_fixed_field_order (N : ℕ) (q b m K : ℝ)
    (hq : 0 < q) (hb : 0 < b) (hfine : q ≤ Real.sqrt b / 2)
    (hcutoff : Real.sqrt b ≤ q * N)
    (hIR : m ^ 2 * merminWagnerLineResolvent N q b ≤ K) :
    m ^ 2 ≤ 4 * K * Real.sqrt b := by
  sorry

end Coelestis.CriticalPhenomena
