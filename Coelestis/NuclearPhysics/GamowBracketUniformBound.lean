import Stoodfast.Fields.Nuclear.AlphaDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# NP-25 · Uniform bound for a dimensionless WKB barrier bracket

For the bracket B(x)=arccos(sqrt x)−sqrt(x(1−x)), use the sine chord and
tangent bounds on the first quadrant. For 0≤x≤1 the deficit π/2−B(x) lies
between sqrt x and (π/2+1)sqrt x. This is a finite-argument bound on the
mathematical integral kernel, supplementing the endpoint limit.
-/

namespace Coelestis.NuclearPhysics

open Stoodfast.Fields.Nuclear.AlphaDecay

/-- A uniform comparison of the WKB bracket deficit with √x on the whole unit interval. -/
theorem gamow_bracket_deficit_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.sqrt x ≤ Real.pi / 2 - bracket x ∧
      Real.pi / 2 - bracket x ≤ (Real.pi / 2 + 1) * Real.sqrt x := by
  let y := Real.sqrt x
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy1 : y ≤ 1 := by simpa [y] using Real.sqrt_le_sqrt hx'
  have hSin := Real.sin_arcsin (show -1 ≤ y by linarith) hy1
  have hArc0 := Real.arcsin_nonneg.mpr hy0
  have hl := Real.sin_le hArc0
  rw [hSin] at hl
  have hu := Real.mul_le_sin hArc0 (Real.arcsin_le_pi_div_two y)
  rw [hSin] at hu
  have hu' : Real.arcsin y ≤ Real.pi / 2 * y := by
    field_simp [Real.pi_ne_zero] at hu
    linarith
  have hs : Real.sqrt (x * (1 - x)) ≤ y := by
    apply Real.sqrt_le_sqrt
    nlinarith
  unfold bracket
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  change y ≤ _ ∧ _ ≤ _
  exact ⟨by linarith [Real.sqrt_nonneg (x * (1 - x))], by linarith⟩

end Coelestis.NuclearPhysics
