import CoelestisStatements.GeneralRelativity.SchwarzschildRadialRadarAssembly

/-!
# GR-20 · A radial radar echo between the exterior radii three and four

At mass one, the affine duration of each leg is one, and the coordinate delay is
`2(1 + 2 log 2)`. Both legs are actual exterior affine null segments. The proper
duration on the static observer's clock at radius four carries the factor `√(1/2)`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.GeneralRelativity

example :
    ∃ qIn vIn aIn qOut vOut aOut : ℝ → Fin 4 → ℝ,
      SchwarzschildRadialNullSegment 1 1 qIn vIn aIn ∧
      SchwarzschildRadialNullSegment 1 1 qOut vOut aOut ∧
      qIn 1 = qOut 0 ∧ qOut 0 1 = 3 ∧ qOut 1 0 = 2 * (1 + 2 * Real.log 2) ∧
      staticProperTime (-(1 / 2 : ℝ)) (qOut 1 0 - qIn 0 0) =
        √(1 / 2 : ℝ) * (2 * (1 + 2 * Real.log 2)) := by
  obtain ⟨qIn, vIn, aIn, qOut, vOut, aOut, hIn, hOut, _, hReflect, hRadius, hTime, hClock⟩ :=
    schwarzschild_radial_radar_echo (M := 1) (rInner := 3) (rOuter := 4)
      (by norm_num) (by norm_num) (by norm_num)
  norm_num at hIn hOut hReflect hRadius hTime hClock
  refine ⟨qIn, vIn, aIn, qOut, vOut, aOut, hIn, hOut, hReflect, hRadius, ?_, ?_⟩
  · have hCoordinate := congrFun hTime (0 : Fin 4)
    simpa using hCoordinate
  · simpa only [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)), Real.sqrt_one, one_div, Real.sqrt_inv] using hClock

end Coelestis.GeneralRelativity
