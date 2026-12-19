import Mathlib

/-!
# EA-20 · Displacement traces across the Volterra cut

On the negative horizontal semi-axis the polar angle is represented by
arctan(y/x) plus π above the cut and minus π below. With the classical
isotropic plane-strain edge displacement on this chart, the longitudinal
traces are ±b/2 and the transverse displacement is continuous. Thus the
displacement jump is exactly the directed Burgers vector. The starting
displacement formula is supplied by the plane-strain model; deriving its
stress tensor from Hooke's law is separate.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open Filter
open scoped Topology

/-- Horizontal component of edge displacement in the negative-x chart. -/
noncomputable def edgeDisplacementX (b ν x y : ℝ) : ℝ :=
  b / (2 * Real.pi) * (Real.arctan (y / x) + (if 0 ≤ y then Real.pi else -Real.pi) +
    x * y / (2 * (1 - ν) * (x ^ 2 + y ^ 2)))

/-- Vertical component of the same displacement. -/
noncomputable def edgeDisplacementY (b ν x y : ℝ) : ℝ :=
  -b / (2 * Real.pi) * ((1 - 2 * ν) / (4 * (1 - ν)) * Real.log (x ^ 2 + y ^ 2) +
    (x ^ 2 - y ^ 2) / (4 * (1 - ν) * (x ^ 2 + y ^ 2)))

/-- The upper trace minus the lower trace equals (b,0). -/
theorem edge_displacement_burgers_jump (b ν x : ℝ) (hx : x < 0) (hν : ν < 1) :
    Tendsto (edgeDisplacementX b ν x) (𝓝[>] 0) (𝓝 (b / 2)) ∧
      Tendsto (edgeDisplacementX b ν x) (𝓝[<] 0) (𝓝 (-b / 2)) ∧
      ContinuousAt (edgeDisplacementY b ν x) 0 := by
  have hx0 : x ≠ 0 := hx.ne
  have hν0 : 0 < 1 - ν := sub_pos.mpr hν
  have hR (y : ℝ) : 0 < x ^ 2 + y ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx0) (sq_nonneg y)
  have hSq : Continuous (fun y : ℝ => x ^ 2 + y ^ 2) := by fun_prop
  have hRatio : Continuous (fun y : ℝ => x * y / (2 * (1 - ν) * (x ^ 2 + y ^ 2))) :=
    (continuous_id.const_mul x).div (hSq.const_mul _)
      (fun y => mul_ne_zero (by positivity) (hR y).ne')
  have hAngle : Continuous (fun y : ℝ => Real.arctan (y / x)) :=
    Real.continuous_arctan.comp (continuous_id.div_const x)
  have hSmooth (s : ℝ) : Continuous
      (fun y : ℝ => b / (2 * Real.pi) * (Real.arctan (y / x) + s +
        x * y / (2 * (1 - ν) * (x ^ 2 + y ^ 2)))) :=
    ((hAngle.add continuous_const).add hRatio).const_mul _
  constructor
  · have h := ((hSmooth Real.pi).continuousAt.continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    have hval : b / (2 * Real.pi) * Real.pi = b / 2 := by
      field_simp [Real.pi_ne_zero]
    simp only [zero_div, Real.arctan_zero, zero_add, mul_zero, add_zero, hval] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with y hy
    simp [edgeDisplacementX, le_of_lt (Set.mem_Ioi.mp hy)]
  constructor
  · have h := ((hSmooth (-Real.pi)).continuousAt.continuousWithinAt
      (s := Set.Iio (0 : ℝ)) (x := (0 : ℝ))).tendsto
    have hval : b / (2 * Real.pi) * (-Real.pi) = -b / 2 := by
      field_simp [Real.pi_ne_zero]
    simp only [zero_div, Real.arctan_zero, zero_add, mul_zero, add_zero, hval] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (0 : ℝ))] with y hy
    simp [edgeDisplacementX, not_le_of_gt (Set.mem_Iio.mp hy)]
  · have hLog : ContinuousAt (fun y : ℝ => Real.log (x ^ 2 + y ^ 2)) 0 := by
      have hs : ContinuousAt (fun y : ℝ => x ^ 2 + y ^ 2) 0 := hSq.continuousAt
      exact (Real.continuousAt_log (hR 0).ne').comp' (f := fun y : ℝ => x ^ 2 + y ^ 2) hs
    have hCorr : Continuous (fun y : ℝ => (x ^ 2 - y ^ 2) /
        (4 * (1 - ν) * (x ^ 2 + y ^ 2))) :=
      (continuous_const.sub (continuous_id.pow 2)).div (hSq.const_mul (4 * (1 - ν)))
        (fun y => mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hν0.ne') (hR y).ne')
    exact ((hLog.const_mul _).add hCorr.continuousAt).const_mul _

end Coelestis.Elasticity
