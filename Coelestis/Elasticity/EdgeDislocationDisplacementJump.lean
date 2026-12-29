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

/-! ## Single-cut Volterra displacement (EA-20, EA-55) -/

open Filter
open scoped Topology

/-- Polar angle of (x, y): the principal argument in (−π, π], with its single
branch cut on the negative x-axis, where it takes the value π. -/
noncomputable def edgeAngle (x y : ℝ) : ℝ :=
  Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)

/-- Horizontal component of the Volterra edge displacement, cut on the negative x-axis. -/
noncomputable def edgeDisplacementX_singleCut (b ν x y : ℝ) : ℝ :=
  b / (2 * Real.pi) * (edgeAngle x y + x * y / (2 * (1 - ν) * (x ^ 2 + y ^ 2)))

private theorem edge_point_continuous (x : ℝ) :
    Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := by
  fun_prop

/-- The upper trace minus the lower trace equals (b,0). -/
theorem edge_displacement_burgers_jump_singleCut (b ν x : ℝ) (hx : x < 0) (hν : ν < 1) :
    Tendsto (edgeDisplacementX_singleCut b ν x) (𝓝[>] 0) (𝓝 (b / 2)) ∧
      Tendsto (edgeDisplacementX_singleCut b ν x) (𝓝[<] 0) (𝓝 (-b / 2)) ∧
      ContinuousAt (edgeDisplacementY b ν x) 0 := by
  have hx0 : x ≠ 0 := hx.ne
  have hν0 : 0 < 1 - ν := sub_pos.mpr hν
  have hR (y : ℝ) : 0 < x ^ 2 + y ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx0) (sq_nonneg y)
  have hSq : Continuous (fun y : ℝ => x ^ 2 + y ^ 2) := by fun_prop
  have hRatio : Continuous (fun y : ℝ => x * y / (2 * (1 - ν) * (x ^ 2 + y ^ 2))) :=
    (continuous_id.const_mul x).div (hSq.const_mul _)
      (fun y => mul_ne_zero (by positivity) (hR y).ne')
  have hRatio0 : Tendsto (fun y : ℝ => x * y / (2 * (1 - ν) * (x ^ 2 + y ^ 2)))
      (𝓝 0) (𝓝 0) := by
    simpa using hRatio.tendsto 0
  set z : ℂ := (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I with hz
  have hzre : z.re < 0 := by simpa [hz] using hx
  have hzim : z.im = 0 := by simp [hz]
  have hcont := (edge_point_continuous x).tendsto (0 : ℝ)
  have hval (s : ℝ) : b / (2 * Real.pi) * (s * Real.pi + 0) = s * b / 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  constructor
  · have hmaps : Tendsto (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝[{ w : ℂ | 0 ≤ w.im }] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun y hy => by
          simpa using le_of_lt (Set.mem_Ioi.mp hy)⟩
    have hArg := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hzre hzim).comp
      hmaps
    have h := ((hArg.add (hRatio0.mono_left nhdsWithin_le_nhds)).const_mul (b / (2 * Real.pi)))
    have h1 := hval 1
    simp only [one_mul] at h1
    rw [h1] at h
    exact h
  constructor
  · have hmaps : Tendsto (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (𝓝[<] 0)
        (𝓝[{ w : ℂ | w.im < 0 }] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun y hy => by
          simpa using Set.mem_Iio.mp hy⟩
    have hArg := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hzre hzim).comp
      hmaps
    have h := ((hArg.add (hRatio0.mono_left nhdsWithin_le_nhds)).const_mul (b / (2 * Real.pi)))
    have h1 := hval (-1)
    rw [show (-1 : ℝ) * Real.pi = -Real.pi by ring, show (-1 : ℝ) * b / 2 = -b / 2 by ring] at h1
    rw [h1] at h
    exact h
  · have hLog : ContinuousAt (fun y : ℝ => Real.log (x ^ 2 + y ^ 2)) 0 := by
      have hs : ContinuousAt (fun y : ℝ => x ^ 2 + y ^ 2) 0 := hSq.continuousAt
      exact (Real.continuousAt_log (hR 0).ne').comp' (f := fun y : ℝ => x ^ 2 + y ^ 2) hs
    have hCorr : Continuous (fun y : ℝ => (x ^ 2 - y ^ 2) /
        (4 * (1 - ν) * (x ^ 2 + y ^ 2))) :=
      (continuous_const.sub (continuous_id.pow 2)).div (hSq.const_mul (4 * (1 - ν)))
        (fun y => mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hν0.ne') (hR y).ne')
    exact ((hLog.const_mul _).add hCorr.continuousAt).const_mul _

/-- Off the cut (0 < x or y ≠ 0) both displacement components are jointly
continuous; in particular the displacement has no jump across the positive x-axis. -/
theorem edge_displacement_continuousAt_off_cut (b ν x y : ℝ) (hν : ν < 1)
    (hcut : 0 < x ∨ y ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => edgeDisplacementX_singleCut b ν p.1 p.2) (x, y) ∧
      ContinuousAt (fun p : ℝ × ℝ => edgeDisplacementY b ν p.1 p.2) (x, y) := by
  have hν0 : 1 - ν ≠ 0 := (sub_pos.mpr hν).ne'
  have hR : x ^ 2 + y ^ 2 ≠ 0 := by
    rcases hcut with h | h
    · exact (add_pos_of_pos_of_nonneg (pow_pos h 2) (sq_nonneg y)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero h)).ne'
  have hSq : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (x, y) := by fun_prop
  have hPt : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (x, y) := by
    fun_prop
  have hSlit : (x : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simpa using hcut
  have hAngle : ContinuousAt (fun p : ℝ × ℝ => edgeAngle p.1 p.2) (x, y) := by
    unfold edgeAngle
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hSlit) hPt
  have hD2 : ContinuousAt (fun p : ℝ × ℝ => 2 * (1 - ν) * (p.1 ^ 2 + p.2 ^ 2)) (x, y) :=
    hSq.const_mul _
  have hD4 : ContinuousAt (fun p : ℝ × ℝ => 4 * (1 - ν) * (p.1 ^ 2 + p.2 ^ 2)) (x, y) :=
    hSq.const_mul _
  have hD2ne : 2 * (1 - ν) * (x ^ 2 + y ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hν0) hR
  have hD4ne : 4 * (1 - ν) * (x ^ 2 + y ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero four_ne_zero hν0) hR
  have hNumX : ContinuousAt (fun p : ℝ × ℝ => p.1 * p.2) (x, y) := by fun_prop
  have hNumY : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) (x, y) := by fun_prop
  have hLog : ContinuousAt (fun p : ℝ × ℝ => Real.log (p.1 ^ 2 + p.2 ^ 2)) (x, y) :=
    ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hR) hSq
  have hX : ContinuousAt (fun p : ℝ × ℝ => b / (2 * Real.pi) * (edgeAngle p.1 p.2 +
      p.1 * p.2 / (2 * (1 - ν) * (p.1 ^ 2 + p.2 ^ 2)))) (x, y) :=
    (hAngle.add (hNumX.div hD2 hD2ne)).const_mul _
  have hY : ContinuousAt (fun p : ℝ × ℝ => -b / (2 * Real.pi) *
      ((1 - 2 * ν) / (4 * (1 - ν)) * Real.log (p.1 ^ 2 + p.2 ^ 2) +
        (p.1 ^ 2 - p.2 ^ 2) / (4 * (1 - ν) * (p.1 ^ 2 + p.2 ^ 2)))) (x, y) :=
    ((hLog.const_mul _).add (hNumY.div hD4 hD4ne)).const_mul _
  exact ⟨hX, hY⟩

end Coelestis.Elasticity
