import Coelestis.Elasticity.FlamantWeakBoundaryPointLoad
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# EA-64 · An explicit plane-strain displacement for the Flamant line load

For a homogeneous isotropic half-plane, take the upper-half-plane angle
centred at the inward normal. The resulting displacement has the classical
logarithmic normal surface trace away from the load. Its actual Cartesian
derivatives give the three native in-plane Flamant stresses under isotropic
plane-strain Hooke's law. The induced stress therefore carries the same
distributional boundary force on compactly supported virtual displacements.
The chosen additive displacement constants fix a gauge.
-/

namespace Coelestis.Elasticity

open MeasureTheory Set Filter
open scoped Topology

/-- Tangential displacement, with its angular term centred at the inward normal. -/
noncomputable def flamantDisplacementX (P μ ν x y : ℝ) : ℝ :=
  P / (2 * Real.pi * μ) * (-(1 - 2 * ν) * Real.arctan (x / y) + x * y / (x ^ 2 + y ^ 2))

/-- Inward normal displacement, with logarithmic reference length one. -/
noncomputable def flamantDisplacementY (P μ ν x y : ℝ) : ℝ :=
  P / (2 * Real.pi * μ) * (-(1 - ν) * Real.log (x ^ 2 + y ^ 2) - x ^ 2 / (x ^ 2 + y ^ 2))

/-- Cartesian Hooke stress (σ_xx, σ_xy, σ_yy) of the explicit
displacement, with zero out-of-plane strain. -/
noncomputable def flamantHookeStress (P μ ν x y : ℝ) : ℝ × ℝ × ℝ :=
  let ex := deriv (fun s => flamantDisplacementX P μ ν s y) x
  let ey := deriv (flamantDisplacementY P μ ν x) y
  let shear := deriv (flamantDisplacementX P μ ν x) y + deriv (fun s => flamantDisplacementY P μ ν s y) x
  let pressure := (2 * μ * ν / (1 - 2 * ν)) * (ex + ey)
  (2 * μ * ex + pressure, μ * shear, 2 * μ * ey + pressure)

/-- Work density of the actual plane-strain Hooke stress against a Cartesian
virtual displacement. -/
noncomputable def flamantHookeWorkDensity (P μ ν : ℝ) (vx vy : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  let s := flamantHookeStress P μ ν p.1 p.2
  s.1 * fderiv ℝ vx p (1, 0) + s.2.1 * fderiv ℝ vx p (0, 1) +
    (s.2.1 * fderiv ℝ vy p (1, 0) + s.2.2 * fderiv ℝ vy p (0, 1))


private lemma flamant_displacement_derivatives (P μ ν x y : ℝ) (hy : 0 < y) :
    let M := P / (2 * Real.pi * μ)
    let s := x ^ 2 + y ^ 2
    deriv (fun z => flamantDisplacementX P μ ν z y) x =
        M * (2 * ν * y / s - 2 * x ^ 2 * y / s ^ 2) ∧
    deriv (flamantDisplacementX P μ ν x) y =
        M * (2 * (1 - ν) * x / s - 2 * x * y ^ 2 / s ^ 2) ∧
    deriv (fun z => flamantDisplacementY P μ ν z y) x =
        M * (-(2 * (1 - ν) * x) / s - 2 * x / s + 2 * x ^ 3 / s ^ 2) ∧
    deriv (flamantDisplacementY P μ ν x) y =
        M * (-(2 * (1 - ν) * y) / s + 2 * x ^ 2 * y / s ^ 2) := by
  let s := x ^ 2 + y ^ 2
  let M := P / (2 * Real.pi * μ)
  have hs : s ≠ 0 := (show 0 < s by dsimp only [s]; positivity).ne'
  have ha : 1 + (x / y) ^ 2 ≠ 0 := by positivity
  have hXX : HasDerivAt (fun z => z ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hYY : HasDerivAt (fun z => x ^ 2 + z ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hSlopeX : HasDerivAt (fun z => z / y) (1 / y) x :=
    (hasDerivAt_id' x).div_const y
  have hSlopeY : HasDerivAt (fun z => x / z) (-x / y ^ 2) y := by
    have h := (hasDerivAt_const y x).fun_div (hasDerivAt_id' y) hy.ne'
    simpa only [zero_mul, mul_one, zero_sub] using h
  have hThetaX : HasDerivAt (fun z => Real.arctan (z / y)) (y / s) x := by
    refine ((Real.hasDerivAt_arctan (x / y)).comp x hSlopeX).congr_deriv ?_
    field_simp [hy.ne', ha, hs]
    ring
  have hThetaY : HasDerivAt (fun z => Real.arctan (x / z)) (-x / s) y := by
    refine ((Real.hasDerivAt_arctan (x / y)).comp y hSlopeY).congr_deriv ?_
    field_simp [hy.ne', ha, hs]
    ring
  have hRatX : HasDerivAt (fun z => z * y / (z ^ 2 + y ^ 2))
      ((y * s - x * y * (2 * x)) / s ^ 2) x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const y).fun_div hXX hs
  have hRatY : HasDerivAt (fun z => x * z / (x ^ 2 + z ^ 2))
      ((x * s - x * y * (2 * y)) / s ^ 2) y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul x).fun_div hYY hs
  have hSquareX : HasDerivAt (fun z => z ^ 2 / (z ^ 2 + y ^ 2))
      ((2 * x * s - x ^ 2 * (2 * x)) / s ^ 2) x := by
    have hPow : HasDerivAt (fun z => z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact hPow.fun_div hXX hs
  have hSquareY : HasDerivAt (fun z => x ^ 2 / (x ^ 2 + z ^ 2))
      (-(x ^ 2 * (2 * y)) / s ^ 2) y := by
    simpa only [zero_mul, zero_sub] using (hasDerivAt_const y (x ^ 2)).fun_div hYY hs
  have hUxX := (((hThetaX.const_mul (-(1 - 2 * ν))).fun_add hRatX).const_mul M).deriv
  have hUxY := (((hThetaY.const_mul (-(1 - 2 * ν))).fun_add hRatY).const_mul M).deriv
  have hUyX := ((((hXX.log hs).const_mul (-(1 - ν))).fun_sub hSquareX).const_mul M).deriv
  have hUyY := ((((hYY.log hs).const_mul (-(1 - ν))).fun_sub hSquareY).const_mul M).deriv
  change deriv (fun z => flamantDisplacementX P μ ν z y) x = _ at hUxX
  change deriv (flamantDisplacementX P μ ν x) y = _ at hUxY
  change deriv (fun z => flamantDisplacementY P μ ν z y) x = _ at hUyX
  change deriv (flamantDisplacementY P μ ν x) y = _ at hUyY
  dsimp only
  rw [hUxX, hUxY, hUyX, hUyY]
  dsimp only [M, s]
  have hRadius : x ^ 2 + y ^ 2 ≠ 0 := hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hRadius] <;> ring

/-- The actual Hooke stress of the displacement is the native Flamant stress
at every point in the open half-plane. -/
theorem flamant_displacement_hooke_stress (P μ ν x y : ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hy : 0 < y) :
    flamantHookeStress P μ ν x y =
      (flamantSigmaXX P x y, flamantSigmaXY P x y, flamantSigmaYY P x y) := by
  have hs : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hLame : 1 - 2 * ν ≠ 0 := by linarith
  obtain ⟨hxX, hyX, hxY, hyY⟩ := flamant_displacement_derivatives P μ ν x y hy
  unfold flamantHookeStress flamantSigmaXX flamantSigmaXY flamantSigmaYY
  rw [hxX, hyX, hxY, hyY]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hs, hμ.ne', hLame, Real.pi_ne_zero] <;> ring

/-- The actual generated Hooke stress has the same absolutely integrable
work and distributional boundary force. -/
theorem flamant_displacement_weak_boundary_load (P μ ν : ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (vx vy : ℝ × ℝ → ℝ)
    (hCx : ContDiff ℝ 1 vx) (hCy : ContDiff ℝ 1 vy)
    (hSx : HasCompactSupport vx) (hSy : HasCompactSupport vy) :
    IntegrableOn (flamantHookeWorkDensity P μ ν vx vy) (univ ×ˢ Ioi (0 : ℝ)) volume ∧
      (∫ p in univ ×ˢ Ioi (0 : ℝ), flamantHookeWorkDensity P μ ν vx vy p) = P * vy (0, 0) := by
  let H : Set (ℝ × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hH : MeasurableSet (H : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
  have hEq : EqOn (flamantStressWorkDensity P vx vy)
      (flamantHookeWorkDensity P μ ν vx vy) H := by
    intro p hp
    have hy : 0 < p.2 := hp.2
    unfold flamantStressWorkDensity flamantHookeWorkDensity
    rw [flamant_displacement_hooke_stress P μ ν p.1 p.2 hμ hν hy]
  obtain ⟨hInt, hLoad⟩ := flamant_half_plane_boundary_point_load P vx vy hCx hCy hSx hSy
  exact ⟨hInt.congr_fun hEq hH, (setIntegral_congr_fun hH hEq.symm).trans hLoad⟩

/-- Away from the load, the inward normal surface displacement has the
logarithmic half-plane compliance. -/
theorem flamant_displacement_normal_surface_trace (P μ ν x : ℝ) (hx : x ≠ 0) :
    Tendsto (flamantDisplacementY P μ ν x) (𝓝[>] (0 : ℝ))
      (𝓝 (P / (2 * Real.pi * μ) * (-(1 - ν) * Real.log (x ^ 2) - 1))) := by
  let s : ℝ → ℝ := fun y => x ^ 2 + y ^ 2
  have hs : ContinuousAt s 0 := by dsimp only [s]; fun_prop
  have hs0 : s 0 ≠ 0 := by simpa only [s, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using pow_ne_zero 2 hx
  have hLog : ContinuousAt (fun y => Real.log (s y)) 0 := hs.log hs0
  have hRat : ContinuousAt (fun y => x ^ 2 / s y) 0 := continuousAt_const.div hs hs0
  have hC : ContinuousAt (flamantDisplacementY P μ ν x) 0 :=
    ((hLog.const_mul (-(1 - ν))).sub hRat).const_mul (P / (2 * Real.pi * μ))
  have hVal : flamantDisplacementY P μ ν x 0 =
      P / (2 * Real.pi * μ) * (-(1 - ν) * Real.log (x ^ 2) - 1) := by
    simp only [flamantDisplacementY, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
      div_self (pow_ne_zero _ hx)]
  rw [← hVal]
  exact hC.tendsto.mono_left nhdsWithin_le_nhds

end Coelestis.Elasticity
