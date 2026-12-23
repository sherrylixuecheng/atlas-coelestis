import Coelestis.AMOPhysics.FanoBandBoundary

/-! Tests for AM-52 (`FanoBandBoundary`, part of AM-28): a known-answer check of the subtracted
band shift and a non-vacuity witness for `fano_band_boundary` with the
non-constant band `g u = u` on `[-1, 1]`, whose secant slope is exactly 1. -/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
open Coelestis.AMOPhysics

/-- A flat band reduces to the flat-continuum shift. -/
example (a b x g : ℝ) : fanoBandShift a b x (fun _ => g) = fanoFlatShift a b g x := by
  simp [fanoBandShift]

/-- Known answer: a unit flat band centred in `[-1, 1]` has zero shift. -/
example : fanoBandShift (-1) 1 0 (fun _ => 1) = 0 := by
  norm_num [fanoBandShift, fanoFlatShift]

/-- Witness: the hypotheses hold together for `g u = u`, `x = 0`, `L = 1`. -/
example :
    Tendsto (fun r : ℝ => ∫ u in (-1 : ℝ)..1, (u : ℂ) / (((0 : ℝ) : ℂ) + (r : ℂ) * I - u))
      (𝓝[>] 0)
      (𝓝 ((fanoBandShift (-1) 1 0 (fun u => u) : ℂ) - ((Real.pi * (0 : ℝ) : ℝ) : ℂ) * I)) :=
  fano_band_boundary (-1) 1 0 1 (fun u => u) (by norm_num) (by norm_num) continuous_id
    zero_le_one (fun u _ => by simp)
