import Coelestis.AMOPhysics.FanoBandBoundary

open Coelestis.AMOPhysics

example (a b x g : ℝ) : fanoBandShift a b x (fun _ => g) = fanoFlatShift a b g x := by
  simp [fanoBandShift]

example (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |(1 + u^2) - (1 + (0 : ℝ)^2)| ≤ 1 * |0 - u| := by
  have h := abs_le.mpr hu
  simpa [sq, abs_mul] using mul_le_mul_of_nonneg_left h (abs_nonneg u)
