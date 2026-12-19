import Coelestis.AMOPhysics.FanoAffineContinuum

set_option autoImplicit false
open Coelestis.AMOPhysics Filter
open scoped Topology

/-- The affine density is strictly positive over this band. -/
example (u : ℝ) (hu : -1 ≤ u) : 0 < u + 2 := by linarith

/-- At band center the logarithmic part cancels, but the affine shift remains. -/
example : Tendsto (fun ε : ℝ => fanoAffineSelfEnergy (-1) 1 1 2 ((ε : ℂ) * Complex.I))
    (𝓝[>] 0) (𝓝 (-2 - ((Real.pi * 2 : ℝ) : ℂ) * Complex.I)) := by
  have h := fano_affine_self_energy_boundary (-1) 1 1 2 0 (by norm_num) (by norm_num)
  norm_num [fanoFlatShift] at h ⊢
  exact h
