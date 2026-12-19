import Coelestis.SoftMatter.HelfrichRingTorus

set_option autoImplicit false

open Coelestis.SoftMatter

-- A ring torus has negative Gaussian curvature density on its inner equator.
example : ringTorusGaussian 3 1 Real.pi * (1 * (3 + 1 * Real.cos Real.pi)) = -1 := by
  rw [ring_torus_gaussian_area 3 1 Real.pi (by norm_num) (by norm_num), Real.cos_pi]

example : (∫ θ in (0 : ℝ)..(2 * Real.pi),
    (2 * Real.pi * 5) * (ringTorusGaussian 3 1 θ * (1 * (3 + 1 * Real.cos θ)))) = 0 :=
  ring_torus_gaussian_energy 3 1 5 (by norm_num) (by norm_num)
