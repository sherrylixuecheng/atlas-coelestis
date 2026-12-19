import Coelestis.MaterialsResponse.EasyAxisSwitching

open Coelestis.MaterialsResponse

open Filter Topology Stoodfast.Materials.Magnetism

example : ∀ᶠ u in 𝓝[≠] (0 : ℝ), energy 1 1 1 1 0 Real.pi <
    energy 1 1 1 1 0 (Real.pi + u) :=
  easy_axis_antiparallel_stable (by norm_num) (by norm_num) (by norm_num)

example : ∀ᶠ u in 𝓝[≠] (0 : ℝ), energy 1 1 1 2 0 (Real.pi + u) <
    energy 1 1 1 2 0 Real.pi :=
  easy_axis_antiparallel_unstable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
