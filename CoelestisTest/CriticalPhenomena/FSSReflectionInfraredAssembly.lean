import Coelestis.CriticalPhenomena.FSSReflectionInfraredAssembly

open Matrix
open scoped BigOperators Matrix
open Coelestis.CriticalPhenomena

example (ι κ : Type*) [Fintype ι] [Fintype κ] (S : Finset κ) (J : κ → ℝ)
    (u : κ → ι → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (a : ι → ℝ) :
    0 ≤ a ⬝ᵥ ((Matrix.of fun i j =>
      Real.exp (∑ k ∈ S, J k * (u k i * u k j))) *ᵥ a) := by
  exact fss_reflection_quadratic_nonneg S J hJ u a

example : (0 : ℝ) - ((0 : ℝ) / 1) ≤ 0 := by norm_num
