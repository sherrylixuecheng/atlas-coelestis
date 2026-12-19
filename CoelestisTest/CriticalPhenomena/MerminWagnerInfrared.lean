import Coelestis.CriticalPhenomena.MerminWagnerInfrared

/-!
# Two-dimensional Mermin–Wagner infrared bound tests

At unit stiffness, radius and mass, the radial integral is half of log 2.
The identically zero order parameter satisfies the infrared bound at a positive
stiffness, radius, and mass coefficient.
-/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

example : merminWagnerRadialIntegral 1 1 1 = Real.log 2 / 2 := by
  rw [merminWagnerRadialIntegral_eq 1 1 1 (by norm_num) (by norm_num)]
  norm_num [Real.log_one]

example : ∃ m : ℝ → ℝ,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), m h ^ 2 * merminWagnerRadialIntegral 1 1 h ≤ 1 := by
  refine ⟨fun _ => 0, Filter.Eventually.of_forall (fun h => ?_)⟩
  norm_num

end Coelestis.CriticalPhenomena
