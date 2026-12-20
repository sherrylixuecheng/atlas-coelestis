import CoelestisStatements.Inorganic.SpinOnlyMagneticMoment
import Mathlib
set_option autoImplicit false
open Filter Asymptotics Set
open scoped Topology
namespace Coelestis.Inorganic
open Stoodfast.Physics.StatMech.Paramagnet
theorem spin_curie_parent_assembly (n : ℕ) (ρ : ℝ) {μB kB T : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hμB : 0 ≤ μB) (hμB_ne : μB ≠ 0) :
    Tendsto (fun B => ρ * meanMoment n 2 μB B (1 / (kB * T)) / B)
      (𝓝[≠] 0)
      (𝓝 (ρ * (Real.sqrt ((n : ℝ) * (n + 2)) * μB) ^ 2 / (3 * kB * T))) := by
  exact spin_only_curie_weak_field n ρ hkB hT hμB hμB_ne
end Coelestis.Inorganic
