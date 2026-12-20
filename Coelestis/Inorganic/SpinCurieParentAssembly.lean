import Coelestis.Inorganic.SpinOnlyMagneticMoment
set_option autoImplicit false
open Filter Asymptotics Set
open scoped Topology
namespace Coelestis.Inorganic
open Stoodfast.Physics.StatMech.Paramagnet
/-- Human reference: Curie's law for spin-only paramagnets; see Van Vleck,
https://doi.org/10.1098/rspa.1932.0094. -/
theorem spin_curie_parent_assembly (n : ℕ) (ρ : ℝ) {μB kB T : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hμB : 0 ≤ μB) (hμB_ne : μB ≠ 0) :
    Tendsto (fun B => ρ * meanMoment n 2 μB B (1 / (kB * T)) / B)
      (𝓝[≠] 0)
      (𝓝 (ρ * (Real.sqrt ((n : ℝ) * (n + 2)) * μB) ^ 2 / (3 * kB * T))) :=
  spin_only_curie_weak_field n ρ hkB hT hμB hμB_ne
end Coelestis.Inorganic
