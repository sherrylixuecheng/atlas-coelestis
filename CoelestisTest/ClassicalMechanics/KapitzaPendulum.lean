import Coelestis.ClassicalMechanics.KapitzaPendulum

/-!
# CM-28 tests

For unit mass, gravity and length, a pivot of amplitude 1/50 and angular
frequency 100 exceeds the averaged threshold. Increasing gravity to 2 gives
the boundary case with no strict upright minimum.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ClassicalMechanics.KapitzaPendulumTest

example : ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
    kapitzaPotential 1 1 1 (1 / 50) 100 0 < kapitzaPotential 1 1 1 (1 / 50) 100 θ :=
  (kapitza_upright_strict_min_iff (by norm_num)).mpr (by norm_num)

example : ¬ (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
    kapitzaPotential 1 2 1 (1 / 50) 100 0 < kapitzaPotential 1 2 1 (1 / 50) 100 θ) := by
  rw [kapitza_upright_strict_min_iff (by norm_num)]
  norm_num

example : kapitzaPotential 1 1 1 (1 / 50) 100 (Real.pi / 2) = 1 := by
  norm_num [kapitzaPotential]

example : deriv (kapitzaPotential 1 1 1 (1 / 50) 100) 0 = 0 := by
  simpa using (kapitza_potential_hasDerivAt 1 1 1 (1 / 50) 100 0).deriv

end Coelestis.ClassicalMechanics.KapitzaPendulumTest
