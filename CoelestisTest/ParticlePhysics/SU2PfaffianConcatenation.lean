import Coelestis.ParticlePhysics.SU2PfaffianConcatenation

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ParticlePhysics

example (s : ℕ → ℤ) (h : ∀ k, s (k + 1) = -s k) : s 2 = s 0 := by
  have hs := su2_pfaffian_crossing_parity (fun _ => true) s
    (fun k => by simpa using h k) 2
  norm_num [Finset.sum_range_succ] at hs
  exact hs

end Coelestis.ParticlePhysics
