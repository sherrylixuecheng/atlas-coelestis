import Coelestis.ParticlePhysics.SU2PfaffianConcatenation

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ParticlePhysics

example (s : ℕ → ℤ) (h : ∀ k, s (k + 1) = -s k) : s 2 = s 0 := by
  have hs := su2_pfaffian_crossing_parity (fun _ => true) s
    (fun k => by simpa using h k) 2
  norm_num [Finset.sum_range_succ] at hs
  exact hs

/-- Mixed crossing flags: a sign flip at every even step. Over five steps there are three flips
(`k = 0, 2, 4`), so the oriented sign is reversed: `s 5 = −s 0`. -/
example (s : ℕ → ℤ)
    (h : ∀ k, s (k + 1) = (-1 : ℤ) ^ (if decide (k % 2 = 0) then 1 else 0 : ℕ) * s k) :
    s 5 = -s 0 := by
  have hs := su2_pfaffian_crossing_parity (fun k => decide (k % 2 = 0)) s h 5
  norm_num [Finset.sum_range_succ] at hs
  have hCard : ((Finset.range 5).filter fun x => x % 2 = 0).card = 3 := by decide
  rw [hCard] at hs
  rw [hs]
  ring

end Coelestis.ParticlePhysics
