import Mathlib

/-!
# PP-14 · Concatenation of finite Pfaffian sign transitions

Record the sign reversal at each isolated crossing by a factor −1 and
each sign-preserving interval by 1. Composing these local factors yields
the endpoint sign ratio and identifies it with crossing parity.
The spectral origin of the local factors and the continuum index are
outside this finite concatenation theorem.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ParticlePhysics

/-- A sequence of prescribed sign transitions gives the product of crossing factors. -/
theorem su2_pfaffian_crossing_parity
    (flags : ℕ → Bool) (orientedSign : ℕ → ℤ)
    (hstep : ∀ k, orientedSign (k + 1) =
      ((-1 : ℤ) ^ (if flags k then 1 else 0 : ℕ)) * orientedSign k)
    (n : ℕ) :
    orientedSign n =
      (-1 : ℤ) ^ (∑ k ∈ Finset.range n, if flags k then 1 else 0 : ℕ) *
        orientedSign 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hstep n, ih, Finset.sum_range_succ, pow_add]
    ring

end Coelestis.ParticlePhysics
