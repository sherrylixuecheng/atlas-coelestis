import GravBootstrap.Bounds

import Mathlib.Tactic

/-!
# QF-50 · Exact range of the first three even moments of a finite gravitational spectrum

Setting: the vendored `Spectrum D` with its coefficients `g0`, `g2`, `g4`, that is, finitely
many states
with `m² ≥ 1`, even spin and weight `≥ 0`. No crossing null constraints are imposed.

`grav_moment_region_iff`: a triple `(a, b, c)` is realized if and only if either all three are
zero, or `0 < a`, `b² ≤ a c`, `0 < b`, `2 c ≤ b`, and `2 c = b` forces `a = 2 b`. So the vendored
inequalities `g2² ≤ g0 g4` and `g4 ≤ g2 / 2` are sharp and, up to that boundary face, complete.

Proof idea: with `x = 1 / (2 m⁴) ∈ (0, 1/2]` and weight `w = 2 ρ / m²` the coefficients are the
moments
of order `0, 1, 2`. For the converse use one atom at `x = 1/2` and one at
`y = (b/2 - c) / (a/2 - b)`.

Catalogue id QF-50. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open GravBootstrap

/-- **QF-50 · Exact moment region for `(g0, g2, g4)`.** -/
theorem grav_moment_region_iff {D : ℕ} (a b c : ℝ) :
    (∃ S : Spectrum D, S.g0 = a ∧ S.g2 = b ∧ S.g4 = c) ↔
      (a = 0 ∧ b = 0 ∧ c = 0) ∨
        (0 < a ∧ 0 < b ∧ b ^ 2 ≤ a * c ∧ 2 * c ≤ b ∧ (2 * c = b → a = 2 * b)) := by
  sorry

end Coelestis.QuantumFieldTheory
