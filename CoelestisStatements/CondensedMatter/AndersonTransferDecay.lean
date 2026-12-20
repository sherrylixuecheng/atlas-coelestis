import Mathlib

/-!
# CD-07 · Conditional transfer-matrix decay on a one-dimensional forbidden half-line

This is a scope-closed deterministic result.  The site potential is an arbitrary real
sequence, and the transfer recurrence is assumed explicitly.  A uniform forbidden-region
inequality and decay of the chosen solution at infinity imply an exponential bound.  No
randomness, ergodicity, Lyapunov exponent, spectral theorem, or almost-sure localization
claim is included.
-/

set_option autoImplicit false
open Filter
open scoped Topology Matrix
namespace Coelestis.CondensedMatter

def anderson_transfer (V : ℕ → ℝ) (E : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E - V n, -1; 1, 0]

theorem anderson_transfer_decay_conditional
    (V u : ℕ → ℝ) (E r : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hzero : Tendsto u atTop (𝓝 0)) :
    (∀ n, |u n| ≤ |u 0| * r ^ n) := by
  sorry
end Coelestis.CondensedMatter
