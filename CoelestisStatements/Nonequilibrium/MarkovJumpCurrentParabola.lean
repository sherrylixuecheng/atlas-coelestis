import CoelestisStatements.Nonequilibrium.MarkovJumpUniformization

/-!
# NE-16 · Quadratic bound for current fluctuations

For a finite continuous-time generator with a positive stationary law, reciprocal support and an
antisymmetric current increment, the log MGF per unit time is bounded below by a parabola. Its
Legendre–Fenchel transform is consequently bounded above by the entropy-production parabola.
The transform here is of the actual finite-time log MGF. Identification of an asymptotic
transform with an empirical-current large-deviation rate function requires a separate theorem.

The proof uses the hyperbolic cosine inequality for each reciprocal edge, stationarity to cancel
logarithmic gradients, the backward tilted evolution, and Jensen's inequality.

Catalogue id: NE-16. Compare the asymptotic bound in Gingrich et al.,
[PRL 116, 120601 (2016)](https://arxiv.org/html/1512.02212), Eq. (4).
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Set

namespace Coelestis.Nonequilibrium

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The log MGF of the stationary uniformized current satisfies the quadratic lower bound. -/
theorem markov_jump_current_log_mgf_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T θ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T)
    (hσ : 0 < markovEntropyRate Q π) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    T * (θ * j + θ ^ 2 * j ^ 2 / markovEntropyRate Q π) ≤
      Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) := by
  sorry

/-- Upper bound on the convex dual of the log MGF per unit time, at every current value. -/
theorem markov_jump_current_convex_dual_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T a : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 < T)
    (hσ : 0 < markovEntropyRate Q π)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    sSup (Set.range fun θ : ℝ =>
      θ * a - Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T) ≤
      markovEntropyRate Q π * (a - j) ^ 2 / (4 * j ^ 2) := by
  sorry

end Coelestis.Nonequilibrium
