import CoelestisStatements.Nonequilibrium.MarkovJumpCurrentParabola
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# NE-16 · Parabolic bound for the limiting current convex dual

For an irreducible generator the scaled log MGF of the current converges. The Perron
eigenline of the positive tilted semigroup at time one is invariant under the tilted
generator. Comparison with its positive eigenvector yields the limit for every initial
probability law. For a positive stationary law, reciprocal support and nonzero mean current,
the finite-time parabola passes to this limit and bounds its convex dual. Identification
with the empirical-current large-deviation rate function requires a probabilistic theorem.

Catalogue id: NE-16. See [Gingrich et al. (2016)](https://arxiv.org/html/1512.02212), Eq. (4).
-/

set_option autoImplicit false

open scoped BigOperators Matrix Topology
open Filter

namespace Coelestis.Nonequilibrium

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pointwise limits of the scaled log MGF retain the stationary current parabola. -/
theorem markov_jump_current_scaled_limit_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ θ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hσ : 0 < markovEntropyRate Q π)
    (limit : ℝ)
    (hLimit : Tendsto
      (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
      atTop (𝓝 limit)) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    θ * j + θ ^ 2 * j ^ 2 / markovEntropyRate Q π ≤ limit := by
  sorry

/-- For a genuine pointwise scaled log MGF limit, its convex dual obeys the entropy parabola. -/
theorem markov_jump_current_asymptotic_convex_dual_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ a : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hσ : 0 < markovEntropyRate Q π)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) (cgf : ℝ → ℝ)
    (hLimit : ∀ θ : ℝ, Tendsto
      (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
      atTop (𝓝 (cgf θ))) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    sSup (Set.range fun θ : ℝ => θ * a - cgf θ) ≤
      markovEntropyRate Q π * (a - j) ^ 2 / (4 * j ^ 2) := by
  sorry

/-- The scaled log MGF converges to the tilted generator's eigenvalue with a positive right
eigenvector, for every initial probability law. -/
theorem markov_jump_current_scaled_log_mgf_tendsto
    (Q : Matrix V V ℝ) (μ : V → ℝ) (d : V → V → ℝ) (Λ θ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hμ : ∀ x, 0 ≤ μ x) (hNorm : ∑ x, μ x = 1)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) :
    ∃ eig : ℝ, (∃ v : V → ℝ, (∀ x, 0 < v x) ∧
      tiltedGenerator Q d θ *ᵥ v = eig • v) ∧
      Tendsto (fun T =>
        Real.log (jumpCurrentExpect Q μ d Λ T (fun s => Real.exp (θ * s))) / T)
        atTop (𝓝 eig) := by
  sorry

/-- The actual pointwise scaled log MGF exists and its convex dual satisfies the stationary
current parabola at every current value. -/
theorem markov_jump_current_limiting_dual_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hPos : ∀ x, 0 < π x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hσ : 0 < markovEntropyRate Q π)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    ∃ cgf : ℝ → ℝ,
      (∀ θ : ℝ, Tendsto
        (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
        atTop (𝓝 (cgf θ))) ∧
      ∀ a : ℝ, sSup (Set.range fun θ : ℝ => θ * a - cgf θ) ≤
        markovEntropyRate Q π * (a - j) ^ 2 / (4 * j ^ 2) := by
  sorry

end Coelestis.Nonequilibrium
