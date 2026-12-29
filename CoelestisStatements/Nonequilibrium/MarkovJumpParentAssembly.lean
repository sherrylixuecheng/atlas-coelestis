import CoelestisStatements.Nonequilibrium.MarkovJumpUniformization

/-!
# NE-16 · Uncertainty relation for the stationary uniformized jump current

On a finite state space, let `Q` be an irreducible generator with reciprocal positive rates,
`π` a normalized stationary vector, and `d` an antisymmetric current increment. At any positive
uniformization rate `Λ` at least as large as every escape rate, `I + Q/Λ` is a stochastic
matrix with the strictly positive stationary law `π`. At any time `T ≥ 0`, the tilted
semigroup gives the moment generating function of the Poisson-uniformized current. When the
mean is nonzero and total entropy production is positive, its variance divided by the
squared mean is at least `2 / (T σ)`.

The proof uses uniqueness of the stationary vector for positivity, the escape bound for the
skeleton diagonal, and the uniformized counting-statistics and uncertainty theorems for the
current. The calculation is for the uniformized representation, without constructing a
probability measure on continuous-time trajectory space.

Catalogue id: NE-16.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset

namespace Coelestis.Nonequilibrium

/-- The stationary stochastic skeleton realizes the tilted MGF and the finite-time TUR
for the same irreducible Markov jump current. -/
theorem markov_jump_uniformized_stationary_tur {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hEsc : ∀ x, -Q x x ≤ Λ) (hT : 0 ≤ T) :
    (∀ x, 0 < π x) ∧
    (∀ x y, 0 ≤ uniformizedKernel Q Λ x y) ∧
    (∀ x, ∑ y, uniformizedKernel Q Λ x y = 1) ∧
    (∀ y, ∑ x, π x * uniformizedKernel Q Λ x y = π y) ∧
    (∀ θ : ℝ, jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s)) =
      π ⬝ᵥ (markovSemigroup (tiltedGenerator Q d θ) T *ᵥ fun _ => 1)) ∧
    (jumpCurrentMean Q π d Λ T ≠ 0 → 0 < T * markovEntropyRate Q π →
      2 / (T * markovEntropyRate Q π) ≤
        jumpCurrentVariance Q π d Λ T / jumpCurrentMean Q π d Λ T ^ 2) := by
  sorry

end Coelestis.Nonequilibrium
