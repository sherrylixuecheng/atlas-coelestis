import CoelestisStatements.Elasticity.DislocationPileUpExistence
import PhyslibAlpha.Mathematics.SpecialFunctions.Laguerre
import Mathlib.Algebra.Polynomial.Roots

/-!
# EA-13 · Laguerre characterization of the finite pile-up

For positive reciprocal coefficient A and applied driving stress τ, use
the existing strictly ordered discrete equilibrium with its first site
pinned. Removing the pinned factor and using distances 2τ(xᵢ−x₀)/A,
the monic position polynomial equals (−1)ⁿ n! times the generalized
Laguerre polynomial L_n^(1). The finite reciprocal force at each mobile
site yields the Laguerre differential relation there. The relation has
degree less than n and vanishes at n distinct sites, so it holds as a
polynomial identity. Its monic solution is unique, giving the equality
with the vendored polynomial.

The result describes the unique finite equilibrium and all its scaled
positive real roots. Selection of the count for a grain size and the
discrete-to-continuum limit remain separate.
-/

set_option autoImplicit false
open Polynomial

namespace Coelestis.Elasticity

/-- Dimensionless position of a mobile dislocation measured from the pin. -/
noncomputable def pileUpScaledPosition {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ) (i : Fin n) : ℝ :=
  (2 * τ / A) * (x i.succ - x 0)

/-- The monic polynomial of the scaled mobile coordinates. -/
noncomputable def pileUpPositionPolynomial {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ) :
    ℝ[X] :=
  ∏ i : Fin n, (X - C (pileUpScaledPosition x A τ i))

/-- The actual finite equilibrium position polynomial is the monic normalization
of the generalized Laguerre polynomial with parameter 1. -/
theorem discretePileUp_position_polynomial_laguerre {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (hbal : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    pileUpPositionPolynomial x A τ =
      C ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * PhyslibAlpha.laguerre n 1 := by
  sorry

/-- The unique finite equilibrium has all the real roots of L_n^(1) as its
scaled mobile positions, and each such root is positive. -/
theorem discretePileUp_laguerre_roots_existsUnique (n : ℕ) (p A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) :
    ∃! x : Fin (n + 1) → ℝ,
      x 0 = p ∧ StrictMono x ∧
        (∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) ∧
        ∀ z : ℝ, (PhyslibAlpha.laguerre n 1).eval z = 0 ↔
          0 < z ∧ ∃ i : Fin n, z = pileUpScaledPosition x A τ i := by
  sorry

end Coelestis.Elasticity
