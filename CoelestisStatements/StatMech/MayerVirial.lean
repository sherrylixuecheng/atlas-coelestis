import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# SM-16 · The quadratic and cubic Mayer virial coefficients

On a finite site space let `f i j` be the real Mayer bond between two particle labels placed
at sites `i` and `j`. Allow coincident sites. The bond is symmetric and has a constant row
sum, as on a finite translation-invariant lattice. A root label is placed at a fixed site
and each remaining label is summed over the sites with counting measure. These rooted
weights equal per-site graph sums when the bonds are translation invariant on a periodic lattice.

For three labels, the connected graphs are three trees and a triangle. Summing independently
over the leaves of each tree gives the square of the rooted edge weight. The pressure's
activity coefficients are the connected weights divided by `2!` and `3!`. Substituting the
corresponding density polynomial into the proposed density expansion and checking equality
modulo activity to the fourth power proves that the trees cancel. The remaining density
coefficients are minus one half of the edge and minus one third of the triangle.

This calculation ends at degree three. The general biconnected-graph formula, continuum
integrals, convergence and the thermodynamic limit are outside the scope.
See Jansen, Tate, Tsagkarogiannis and Ueltschi, *Multispecies Virial Expansions*,
Theorem 3.1 and §4 (arXiv:1304.2199), for the graph expansion and its normalization.
-/

namespace Coelestis.StatMech

open scoped BigOperators Polynomial
open Polynomial

variable {S : Type*} [Fintype S]

/-- Rooted weight of the two-label connected Mayer graph. -/
noncomputable def mayerEdgeWeight (f : S → S → ℝ) (root : S) : ℝ :=
  ∑ j, f root j

/-- Rooted weight of the triangle, the three-label biconnected graph. -/
noncomputable def mayerTriangleWeight (f : S → S → ℝ) (root : S) : ℝ :=
  ∑ j, ∑ k, f root j * f root k * f j k

/-- Sum of the four rooted connected Mayer graph weights on three labels. -/
noncomputable def mayerConnectedWeight₃ (f : S → S → ℝ) (root : S) : ℝ :=
  ∑ j, ∑ k, (f root j * f root k + f root j * f j k +
    f root k * f j k + f root j * f root k * f j k)

/-- **SM-16.1.** Each of the three rooted trees has weight equal to the squared edge
weight. Here `hRow` is the constant-row-sum property. -/
theorem mayerConnectedWeight₃_eq (f : S → S → ℝ) (root : S)
    (hSymm : ∀ i j, f i j = f j i)
    (hRow : ∀ i, mayerEdgeWeight f i = mayerEdgeWeight f root) :
    mayerConnectedWeight₃ f root =
      3 * mayerEdgeWeight f root ^ 2 + mayerTriangleWeight f root := by
  sorry

/-- Cubic reduced pressure as a polynomial in the activity. -/
noncomputable def mayerPressure₃ (b₂ b₃ : ℝ) : ℝ[X] :=
  X + C b₂ * X ^ 2 + C b₃ * X ^ 3

/-- The density derived from the pressure by `z d/dz`, through cubic order. -/
noncomputable def mayerDensity₃ (b₂ b₃ : ℝ) : ℝ[X] :=
  X * (mayerPressure₃ b₂ b₃).derivative

/-- **SM-16.2.** Through cubic order the density coefficients are the edge weight with
factor `-1/2` and the triangle weight with factor `-1/3`. Divisibility by `X^4` checks
the formal substitution of the activity-dependent density into the virial polynomial. -/
theorem mayer_virial_through_cubic (f : S → S → ℝ) (root : S)
    (hSymm : ∀ i j, f i j = f j i)
    (hRow : ∀ i, mayerEdgeWeight f i = mayerEdgeWeight f root) :
    let e := mayerEdgeWeight f root
    let t := mayerTriangleWeight f root
    let b₂ := e / 2
    let b₃ := mayerConnectedWeight₃ f root / 6
    let ρ := mayerDensity₃ b₂ b₃
    (X : ℝ[X]) ^ 4 ∣ mayerPressure₃ b₂ b₃ - (ρ - C (e / 2) * ρ ^ 2 - C (t / 3) * ρ ^ 3) := by
  sorry

end Coelestis.StatMech
