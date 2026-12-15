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
  have hStar : (∑ j, ∑ k, f root j * f root k) = mayerEdgeWeight f root ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, mayerEdgeWeight, pow_two]
  have hPath : (∑ j, ∑ k, f root j * f j k) = mayerEdgeWeight f root ^ 2 := by
    simp only [← Finset.mul_sum]
    change ∑ j, f root j * mayerEdgeWeight f j = _
    rw [pow_two]
    simp only [hRow, ← Finset.sum_mul]
    rfl
  have hPath' : (∑ j, ∑ k, f root k * f j k) = mayerEdgeWeight f root ^ 2 := by
    rw [Finset.sum_comm]
    convert hPath using 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    rw [hSymm j k]
  rw [mayerConnectedWeight₃, mayerTriangleWeight]
  simp only [Finset.sum_add_distrib, hStar, hPath, hPath']
  ring

/-- Cubic reduced pressure as a polynomial in the activity. -/
noncomputable def mayerPressure₃ (b₂ b₃ : ℝ) : ℝ[X] :=
  X + C b₂ * X ^ 2 + C b₃ * X ^ 3

/-- The density derived from the pressure by `z d/dz`, through cubic order. -/
noncomputable def mayerDensity₃ (b₂ b₃ : ℝ) : ℝ[X] :=
  X * (mayerPressure₃ b₂ b₃).derivative

private theorem mayerDensity₃_explicit (b₂ b₃ : ℝ) :
    mayerDensity₃ b₂ b₃ = X + C (2 * b₂) * X ^ 2 + C (3 * b₃) * X ^ 3 := by
  simp [mayerDensity₃, mayerPressure₃, derivative_mul, derivative_pow, C_mul]
  ring

private theorem mayer_pressure_density_coeff (b₂ b₃ : ℝ) :
    (X : ℝ[X]) ^ 4 ∣
      mayerPressure₃ b₂ b₃ -
        (mayerDensity₃ b₂ b₃ - C b₂ * mayerDensity₃ b₂ b₃ ^ 2 +
          C (4 * b₂ ^ 2 - 2 * b₃) * mayerDensity₃ b₂ b₃ ^ 3) := by
  let x : ℝ[X] := X
  let a : ℝ[X] := C b₂
  let b : ℝ[X] := C b₃
  let ρ := mayerDensity₃ b₂ b₃
  have hρ : ρ = x + 2 * a * x ^ 2 + 3 * b * x ^ 3 := by
    simp [ρ, mayerDensity₃_explicit, x, a, b, map_mul, C_ofNat]
  have hk : C (4 * b₂ ^ 2 - 2 * b₃) = 4 * a ^ 2 - 2 * b := by
    simp [a, b, map_sub, map_mul, map_pow, C_ofNat]
  let u := 2 * a + 3 * b * x
  have hsq : ρ ^ 2 = x ^ 2 + 4 * a * x ^ 3 + x ^ 4 * (6 * b + u ^ 2) := by
    rw [hρ]
    dsimp only [u]
    ring
  have hcube : ρ ^ 3 = x ^ 3 + x ^ 4 * (3 * u + 3 * x * u ^ 2 + x ^ 2 * u ^ 3) := by
    rw [show ρ = x + x ^ 2 * u by rw [hρ]; dsimp only [u]; ring]
    ring
  change x ^ 4 ∣ (x + a * x ^ 2 + b * x ^ 3) -
    (ρ - a * ρ ^ 2 + C (4 * b₂ ^ 2 - 2 * b₃) * ρ ^ 3)
  use a * (6 * b + u ^ 2) - (4 * a ^ 2 - 2 * b) * (3 * u + 3 * x * u ^ 2 + x ^ 2 * u ^ 3)
  rw [hk, hsq, hcube, hρ]
  ring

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
  dsimp only
  convert mayer_pressure_density_coeff (mayerEdgeWeight f root / 2)
    (mayerConnectedWeight₃ f root / 6) using 2
  have hCoeff : 4 * (mayerEdgeWeight f root / 2) ^ 2 -
      2 * (mayerConnectedWeight₃ f root / 6) = -(mayerTriangleWeight f root / 3) := by
    rw [mayerConnectedWeight₃_eq f root hSymm hRow]
    ring
  rw [hCoeff, map_neg]
  ring

end Coelestis.StatMech
