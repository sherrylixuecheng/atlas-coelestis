import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import CoelestisStatements.Electrochemistry.PlanarPBProfile

/-!
# EC-08 · Uniqueness for one-dimensional Poisson–Boltzmann problems with monotone ion charge

**Theory.** Planar, cylindrical and spherical double layers all have the form
`(a(x) u')' = a(x) g(x, u)` with `a(x) = 1, x, x²`. The function `g` is minus the ionic charge
density in reduced units. It is strictly increasing in the potential for every mixture of point
ions (`pbIonSource`) and for the Bikerman lattice-gas correction (`bikermanSource`).

**Assumptions.** `a > 0` on `[x₀, x₁]`, `x₀ < x₁`, `g x` strictly increasing for each `x`, both
functions solve the equation on the closed interval, and the products of the differences of
potential and field have the sign `≥ 0` at the inner wall and `≤ 0` at the outer wall. Dirichlet
and Neumann data give equality. Robin data `u' = β u + γ` at `x₀`, `u' = -β' u + γ'` at `x₁`
with `β, β' ≥ 0` give the signs.

**Proof sketch.** With `w = u - v`, the function `F = w · (a u' - a v')` has derivative
`a w'² + a w (g u - g v) ≥ 0`, so it is monotone. The boundary signs force `F = 0`; then its
derivative vanishes and strict monotonicity gives `w = 0`.

`pb_robin_wrong_sign` shows that the sign of the Robin coefficient cannot be dropped.

**Not covered.** Existence, unbounded domains, several space dimensions.
Catalogue id: EC-08 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Set

/-- Reduced Poisson–Boltzmann source of a mixture of point ions with valences `z i` and
bulk weights `c i`: minus the charge density `Σ zᵢ cᵢ exp(-zᵢ ψ)`. -/
noncomputable def pbIonSource {ι : Type*} [Fintype ι] (z c : ι → ℝ) (ψ : ℝ) : ℝ :=
  ∑ i, -(z i * c i * Real.exp (-(z i * ψ)))

/-- Reduced source of the symmetric Bikerman (lattice-gas) model with packing fraction `ν`. -/
noncomputable def bikermanSource (ν ψ : ℝ) : ℝ :=
  Real.sinh ψ / (1 - ν + ν * Real.cosh ψ)

/-- Two solutions of `(a u')' = a g(x, u)` on `[x₀, x₁]` coincide when the boundary products of
the differences have the dissipative signs. -/
theorem monotoneFlux_unique {x₀ x₁ : ℝ} (hx : x₀ < x₁) (a : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (u v p q : ℝ → ℝ) (hWeight : ∀ x ∈ Icc x₀ x₁, 0 < a x)
    (hMono : ∀ x ∈ Icc x₀ x₁, StrictMono (g x))
    (hu : ∀ x ∈ Icc x₀ x₁, HasDerivAt u (p x) x)
    (hv : ∀ x ∈ Icc x₀ x₁, HasDerivAt v (q x) x)
    (hEqU : ∀ x ∈ Icc x₀ x₁, HasDerivAt (fun y => a y * p y) (a x * g x (u x)) x)
    (hEqV : ∀ x ∈ Icc x₀ x₁, HasDerivAt (fun y => a y * q y) (a x * g x (v x)) x)
    (hInner : 0 ≤ (u x₀ - v x₀) * (p x₀ - q x₀))
    (hOuter : (u x₁ - v x₁) * (p x₁ - q x₁) ≤ 0) :
    ∀ x ∈ Icc x₀ x₁, u x = v x := by
  sorry

/-- The point-ion source is strictly increasing as soon as one charged species is present. -/
theorem pbIonSource_strictMono {ι : Type*} [Fintype ι] {z c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hCharged : ∃ i, z i ≠ 0 ∧ 0 < c i) : StrictMono (pbIonSource z c) := by
  sorry

/-- The Bikerman source is strictly increasing for every packing fraction `0 ≤ ν ≤ 1`. -/
theorem bikermanSource_strictMono {ν : ℝ} (hν : 0 ≤ ν) (hν' : ν ≤ 1) :
    StrictMono (bikermanSource ν) := by
  sorry

/-- With a Robin coefficient of the wrong sign at the inner wall uniqueness fails: besides the
zero potential there is a nonzero planar solution on `[0, 1]` with the same homogeneous data. -/
theorem pb_robin_wrong_sign :
    ∃ (β γ : ℝ) (ψ dψ : ℝ → ℝ), β < 0 ∧ 0 < γ ∧ ψ 0 ≠ 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (dψ x) x ∧
        HasDerivAt dψ (1 ^ 2 * Real.sinh (ψ x)) x) ∧
      dψ 0 = β * ψ 0 ∧ dψ 1 = -γ * ψ 1 := by
  sorry

end Coelestis.Electrochemistry
