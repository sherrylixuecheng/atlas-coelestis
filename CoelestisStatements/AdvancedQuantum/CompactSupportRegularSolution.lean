import Mathlib

/-!
# QA-07 · Regular solution and Jost function for a potential continuous on `[0, R]`

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a potential
supported in `[0, R]`, the regular solution `φ(k, r)` (`φ(k, 0) = 0`, `φ'(k, 0) = 1`) exists, is
unique, and is an entire function of the momentum `k`. The Jost function
`F(k) = W(φ, e^{ikr})(R)` is the Wronskian of the regular solution with the outgoing exterior wave at
the edge. It is entire, has no zero at real `k > 0` when `V` is real, and its zeros at `k = iκ` are
exactly the edge data matching a decaying exterior `c e^{-κ r}`. This is the analytic part of
Levinson's theorem for a general compactly supported potential.

**Setting and assumptions.**
* `V : ℝ → ℂ` is continuous on `[0, R]` (`ContinuousOn V (Icc 0 R)`) and `0 ≤ R`. Values of `V`
  outside `[0, R]` are not used: the construction works with `clampedPotential R V`, which agrees
  with `V` on `[0, R]` and is extended by constants outside.
* The equation is written as the first-order system `(φ, φ')' = (φ', (V - k²) φ)`
  (`radialSystem` at energy `E = k ^ 2`).
* Where stated, `V` is real on `[0, R]` (`(V r).im = 0`).

**Construction.** Picard–Volterra series `Y = ∑ Zₙ` with `Z₀ = (0, 1)` and
`Zₙ₊₁(E, r) = ∫₀ʳ A(E, s) Zₙ(E, s) ds`. The bound `‖Zₙ(E, r)‖ ≤ ((1 + M + ‖E‖)|r|)ⁿ / n!` gives
locally uniform convergence in `(E, r)`; each term is jointly continuous and holomorphic in `E`
(differentiation under the integral sign), so the sum is holomorphic and jointly continuous.
Uniqueness is Grönwall uniqueness for a Lipschitz linear field (`ODE_solution_unique`).

**Results.**
* `regularSolution_zero`, `regularSolution_ode`, `regularSolution_hasDerivAt`: initial data and
  the differential equation (on `[0, R]` with `V`, on all of `ℝ` with the clamped potential).
* `regularSolution_unique`: any solution on `[0, R]` with the same initial data (one-sided
  derivatives within `[0, R]` suffice) equals the regular solution.
* `regularSolution_differentiable`: `φ(·, r)` and `φ'(·, r)` are entire in `k`.
* `regularSolution_continuous`: both are jointly continuous in `(k, r)`.
* `regularSolution_neg`, `regularSolution_conj`: evenness in `k`, and `φ(k̄) = conj φ(k)` for real `V`.
* `jostFunction_differentiable`: `F` is entire.
* `jostFunction_eq_edge`: `F(k) = e^{ikR} (φ(R) · ik - φ'(R))`, i.e. `e^{ikR}` times the edge
  Jost value `radialEdgeJost` of the unbuilt draft `CompactSupportJostMatching`.
* `jostFunction_ne_zero_of_real`: for real `V` and real `k > 0`, `F(k) ≠ 0`.
* `jostFunction_imaginary_eq_zero_iff(_decaying)`: `F(iκ) = 0` iff `φ'(R) = -κ φ(R)`, iff the
  edge data are those of `c e^{-κ r}`; for `κ > 0` this is a bound state at energy `-κ²`.
* `jostFunction_conj`: `F(-k̄) = conj F(k)` for real `V`.

**Not covered.** The phase shift and its continuity in `k`; finiteness of the zeros of `F` in the
closed upper half-plane; large-`|k|` asymptotics of `F`; the argument
principle / winding-number count that constitutes Levinson's theorem itself; the half-bound state
at `k = 0`; potentials that are not compactly supported; higher partial waves.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- First-order form of `u'' = (W - E) u`: the field `(u, u') ↦ (u', (W s - E) u)`. -/
def radialSystem (W : ℝ → ℂ) (E : ℂ) (s : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.2, (W s - E) * z.1)

/-- The `n`-th Picard–Volterra term, starting from the initial data `(0, 1)`. -/
noncomputable def volterraTerm (W : ℝ → ℂ) : ℕ → ℂ → ℝ → ℂ × ℂ
  | 0 => fun _ _ => (0, 1)
  | n + 1 => fun E r => ∫ s in (0 : ℝ)..r, radialSystem W E s (volterraTerm W n E s)

/-- The sum of the Volterra series: the pair `(u, u')` of the regular solution at energy `E`. -/
noncomputable def volterraPair (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ × ℂ :=
  ∑' n, volterraTerm W n E r

/-! ### The regular solution for a potential continuous on `[0, R]` -/

/-- The potential extended continuously by constants outside `[0, R]`. -/
def clampedPotential (R : ℝ) (V : ℝ → ℂ) (s : ℝ) : ℂ :=
  V (max 0 (min R s))

/-- The regular solution `φ(k, r)`, from the Volterra series at energy `k ^ 2`. -/
noncomputable def regularSolution (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (volterraPair (clampedPotential R V) (k ^ 2) r).1

/-- The radial derivative `∂ᵣ φ(k, r)` of the regular solution. -/
noncomputable def regularSolutionDeriv (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (volterraPair (clampedPotential R V) (k ^ 2) r).2

/-- Initial data of the regular solution: `φ(k, 0) = 0`, `φ'(k, 0) = 1`. -/
theorem regularSolution_zero (R : ℝ) (V : ℝ → ℂ) (k : ℂ) :
    regularSolution R V k 0 = 0 ∧ regularSolutionDeriv R V k 0 = 1 := by
  sorry

/-- On all of `ℝ` the regular solution solves the radial equation with the clamped potential. -/
theorem regularSolution_hasDerivAt (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (r : ℝ) :
    HasDerivAt (regularSolution R V k) (regularSolutionDeriv R V k r) r ∧
      HasDerivAt (regularSolutionDeriv R V k)
        ((clampedPotential R V r - k ^ 2) * regularSolution R V k r) r := by
  sorry

/-- On `[0, R]` the regular solution solves `φ'' = (V - k²) φ`, i.e. `-φ'' + V φ = k² φ`. -/
theorem regularSolution_ode (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    HasDerivAt (regularSolution R V k) (regularSolutionDeriv R V k r) r ∧
      HasDerivAt (regularSolutionDeriv R V k) ((V r - k ^ 2) * regularSolution R V k r) r := by
  sorry

/-- Uniqueness on `[0, R]`: any solution with `u(0) = 0`, `u'(0) = 1` is the regular solution. -/
theorem regularSolution_unique (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (u du : ℝ → ℂ) (hu0 : u 0 = 0) (hdu0 : du 0 = 1)
    (hu : ∀ r ∈ Icc 0 R, HasDerivWithinAt u (du r) (Icc 0 R) r)
    (hdu : ∀ r ∈ Icc 0 R, HasDerivWithinAt du ((V r - k ^ 2) * u r) (Icc 0 R) r) :
    ∀ r ∈ Icc 0 R, u r = regularSolution R V k r ∧ du r = regularSolutionDeriv R V k r := by
  sorry

/-- For each fixed `r`, `φ(k, r)` and `φ'(k, r)` are entire functions of `k`. -/
theorem regularSolution_differentiable (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (r : ℝ) :
    Differentiable ℂ (fun k => regularSolution R V k r) ∧
      Differentiable ℂ (fun k => regularSolutionDeriv R V k r) := by
  sorry

/-- The regular solution and its radial derivative are jointly continuous in `(k, r)`. -/
theorem regularSolution_continuous (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) :
    Continuous (fun p : ℂ × ℝ => regularSolution R V p.1 p.2) ∧
      Continuous (fun p : ℂ × ℝ => regularSolutionDeriv R V p.1 p.2) := by
  sorry

/-- The regular solution depends on `k` only through `k²`. -/
theorem regularSolution_neg (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) :
    regularSolution R V (-k) r = regularSolution R V k r ∧
      regularSolutionDeriv R V (-k) r = regularSolutionDeriv R V k r := by
  sorry

/-- For a real potential, `φ(k̄, r) = conj φ(k, r)`. -/
theorem regularSolution_conj (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ) (r : ℝ) :
    regularSolution R V (conj k) r = conj (regularSolution R V k r) ∧
      regularSolutionDeriv R V (conj k) r = conj (regularSolutionDeriv R V k r) := by
  sorry

/-! ### The Jost function -/

/-- The Jost function `F(k) = W(φ, e^{ikr})(R) = φ(R) (ik e^{ikR}) - φ'(R) e^{ikR}`. -/
noncomputable def jostFunction (R : ℝ) (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  regularSolution R V k R * (I * k * exp (I * k * R)) -
    regularSolutionDeriv R V k R * exp (I * k * R)

/-- The Jost function is `e^{ikR}` times the edge Wronskian `φ(R) · ik - φ'(R)`. -/
theorem jostFunction_eq_edge (R : ℝ) (V : ℝ → ℂ) (k : ℂ) :
    jostFunction R V k =
      exp (I * k * R) * (regularSolution R V k R * (I * k) - regularSolutionDeriv R V k R) := by
  sorry

/-- The Jost function is entire. -/
theorem jostFunction_differentiable (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : Differentiable ℂ (jostFunction R V) := by
  sorry

/-- For a real potential the Jost function has no zero at real `k > 0`. -/
theorem jostFunction_ne_zero_of_real (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℝ)
    (hk : 0 < k) : jostFunction R V k ≠ 0 := by
  sorry

/-- At `k = iκ` the Jost function vanishes iff `φ'(R) = -κ φ(R)`. -/
theorem jostFunction_imaginary_eq_zero_iff (R : ℝ) (V : ℝ → ℂ) (κ : ℝ) :
    jostFunction R V (I * κ) = 0 ↔
      regularSolutionDeriv R V (I * κ) R = -(κ : ℂ) * regularSolution R V (I * κ) R := by
  sorry

/-- At `k = iκ` the Jost function vanishes iff the regular solution matches, in value and slope
at `R`, an exterior solution `c e^{-κ r}`; for `κ > 0` this is a bound state at energy `-κ²`. -/
theorem jostFunction_imaginary_eq_zero_iff_decaying (R : ℝ) (V : ℝ → ℂ) (κ : ℝ) :
    jostFunction R V (I * κ) = 0 ↔ ∃ c : ℂ,
      regularSolution R V (I * κ) R = c * exp (-(κ : ℂ) * R) ∧
        regularSolutionDeriv R V (I * κ) R = -(κ : ℂ) * (c * exp (-(κ : ℂ) * R)) := by
  sorry

/-- Reflection symmetry of the Jost function for a real potential: `F(-k̄) = conj F(k)`. -/
theorem jostFunction_conj (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ) :
    jostFunction R V (-conj k) = conj (jostFunction R V k) := by
  sorry

end Coelestis.AdvancedQuantum
