import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# EA-15 · Irwin: `G = K² / E'` by crack closure (statement)

**Theory.** Irwin (1957): the energy release rate `G` of a crack equals the work needed to close
a small extension `Δa` of it again. In Mode I the crack-tip (K-)field gives the opening stress
`σ_yy(r) = K / √(2 π r)` at distance `r` ahead of the tip and the crack-face opening
`Δu_y(r) = (8 K / E') √(r / (2 π))` at distance `r` behind it. Closing the extension `[0, Δa]`
against the stress that acted there before it opened gives the crack-closure integral
`G = (1 / (2 Δa)) ∫₀^{Δa} σ_yy(x) Δu_y(Δa − x) dx`, and this equals `K² / E'` exactly for every
`Δa > 0`, through `∫₀^{Δa} √((Δa − x) / x) dx = π Δa / 2`. The effective modulus is `E' = E` in
plane stress and `E' = E / (1 − ν²)` in plane strain, so plane strain gives `G = (1 − ν²) K² / E`.

**Setting and assumptions (continuum, model inputs).** Linear elastic, isotropic, Mode I, unit
thickness. The two near-tip fields are **definitions taken as model inputs** (the leading terms of
the Westergaard/Williams solution); they are used as the fields for the whole closure interval,
so higher-order terms of the expansion are ignored. `K` is the Mode I stress intensity factor and
`E'` the effective modulus (any real; the identity holds as stated even for `E' = 0` by Lean's
convention `x / 0 = 0`). The algebraic identity only requires `Δa > 0`. Physical Mode I opening
requires a positive effective modulus and tensile loading. The integral is Mathlib's interval
(Lebesgue) integral; the integrand is unbounded like `x^{-1/2}` at the tip but integrable, and at
`x = 0` Lean's convention gives `σ_yy(0) = K / 0 = 0`, which does not affect the integral.

**Not covered.** The derivation of the K-field (Westergaard stress function, Williams expansion)
from plane elasticity; the identification of the closure work with the global energy release
rate (Irwin's argument that the energy released equals the closure work, and the link to the
Griffith energy of EA-06); Mode II/III and mixed mode (`G = (K_I² + K_II²)/E' + K_III²/(2μ)`);
finite geometries and geometry factors; plasticity, the J-integral, dynamic cracks; the finite
element virtual crack-closure technique.

The crack-tip modulus is called `irwinModulus` rather than reusing `planeStrainModulus` of
`Elasticity.GriffithCriterion`, so that the two files do not depend on each other.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Elasticity/CrackClosure.lean` under the same names.
-/

namespace Coelestis.Elasticity

open Real

/-- **Mode I near-tip opening stress** `σ_yy(r) = K / √(2 π r)` at distance `r` ahead of the crack
tip on the crack line (model input: the leading term of the K-field). -/
noncomputable def modeIStress (K r : ℝ) : ℝ := K / √(2 * π * r)

/-- **Mode I near-tip crack opening** `Δu_y(r) = (8 K / E') √(r / (2 π))`: the separation of the
two crack faces at distance `r` behind the tip (model input: twice the face displacement
`(4 K / E') √(r / (2 π))` of the leading K-field term). -/
noncomputable def modeIOpening (K E' r : ℝ) : ℝ := 8 * K / E' * √(r / (2 * π))

/-- **Irwin crack-closure energy release rate** for an extension `Δa`:
`G = (1 / (2 Δa)) ∫₀^{Δa} σ_yy(x) Δu_y(Δa − x) dx`, the work (per unit new crack area, unit
thickness) needed to close the extension against the stress that acted ahead of the old tip;
the factor `1/2` is the linear-elastic work `½ · force · displacement`. -/
noncomputable def crackClosureRate (K E' Δa : ℝ) : ℝ :=
  1 / (2 * Δa) * ∫ x in (0 : ℝ)..Δa, modeIStress K x * modeIOpening K E' (Δa - x)

/-- Plane condition of a cracked plate: plane stress (thin plate) or plane strain (thick plate). -/
inductive PlaneCondition
  | planeStress
  | planeStrain

/-- **Effective modulus** `E'` of the crack-tip field: `E' = E` in plane stress and
`E' = E / (1 − ν²)` in plane strain (`E` Young's modulus, `ν` Poisson's ratio). -/
noncomputable def irwinModulus (E ν : ℝ) : PlaneCondition → ℝ
  | .planeStress => E
  | .planeStrain => E / (1 - ν ^ 2)

/-- **Antiderivative of the closure kernel.** On `0 < x < a`,
`F(y) = √(y (a − y)) + (a / 2) arcsin ((2 y − a) / a)` has derivative `√((a − x) / x)`. -/
theorem hasDerivAt_closureKernel_antideriv {a x : ℝ} (hx : 0 < x) (hxa : x < a) :
    HasDerivAt (fun y => √(y * (a - y)) + a / 2 * arcsin ((2 * y - a) / a))
      (√((a - x) / x)) x := by
  sorry

/-- **The crack-closure integral.** `∫₀^a √((a − x) / x) dx = π a / 2` for `a > 0`. -/
theorem integral_sqrt_sub_div_self {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, √((a - x) / x) = π * a / 2 := by
  sorry

/-- **Irwin: `G = K² / E'` by crack closure.** For every extension `Δa > 0` the crack-closure
integral of the Mode I near-tip fields equals `K² / E'`, independently of `Δa`. -/
theorem crackClosureRate_eq {Δa : ℝ} (hΔa : 0 < Δa) (K E' : ℝ) :
    crackClosureRate K E' Δa = K ^ 2 / E' := by
  sorry

/-- **Plane stress:** `G = K² / E`. -/
theorem crackClosureRate_planeStress {Δa : ℝ} (hΔa : 0 < Δa) (K E ν : ℝ) :
    crackClosureRate K (irwinModulus E ν .planeStress) Δa = K ^ 2 / E := by
  sorry

/-- **Plane strain:** `G = (1 − ν²) K² / E`. -/
theorem crackClosureRate_planeStrain {Δa : ℝ} (hΔa : 0 < Δa) (K E ν : ℝ) :
    crackClosureRate K (irwinModulus E ν .planeStrain) Δa = (1 - ν ^ 2) * K ^ 2 / E := by
  sorry

end Coelestis.Elasticity
