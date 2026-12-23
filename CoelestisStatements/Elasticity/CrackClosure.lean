import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.SqrtDeriv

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

section Westergaard

/-!
## EA-15.6–EA-15.10 · Westergaard stress function of a Griffith crack (statement)

Statements, proved by `sorry`; the proofs are in `Coelestis/Elasticity/CrackClosure.lean`
under the same names. Catalogue ids EA-15.6–EA-15.10.

**Theory.** Westergaard's complex stress function for a straight crack `[-a, a]` on the `x`-axis of
an infinite plate under remote equibiaxial tension `σ` (Mode I) is
`Z(z) = σ z / √(z² − a²)`. In the Westergaard representation the stresses are
`σ_xx = Re Z − y Im Z'`, `σ_yy = Re Z + y Im Z'`, `σ_xy = −y Re Z'`, so on the line `y = 0` they
reduce to `σ_yy = Re Z` and `σ_xy = 0`. This section proves, for this particular `Z`, the facts that
make it the Griffith-crack solution on the crack line:

* the root squares to `z² − a²` (`westergaardRoot_sq`);
* `Z` is complex-differentiable everywhere off the closed segment `[-a, a]`
  (`westergaardRoot_differentiableAt`, `westergaardZ_differentiableAt`);
* the crack faces are traction-free: `Re Z(x) = 0` for `−a < x < a` (`westergaard_crack_faces`);
* ahead of the tip `Z` is real, `Z(x) = σ x / (√(x − a) √(x + a))` (`westergaardZ_ahead`);
* the far field on the crack line is the applied stress: `Re Z(x) → σ` as `x → ∞`
  (`westergaard_farField`);
* the Mode I stress intensity factor is `K_I = σ √(π a)`:
  `√(2 π (x − a)) · Re Z(x) → σ √(π a)` as `x → a⁺` (`westergaard_stressIntensity`).

**Branch (owner decision).** `√(z² − a²)` is taken as the product of principal square roots
`√(z − a) · √(z + a)` (`Complex.sqrt`, Mathlib's principal branch `z ^ (1/2)` with cut on the
negative real axis). The two cuts `(−∞, a]` and `(−∞, −a]` overlap on `(−∞, −a]`, where the two
sign jumps cancel, so the product is holomorphic off `[−a, a]` only; it behaves like `z` at
infinity and is `i √(a² − x²)` on the upper side of the crack (and at points of the segment
itself, by Mathlib's convention `arg (−r) = π`).

**Setting and assumptions.** Linear elastic, isotropic plane problem, infinite plate, crack
half-length `a > 0` (`ha`), remote equibiaxial stress `σ` (any real). The stress formulas in terms
of `Z` are the standard Westergaard representation and are used only to interpret `Re Z` on
`y = 0`; they are not derived here.

**Not covered.** Derivation of the Westergaard representation from equilibrium and compatibility
(Airy function `Φ = Re Z₂ + y Im Z₁` with `Z₂' = Z₁`, `Z₁' = Z`);
the full-field stresses and displacements off the crack line and the crack-opening
displacement; the far field away from the real axis; uniqueness of the solution; the Williams
expansion and higher-order terms; Mode II/III, uniaxial loading (the `−σ` T-stress correction),
finite geometries. Irwin's energy release rate from `K_I` is EA-15.1–EA-15.5 above, which takes
the near-tip fields as model inputs; this section supplies `K_I = σ √(π a)` for the Griffith crack.

**Sources (pending verification).** H. M. Westergaard, "Bearing pressures and cracks",
J. Appl. Mech. (1939); G. R. Irwin, "Analysis of stresses and strains near the end of a crack
traversing a plate", J. Appl. Mech. (1957); T. L. Anderson, *Fracture Mechanics*, ch. 2.

**Proof sketch.** `(√w)² = w` is `Complex.cpow_ofNat_inv_pow`. For real arguments the principal
roots are `Complex.sqrt_of_nonneg` and `Complex.sqrt_neg_of_nonneg`. Off the real segment, if
`z ∓ a` both lie in the slit plane, Mathlib's `Complex.differentiableAt_sqrt` applies; on the open
half-plane `Re z < −a` both factors pick up the same factor `±i` from
`Complex.sqrt_eq_real_add_ite`, so the product equals `−√(a − z) √(−a − z)`, which is
differentiable there. The limits are continuity of `x ↦ σ x √(2π) / √(x + a)` at `a` and of
`t ↦ σ / √(1 − t)` at `0`.
-/

open Complex Filter Topology
open scoped ComplexOrder Real

/-- The Westergaard root `√(z² − a²)` with the branch **`√(z − a) · √(z + a)`**: the product of
two principal square roots (`Complex.sqrt`), holomorphic off the segment `[−a, a]` only. -/
noncomputable def westergaardRoot (a : ℝ) (z : ℂ) : ℂ :=
  Complex.sqrt (z - a) * Complex.sqrt (z + a)

/-- Westergaard's stress function of a crack `[−a, a]` under remote equibiaxial stress `σ`:
`Z(z) = σ z / (√(z − a) √(z + a))`, with the branch of `westergaardRoot`. -/
noncomputable def westergaardZ (σ a : ℝ) (z : ℂ) : ℂ :=
  (σ : ℂ) * z / westergaardRoot a z

/-- **The root squares to `z² − a²`.** -/
theorem westergaardRoot_sq (a : ℝ) (z : ℂ) : (westergaardRoot a z) ^ 2 = z ^ 2 - (a : ℂ) ^ 2 := by
  sorry

/-- The root vanishes only at the crack tips `z = ±a`. -/
theorem westergaardRoot_ne_zero {a : ℝ} {z : ℂ} (hza : z ≠ a) (hzb : z ≠ -a) :
    westergaardRoot a z ≠ 0 := by
  sorry

/-- **Branch cut on `[−a, a]` only.** The Westergaard root is complex-differentiable at every
point off the closed segment `[−a, a]` of the real axis. -/
theorem westergaardRoot_differentiableAt {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z.im ≠ 0 ∨ a < z.re ∨ z.re < -a) : DifferentiableAt ℂ (westergaardRoot a) z := by
  sorry

/-- **`Z` is holomorphic off the crack.** -/
theorem westergaardZ_differentiableAt (σ : ℝ) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z.im ≠ 0 ∨ a < z.re ∨ z.re < -a) : DifferentiableAt ℂ (westergaardZ σ a) z := by
  sorry

/-- On the crack line ahead of the tip the root is real and positive. -/
theorem westergaardRoot_ahead {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    westergaardRoot a x = ((√(x - a) * √(x + a) : ℝ) : ℂ) := by
  sorry

/-- On the crack faces the root is `i √(a² − x²)` (upper-side value of the branch). -/
theorem westergaardRoot_crack {a x : ℝ} (hxl : -a < x) (hxr : x < a) :
    westergaardRoot a x = ((√(a - x) * √(x + a) : ℝ) : ℂ) * I := by
  sorry

/-- **Ahead of the tip** `Z` is real: `Z(x) = σ x / (√(x − a) √(x + a))` for `x > a`. -/
theorem westergaardZ_ahead (σ : ℝ) {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    westergaardZ σ a x = ((σ * x / (√(x - a) * √(x + a)) : ℝ) : ℂ) := by
  sorry

/-- **Traction-free crack faces.** On the crack line `σ_yy = Re Z`, and it vanishes on the open
crack `−a < x < a`. -/
theorem westergaard_crack_faces (σ : ℝ) {a x : ℝ} (hxl : -a < x) (hxr : x < a) :
    (westergaardZ σ a x).re = 0 := by
  sorry

/-- **Far field.** Along the crack line `σ_yy = Re Z(x) → σ` as `x → ∞`. -/
theorem westergaard_farField (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => (westergaardZ σ a x).re) atTop (𝓝 σ) := by
  sorry

/-- **Mode I stress intensity factor** `K_I = σ √(π a)`: along the crack line ahead of the tip,
`√(2 π (x − a)) · σ_yy(x) → σ √(π a)` as `x → a⁺`. -/
theorem westergaard_stressIntensity (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => √(2 * π * (x - a)) * (westergaardZ σ a x).re) (𝓝[>] a)
      (𝓝 (σ * √(π * a))) := by
  sorry

end Westergaard

end Coelestis.Elasticity
