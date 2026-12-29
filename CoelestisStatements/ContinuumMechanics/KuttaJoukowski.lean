import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

set_option autoImplicit false

/-!
# FL-12 · Kutta–Joukowski lift theorem (statement)

**Theory.** A two-dimensional body sits in a steady, incompressible, irrotational (potential) flow of
an inviscid fluid of density `ρ`, with uniform stream `U` along the `x`-axis far away and circulation
`Γ` around the body. Write `z = x + i y` and let `W(z) = u − i v` be the complex velocity (the
derivative of the complex potential); it is holomorphic in the fluid. Blasius' theorem gives the
force per unit span on the body as the contour integral
`F_x − i F_y = (i ρ / 2) ∮ W(z)² dz` around any circle enclosing the body. Far from the body
`W(z) = U + Γ / (2π i z) + O(z⁻²)`: the uniform stream, a point vortex of circulation `Γ`, and no
net source (the body is closed). The Kutta–Joukowski theorem says the force is
`F_x − i F_y = i ρ U Γ`, i.e. **drag `F_x = 0`** and **lift `F_y = −ρ U Γ`**: the lift has magnitude
`ρ |U| |Γ|` and is perpendicular to the stream. The sign convention is that `Γ = ∮ (u dx + v dy)` is
taken counterclockwise, so a clockwise circulation (`Γ < 0`) with a stream from left to right
(`U > 0`) gives an upward lift `ρ U |Γ|`. With `Γ = 0` this is d'Alembert's paradox.

**Setting.** Mathlib's complex analysis. `W : ℂ → ℂ` is holomorphic on the closed exterior
`{z | R ≤ ‖z‖}` of a circle of radius `R > 0` that encloses the body (`DifferentiableOn ℂ`), and its
far-field expansion is the explicit hypothesis
`W z − (U + Γ / (2π i z)) = O(z⁻²)` as `z → ∞` (`=O[Bornology.cobounded ℂ]`). The stream speed `U`,
circulation `Γ` and density `ρ` are real. Contour integrals are Mathlib's `circleIntegral`
(`∮ z in C(0, R), f z`, counterclockwise). `blasiusForce ρ W R` is the Blasius integral
`(i ρ / 2) ∮_{|z|=R} W² dz`, the complex number `F_x − i F_y`.

For the circular cylinder of radius `a` with circulation, `W(z) = U (1 − a²/z²) + Γ / (2π i z)`
(`cylinderW`), the force is also computed from first principles, without Blasius' formula: the
pressure on the surface `|z| = a` is given by Bernoulli's law
`p = p∞ + (ρ/2)(U² − |W|²)`, and `pressureForceOnCircle p a = −∫₀^{2π} p(a e^{iθ}) a e^{iθ} dθ` is
the complex number `F_x + i F_y` of the force `−∮ p n ds` (outward normal `n = e^{iθ}`, arc length
`ds = a dθ`).

Four propositions:
* FL-12.1 `circulation_eq`: the coefficient `Γ` of the far field is the circulation, and there is no
  net outflow: `∮_{|z|=R} W dz = Γ` (real part: circulation; imaginary part: flux, here `0`).
* FL-12.2 `kutta_joukowski`: the Blasius force is `F_x − i F_y = i ρ U Γ`.
* FL-12.3 `kutta_joukowski_drag_lift`: drag `F_x = Re(F_x − i F_y) = 0` and lift
  `F_y = −Im(F_x − i F_y) = −ρ U Γ`.
* FL-12.4 `cylinder_pressure_force`: for the circular cylinder with circulation, integrating the
  Bernoulli pressure over its surface gives `F_x + i F_y = −i ρ U Γ` (drag `0`, lift `−ρ U Γ`).

**Not covered here.** The deformation of the Blasius integral from a general body contour to the
circle `|z| = R` (Cauchy's theorem on the region between them); Blasius' formula on the body contour
itself is FL-12.12 below, and the circular cylinder is FL-12.4. The Kutta condition that fixes
`Γ` for an aerofoil with a sharp trailing edge, conformal maps such as the Joukowski map, and lift
coefficients (the vendored stoodfast `Fields/Fluids/Airfoil.lean` has thin-aerofoil limits of `C_L`,
not this theorem). Unsteady flow (added mass, vortex shedding), viscous effects and induced drag of
finite wings, compressible flow, and three-dimensional bodies. That a holomorphic `W` exists with a
given far field (existence of the potential flow) is not claimed; the field `W` is a hypothesis.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ContinuumMechanics/KuttaJoukowski.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id FL-12 (propositions
FL-12.1 to FL-12.4 and FL-12.12, FL-12.13).
-/

open Real Complex Filter Asymptotics Bornology

namespace Coelestis.ContinuumMechanics

/-- The **Blasius force integral** `(i ρ / 2) ∮_{|z|=R} W(z)² dz` for fluid density `ρ`, complex
velocity `W = u − i v` and a circle of radius `R` around the body. By Blasius' theorem it equals
`F_x − i F_y`, the force per unit span on the body. -/
noncomputable def blasiusForce (ρ : ℝ) (W : ℂ → ℂ) (R : ℝ) : ℂ :=
  I * ρ / 2 * ∮ z in C(0, R), W z ^ 2

/-- Complex velocity `W(z) = U (1 − a²/z²) + Γ / (2π i z)` of the uniform stream `U` past a circular
cylinder of radius `a` centred at the origin, with counterclockwise circulation `Γ`. -/
noncomputable def cylinderW (U a Γ : ℝ) (z : ℂ) : ℂ :=
  U * (1 - (a : ℂ) ^ 2 / z ^ 2) + Γ / (2 * π * I * z)

/-- The pressure force `−∮ p n ds` on the circle `|z| = a`, written as the complex number
`F_x + i F_y = −∫₀^{2π} p(a e^{iθ}) · a e^{iθ} dθ` (outward normal `e^{iθ}`, arc length `a dθ`). -/
noncomputable def pressureForceOnCircle (p : ℂ → ℝ) (a : ℝ) : ℂ :=
  -∫ θ in (0 : ℝ)..2 * π, (p (circleMap 0 a θ) : ℂ) * circleMap 0 a θ

/-- **FL-12.1 · Circulation of the far field.** If `W` is holomorphic outside the circle `|z| = R`
and `W(z) = U + Γ / (2π i z) + O(z⁻²)` at infinity, then `∮_{|z|=R} W dz = Γ`: the circulation is
`Γ` and the net outflow is zero. -/
theorem circulation_eq {W : ℂ → ℂ} {U Γ R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (∮ z in C(0, R), W z) = Γ := by
  sorry

/-- **FL-12.2 · Kutta–Joukowski theorem.** If `W` is holomorphic outside the circle `|z| = R` and
`W(z) = U + Γ / (2π i z) + O(z⁻²)` at infinity, the Blasius force is `F_x − i F_y = i ρ U Γ`. -/
theorem kutta_joukowski {W : ℂ → ℂ} {ρ U Γ R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    blasiusForce ρ W R = I * (ρ * U * Γ) := by
  sorry

/-- **FL-12.3 · Zero drag, lift `−ρ U Γ`.** Under the hypotheses of FL-12.2, the drag
`F_x = Re (blasiusForce)` vanishes and the lift `F_y = −Im (blasiusForce)` equals `−ρ U Γ`. -/
theorem kutta_joukowski_drag_lift {W : ℂ → ℂ} {ρ U Γ R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (blasiusForce ρ W R).re = 0 ∧ -(blasiusForce ρ W R).im = -(ρ * U * Γ) := by
  sorry

/-- **FL-12.4 · Pressure force on a circular cylinder with circulation.** For the flow
`cylinderW U a Γ` past the cylinder `|z| = a` (`a > 0`), if the surface pressure obeys Bernoulli's law
`p = p∞ + (ρ/2)(U² − |W|²)`, the pressure force is `F_x + i F_y = −i ρ U Γ`. -/
theorem cylinder_pressure_force {ρ U a Γ pInf : ℝ} (ha : 0 < a) (p : ℂ → ℝ)
    (hBern : ∀ z : ℂ, ‖z‖ = a → p z = pInf + ρ / 2 * (U ^ 2 - ‖cylinderW U a Γ z‖ ^ 2)) :
    pressureForceOnCircle p a = -(I * (ρ * U * Γ)) := by
  sorry

section

open scoped ComplexConjugate
open Real Complex MeasureTheory Filter Asymptotics Metric Bornology Topology

/-- Formalization result · Exterior holomorphic tails of inverse-square decay have zero circle integral. -/
theorem circleIntegral_eq_zero_of_isBigO {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f {z | R ≤ ‖z‖})
    (hO : f =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (∮ z in C(0, R), f z) = 0 := by
  sorry

/-- Formalization result · Circle integral of a constant plus a simple pole. -/
theorem circleIntegral_const_add_inv (A B : ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0, R), (A + B * z⁻¹)) = 2 * π * I * B := by
  sorry

/-- Formalization result · Circle integral selects the simple-pole coefficient of an exterior expansion. -/
theorem circleIntegral_of_tail {f : ℂ → ℂ} {A B : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f {z | R ≤ ‖z‖})
    (hO : (fun z => f z - (A + B * z⁻¹)) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (∮ z in C(0, R), f z) = 2 * π * I * B := by
  sorry

/-- Formalization result · Circle integral of squared complex velocity from its velocity–circulation tail. -/
theorem circleIntegral_sq_eq {W : ℂ → ℂ} {U Γ R : ℝ} (hR : 0 < R)
    (hW : DifferentiableOn ℂ W {z | R ≤ ‖z‖})
    (hTail : (fun z => W z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹) :
    (∮ z in C(0, R), W z ^ 2) = 2 * (U * Γ) := by
  sorry

theorem cylinder_differentiableOn {U a Γ : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (cylinderW U a Γ) {z | a ≤ ‖z‖} := by
  sorry

theorem cylinder_tail (U a Γ : ℝ) :
    (fun z => cylinderW U a Γ z - (U + Γ / (2 * π * I * z))) =O[cobounded ℂ]
      fun z => (z ^ 2)⁻¹ := by
  sorry

theorem cylinder_kutta_joukowski {ρ U a Γ : ℝ} (ha : 0 < a) :
    blasiusForce ρ (cylinderW U a Γ) a = I * (ρ * U * Γ) := by
  sorry

end

-- ==== appended: R-LEDGER-F (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-12.12–FL-12.13 · Blasius' theorem on a general body contour

The body surface is a closed curve `γ : [a, b] → ℂ`, `γ a = γ b`, traversed counterclockwise, with
derivative `γ'` off a countable set (piecewise `C¹` bodies with corners are allowed). The outward
normal times arc length is `n ds = −i γ'(t) dt`, so the pressure force `−∮ p n ds` is the complex
number `F_x + i F_y = ∫_a^b i p(γ t) γ'(t) dt` (`pressureForceOnContour`). Bernoulli's law
`p = p∞ + (ρ/2)(U² − |W|²)` holds on the surface and the surface is a streamline,
`Im (W(γ t) γ'(t)) = 0` (no flow through the body). Then `|W|² γ' = conj (W² γ')` pointwise and
`∫ γ' = γ b − γ a = 0`, so `F_x − i F_y = (i ρ / 2) ∮_γ W² dz` (`blasius_contour`): Blasius'
theorem. No holomorphy of `W` is used. The deformation of `∮_γ` to a circle `|z| = R` enclosing the
body (Cauchy's theorem on the region between) is not covered here; for a body whose surface is
itself a circle `|z| = R` the Blasius integral is `blasiusForce ρ W R` and FL-12.2 applies.
-/

open scoped ComplexConjugate
open MeasureTheory

/-- The pressure force `F_x + i F_y = −∮ p n ds = ∫_a^b i p(γ t) γ'(t) dt` on a body whose surface
is the counterclockwise closed curve `γ` on `[a, b]` with derivative `γ'` (`n ds = −i γ' dt`). -/
noncomputable def pressureForceOnContour (p : ℂ → ℝ) (γ γ' : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, I * (p (γ t) : ℂ) * γ' t

/-- The Blasius integral `(i ρ / 2) ∮_γ W(z)² dz = (i ρ / 2) ∫_a^b W(γ t)² γ'(t) dt` along the body
contour `γ`. -/
noncomputable def blasiusContourForce (ρ : ℝ) (W : ℂ → ℂ) (γ γ' : ℝ → ℂ) (a b : ℝ) : ℂ :=
  I * ρ / 2 * ∫ t in a..b, W (γ t) ^ 2 * γ' t

/-- FL-12.13 · On a streamline, `Im (w d) = 0`, the identity `|w|² d = conj (w² d)`. -/
lemma normSq_mul_eq_conj_of_im_eq_zero {w d : ℂ} (hIm : (w * d).im = 0) :
    ((‖w‖ : ℂ) ^ 2) * d = conj (w ^ 2 * d) := by
  sorry

/-- **FL-12.12 · Blasius' theorem on a general contour.** For a closed counterclockwise body contour
`γ` on `[a, b]` (continuous, with derivative `γ'` off a countable set `s`, `γ'` integrable), a
velocity `W` with `W(γ t)² γ'(t)` integrable, no flow through the surface and Bernoulli's law on it,
the pressure force `F_x + i F_y` is the conjugate of the Blasius integral: `F_x − i F_y =
(i ρ / 2) ∮_γ W² dz`. -/
theorem blasius_contour {ρ U pInf a b : ℝ} {W : ℂ → ℂ} {p : ℂ → ℝ} {γ γ' : ℝ → ℂ} {s : Set ℝ}
    (hab : a ≤ b) (hs : s.Countable) (hClosed : γ a = γ b) (hγc : ContinuousOn γ (Set.Icc a b))
    (hγd : ∀ t ∈ Set.Ioo a b \ s, HasDerivAt γ (γ' t) t)
    (hγi : IntervalIntegrable γ' volume a b)
    (hWi : IntervalIntegrable (fun t => W (γ t) ^ 2 * γ' t) volume a b)
    (hStream : ∀ t ∈ Set.Ioo a b \ s, (W (γ t) * γ' t).im = 0)
    (hBern : ∀ t ∈ Set.Icc a b, p (γ t) = pInf + ρ / 2 * (U ^ 2 - ‖W (γ t)‖ ^ 2)) :
    pressureForceOnContour p γ γ' a b = conj (blasiusContourForce ρ W γ γ' a b) := by
  sorry

end Coelestis.ContinuumMechanics
