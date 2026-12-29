import CoelestisStatements.ContinuumMechanics.KuttaJoukowski
import Stoodfast.Fields.Fluids.Airfoil
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# FL-12 · Kutta selection and pressure force on a Joukowski airfoil

For scale a > 0 and center Re c < 0, the circle of radius |a − c| passes through
the critical point a and encloses the other critical point −a. Its Joukowski image
has one sharp trailing edge at 2a. The map is injective on the closed exterior.

The conjugate free-stream velocity Q = U exp(−iα) corresponds to physical incidence α.
Circulation is counterclockwise-positive. Boundedness of the actual transformed
velocity forces Γ = 4π Im(Q(a − c)), which removes the trailing singularity.

Bernoulli pressure is integrated over the whole mapped contour. The velocity extends
continuously to the tip, where the contour tangent vanishes. The FL-12 contour formula
then gives the force via the first Laurent coefficient of the pulled-back integrand.
The symmetric lift coefficient uses the chord joining the mapped real endpoints and
agrees with the finite-thickness formula supplied by FL-31.

Catalogue id: FL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Set Asymptotics Bornology Topology MeasureTheory
open scoped ComplexConjugate

namespace Coelestis.ContinuumMechanics

/-- The actual Joukowski map and its derivative away from the pole. -/
def sharpAirfoilMap (a : ℝ) (z : ℂ) : ℂ := z + (a : ℂ) ^ 2 / z

def sharpAirfoilJacobian (a : ℝ) (z : ℂ) : ℂ := 1 - (a : ℂ) ^ 2 / z ^ 2

/-- The preimage cylinder passes through the trailing critical point. -/
def sharpAirfoilRadius (a : ℝ) (c : ℂ) : ℝ := ‖(a : ℂ) - c‖

def sharpAirfoilExterior (a : ℝ) (c : ℂ) : Set ℂ :=
  {z | sharpAirfoilRadius a c < ‖z - c‖}

def sharpAirfoilClosedExterior (a : ℝ) (c : ℂ) : Set ℂ :=
  {z | sharpAirfoilRadius a c ≤ ‖z - c‖}

/-- Conjugate free-stream velocity at physical incidence α. -/
def sharpAirfoilIncidence (U α : ℝ) : ℂ := (U : ℂ) * Complex.exp (-(α : ℂ) * I)

/-- Shifted-cylinder complex velocity with counterclockwise-positive circulation. -/
def sharpAirfoilCylinderVelocity (a : ℝ) (c Q : ℂ) (Γ : ℝ) (z : ℂ) : ℂ :=
  Q - conj Q * (sharpAirfoilRadius a c : ℂ) ^ 2 / (z - c) ^ 2 +
    (Γ : ℂ) / (2 * (Real.pi : ℂ) * I * (z - c))

/-- The chain-rule conjugate velocity of the airfoil, evaluated at its preimage. -/
def sharpAirfoilQuotientVelocity (a : ℝ) (c Q : ℂ) (Γ : ℝ) (z : ℂ) : ℂ :=
  sharpAirfoilCylinderVelocity a c Q Γ z / sharpAirfoilJacobian a z

/-- The circulation selected by the removable singularity at the trailing edge. -/
def sharpAirfoilKuttaCirculation (a : ℝ) (c Q : ℂ) : ℝ :=
  4 * Real.pi * (Q * ((a : ℂ) - c)).im

/-- The regular velocity after canceling the common zero. -/
def sharpAirfoilRegularVelocity (a : ℝ) (c Q : ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * (Q * (z - c) + conj (Q * ((a : ℂ) - c))) / ((z - c) ^ 2 * (z + a))

/-- The physical conjugate velocity on the image of the closed exterior. -/
def sharpAirfoilVelocity (a : ℝ) (c Q : ℂ) (w : ℂ) : ℂ :=
  sharpAirfoilRegularVelocity a c Q
    (Function.invFunOn (sharpAirfoilMap a) (sharpAirfoilClosedExterior a c) w)

/-- Counterclockwise traversal of the body contour in the physical plane. -/
def sharpAirfoilContour (a : ℝ) (c : ℂ) (θ : ℝ) : ℂ :=
  sharpAirfoilMap a (circleMap c (sharpAirfoilRadius a c) θ)

def sharpAirfoilContourTangent (a : ℝ) (c : ℂ) (θ : ℝ) : ℂ :=
  sharpAirfoilJacobian a (circleMap c (sharpAirfoilRadius a c) θ) *
    (circleMap 0 (sharpAirfoilRadius a c) θ * I)

/-- Bernoulli pressure and the pressure force on the whole mapped contour. -/
def sharpAirfoilPressure (a : ℝ) (c Q : ℂ) (ρ pInf : ℝ) (w : ℂ) : ℝ :=
  pInf + ρ / 2 * (‖Q‖ ^ 2 - ‖sharpAirfoilVelocity a c Q w‖ ^ 2)

def sharpAirfoilForce (a : ℝ) (c Q : ℂ) (ρ pInf : ℝ) : ℂ :=
  pressureForceOnContour (sharpAirfoilPressure a c Q ρ pInf)
    (sharpAirfoilContour a c) (sharpAirfoilContourTangent a c) 0 (2 * Real.pi)

/-- The chord used for the symmetric body joins the mapped real endpoints. -/
def sharpAirfoilChord (a : ℝ) (c : ℂ) : ℝ :=
  ‖sharpAirfoilMap a a - sharpAirfoilMap a (2 * c - a)‖

/-- The Joukowski map is regular off its trailing point on the closed exterior.
The image contour has zero tangent exactly at the sharp edge. -/
theorem sharp_airfoil_geometry (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    0 < sharpAirfoilRadius a c ∧
    (a : ℂ) ∈ sharpAirfoilClosedExterior a c ∧
    -(a : ℂ) ∉ sharpAirfoilClosedExterior a c ∧
    0 ∉ sharpAirfoilClosedExterior a c ∧
    Set.InjOn (sharpAirfoilMap a) (sharpAirfoilClosedExterior a c) ∧
    (∀ z ∈ sharpAirfoilClosedExterior a c, HasDerivAt (sharpAirfoilMap a)
      (sharpAirfoilJacobian a z) z ∧ (sharpAirfoilJacobian a z = 0 ↔ z = a)) ∧
    sharpAirfoilContour a c 0 = sharpAirfoilContour a c (2 * Real.pi) ∧
    (∀ θ, HasDerivAt (sharpAirfoilContour a c) (sharpAirfoilContourTangent a c θ) θ ∧
      (sharpAirfoilContourTangent a c θ = 0 ↔ sharpAirfoilContour a c θ = 2 * (a : ℂ))) := by
  sorry

/-- Both sides have the same limiting secant ray at the trailing edge. -/
theorem sharp_airfoil_trailing_secant (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    Tendsto (fun t : ℝ => (sharpAirfoilMap a
      (c + ((a : ℂ) - c) * Complex.exp ((t : ℂ) * I)) - 2 * (a : ℂ)) / (t : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-((a : ℂ) - c) ^ 2 / (a : ℂ))) := by
  sorry

/-- Local boundedness is equivalent to the unique Kutta circulation. The regularization
and finite trailing-edge velocity are explicit. -/
theorem sharp_airfoil_kutta_selection (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    (∀ Γ : ℝ, ((sharpAirfoilQuotientVelocity a c Q Γ) =O[
        𝓝[sharpAirfoilExterior a c] (a : ℂ)] fun _ => (1 : ℂ)) ↔
      Γ = sharpAirfoilKuttaCirculation a c Q) ∧
    (∀ z ∈ sharpAirfoilExterior a c,
      sharpAirfoilQuotientVelocity a c Q (sharpAirfoilKuttaCirculation a c Q) z =
        sharpAirfoilRegularVelocity a c Q z) ∧
    Tendsto (sharpAirfoilQuotientVelocity a c Q (sharpAirfoilKuttaCirculation a c Q))
      (𝓝[sharpAirfoilExterior a c] (a : ℂ))
      (𝓝 (((a * (Q * ((a : ℂ) - c)).re : ℝ) : ℂ) / ((a : ℂ) - c) ^ 2)) := by
  sorry

/-- Integrating over the actual body gives its circulation and its oriented pressure force. -/
theorem sharp_airfoil_pressure_force (a : ℝ) (c Q : ℂ) (ρ pInf : ℝ)
    (ha : 0 < a) (hc : c.re < 0) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, sharpAirfoilVelocity a c Q (sharpAirfoilContour a c θ) *
        sharpAirfoilContourTangent a c θ) = (sharpAirfoilKuttaCirculation a c Q : ℂ) ∧
    sharpAirfoilForce a c Q ρ pInf = -I * (ρ : ℂ) * sharpAirfoilKuttaCirculation a c Q * conj Q := by
  sorry

/-- The symmetric body has zero streamwise drag. Its signed, chord-normalized lift
matches the supplied exact finite-thickness expression. -/
theorem sharp_airfoil_symmetric_lift (a b U α ρ pInf : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hU : 0 < U) (hρ : 0 < ρ) :
    let c : ℂ := (-b : ℝ)
    let Q := sharpAirfoilIncidence U α
    let F := sharpAirfoilForce a c Q ρ pInf
    (F * Q).re = 0 ∧
    (F * Q).im / U = 4 * Real.pi * ρ * U ^ 2 * (a + b) * Real.sin α ∧
    ((F * Q).im / U) / (ρ / 2 * U ^ 2 * sharpAirfoilChord a c) =
      Stoodfast.Fields.Fluids.Airfoil.liftCoeff α (b / a) 0 := by
  sorry

end Coelestis.ContinuumMechanics
