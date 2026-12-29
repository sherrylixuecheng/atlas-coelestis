import CoelestisStatements.ContinuumMechanics.KuttaJoukowskiSharpAirfoil
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# FL-12 · Physical inverse and exact lift coefficient for a cambered Joukowski airfoil

The closed cylinder exterior is separated from the map pole. The Joukowski map grows
at infinity on that exterior and is a proper embedding. Its inverse on the physical
image is continuous, and on the open exterior image it is analytic. This permits the
sharp-airfoil velocity limit and the circulation selection to be stated on the actual
physical plane, including the approach to the tip.

For scale a > 0, thickness ε > 0, and any camber δ, the cylinder center is
c = −a ε + i a δ. The reference chord is the displacement between the mapped points
a and 2c−a, which are diametrically opposite in the cylinder plane. It is an endpoint
chord between these two mapped surface points. Bernoulli pressure
on the actual mapped contour supplies the lift in the free-stream frame. Dividing by
half the density times the squared speed and the endpoint chord gives the full
finite-thickness and finite-camber formula of Stoodfast. No small-angle expansion
or small-camber hypothesis is used.

Catalogue id: FL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Set Asymptotics Bornology Topology
open scoped ComplexConjugate

namespace Coelestis.ContinuumMechanics

/-- The actual mapped closed cylinder exterior in the physical plane. -/
def camberedAirfoilClosedImage (a : ℝ) (c : ℂ) : Set ℂ :=
  sharpAirfoilMap a '' sharpAirfoilClosedExterior a c

/-- The actual mapped open cylinder exterior in the physical plane. -/
def camberedAirfoilExterior (a : ℝ) (c : ℂ) : Set ℂ :=
  sharpAirfoilMap a '' sharpAirfoilExterior a c

/-- The inverse on the mapped closed exterior, where the preimage is unique. -/
def camberedAirfoilInverse (a : ℝ) (c : ℂ) (w : ℂ) : ℂ :=
  Function.invFunOn (sharpAirfoilMap a) (sharpAirfoilClosedExterior a c) w

/-- The physical conjugate velocity for a trial circulation on the open mapped exterior. -/
def camberedAirfoilTrialVelocity (a : ℝ) (c Q : ℂ) (Γ : ℝ) (w : ℂ) : ℂ :=
  sharpAirfoilQuotientVelocity a c Q Γ (camberedAirfoilInverse a c w)

/-- The displaced preimage circle with positive thickness and signed camber. -/
def camberedAirfoilCenter (a ε δ : ℝ) : ℂ := ((-a * ε : ℝ) : ℂ) + (a * δ : ℝ) * I

/-- The selected pressure lift in the free-stream frame. -/
def camberedAirfoilLift (a ε δ U α ρ pInf : ℝ) : ℝ :=
  let Q := sharpAirfoilIncidence U α
  (sharpAirfoilForce a (camberedAirfoilCenter a ε δ) Q ρ pInf * Q).im / U

/-- The lift coefficient based on the endpoint chord. -/
def camberedAirfoilLiftCoefficient (a ε δ U α ρ pInf : ℝ) : ℝ :=
  camberedAirfoilLift a ε δ U α ρ pInf /
    (ρ / 2 * U ^ 2 * sharpAirfoilChord a (camberedAirfoilCenter a ε δ))

/-- Actual closed-exterior properness, homeomorphism onto the physical image, and
continuous inverse given by the selected preimage function. -/
theorem cambered_airfoil_closed_inverse (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    IsProperMap (fun z : sharpAirfoilClosedExterior a c => sharpAirfoilMap a z) ∧
    ContinuousOn (camberedAirfoilInverse a c) (camberedAirfoilClosedImage a c) ∧
    Set.LeftInvOn (camberedAirfoilInverse a c) (sharpAirfoilMap a)
      (sharpAirfoilClosedExterior a c) ∧
    Set.RightInvOn (camberedAirfoilInverse a c) (sharpAirfoilMap a)
      (camberedAirfoilClosedImage a c) ∧
    (∃ h : sharpAirfoilClosedExterior a c ≃ₜ camberedAirfoilClosedImage a c,
      ∀ z, (h z : ℂ) = sharpAirfoilMap a z) := by
  sorry

/-- The actual open mapped exterior is open and there the inverse is complex analytic. -/
theorem cambered_airfoil_analytic_inverse (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    IsOpen (camberedAirfoilExterior a c) ∧
    AnalyticOnNhd ℂ (camberedAirfoilInverse a c) (camberedAirfoilExterior a c) := by
  sorry

/-- Local boundedness of the physical-plane trial velocity selects the same circulation.
The selected physical velocity has a finite tip limit and extends continuously to the
closed mapped exterior. -/
theorem cambered_airfoil_physical_kutta (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    (∀ Γ : ℝ, ((camberedAirfoilTrialVelocity a c Q Γ) =O[
        𝓝[camberedAirfoilExterior a c] (2 * (a : ℂ))] fun _ => (1 : ℂ)) ↔
      Γ = sharpAirfoilKuttaCirculation a c Q) ∧
    (∀ w ∈ camberedAirfoilExterior a c,
      camberedAirfoilTrialVelocity a c Q (sharpAirfoilKuttaCirculation a c Q) w =
        sharpAirfoilVelocity a c Q w) ∧
    ContinuousOn (sharpAirfoilVelocity a c Q) (camberedAirfoilClosedImage a c) ∧
    Tendsto (sharpAirfoilVelocity a c Q)
      (𝓝[camberedAirfoilExterior a c] (2 * (a : ℂ)))
      (𝓝 (((a * (Q * ((a : ℂ) - c)).re : ℝ) : ℂ) / ((a : ℂ) - c) ^ 2)) := by
  sorry

/-- Both reference endpoints lie on the actual cylinder, and the physical chord has
the exact norm of their mapped difference and the equivalent factorized length. -/
theorem cambered_airfoil_mapped_chord (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    (a : ℂ) ∈ Metric.sphere c (sharpAirfoilRadius a c) ∧
    2 * c - (a : ℂ) ∈ Metric.sphere c (sharpAirfoilRadius a c) ∧
    0 < sharpAirfoilChord a c ∧
    sharpAirfoilChord a c = 4 * ‖(a : ℂ) - c‖ ^ 2 / ‖2 * c - (a : ℂ)‖ := by
  sorry

/-- The true pressure force gives the full finite-thickness and camber lift coefficient
for the endpoint chord, with the sign fixed by the stated incidence convention. -/
theorem cambered_airfoil_lift_coeff (a ε δ U α ρ pInf : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (hU : 0 < U) (hρ : 0 < ρ) :
    let c := camberedAirfoilCenter a ε δ
    let Q := sharpAirfoilIncidence U α
    (sharpAirfoilForce a c Q ρ pInf * Q).re = 0 ∧
    camberedAirfoilLift a ε δ U α ρ pInf =
      4 * Real.pi * ρ * U ^ 2 * a * ((1 + ε) * Real.sin α + δ * Real.cos α) ∧
    camberedAirfoilLiftCoefficient a ε δ U α ρ pInf =
      Stoodfast.Fields.Fluids.Airfoil.liftCoeff α ε δ := by
  sorry

end Coelestis.ContinuumMechanics
