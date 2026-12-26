import CoelestisStatements.ClassicalDynamics.NoseHoover
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-!
# Nosé–Hoover orbits that do not sample the canonical ensemble (MD-07)

Theory: the stationary extended density does not make time averages canonical. At a critical
point of the potential the physical variables stay at rest while the thermostat drifts linearly.
For two degrees of freedom in a central potential the angular momentum obeys `L' = -ξ L`, so its
sign is preserved by every orbit.
Assumptions: equal masses, one thermostat, the vector field of MD-07.1; the orbit is given on the
whole real line. The averaging result keeps the integrability hypothesis of MD-07.4.
Results: the rest orbit, preservation of the sign of `L`, and for every orbit with `L(0) > 0` a
bounded observable with time average `1` and canonical average `0`.
Proof sketch: integrating factor for `L`; the canonical integral is odd under `p ↦ -p`.
Not covered: global existence of orbits, one-dimensional potentials (known through KAM theory).
Catalogue id: MD-07. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.ClassicalDynamics

open MeasureTheory Filter
open scoped Topology

/-- Orbits of the Nosé–Hoover vector field used in `noseHooverFluxDiv`. -/
def IsNoseHooverOrbit {n : ℕ} (m β Q : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) (ξ : ℝ → ℝ) : Prop :=
  ∀ t, (∀ i, HasDerivAt (fun s => q s i) (p t i / m) t) ∧
    (∀ i, HasDerivAt (fun s => p s i)
      (-fderiv ℝ U (q t) (EuclideanSpace.single i 1) - ξ t * p t i) t) ∧
    HasDerivAt ξ ((‖p t‖ ^ 2 / m - n / β) / Q) t

/-- Angular momentum in the plane. -/
def planarAngularMomentum (q p : EuclideanSpace ℝ (Fin 2)) : ℝ := q 0 * p 1 - q 1 * p 0

/-- At a critical point of the potential the physical variables rest forever. -/
theorem noseHoover_rest_orbit {n : ℕ} (m β Q ξ₀ : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n)) (hCritical : fderiv ℝ U q₀ = 0) :
    IsNoseHooverOrbit m β Q U (fun _ => q₀) (fun _ => 0)
      (fun t => ξ₀ + (0 - n / β) / Q * t) := by
  sorry

/-- In a central planar potential the angular momentum is damped by the thermostat variable. -/
theorem noseHoover_angularMomentum_hasDerivAt {m β Q : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCentral : ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 * fderiv ℝ U x (EuclideanSpace.single 1 1) =
        x 1 * fderiv ℝ U x (EuclideanSpace.single 0 1))
    {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {ξ : ℝ → ℝ}
    (hOrbit : IsNoseHooverOrbit m β Q U q p ξ) (t : ℝ) :
    HasDerivAt (fun s => planarAngularMomentum (q s) (p s))
      (-ξ t * planarAngularMomentum (q t) (p t)) t := by
  sorry

/-- The angular momentum keeps its sign along the whole orbit. -/
theorem noseHoover_angularMomentum_pos {m β Q : ℝ} {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCentral : ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 * fderiv ℝ U x (EuclideanSpace.single 1 1) =
        x 1 * fderiv ℝ U x (EuclideanSpace.single 0 1))
    {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {ξ : ℝ → ℝ}
    (hOrbit : IsNoseHooverOrbit m β Q U q p ξ)
    (hStart : 0 < planarAngularMomentum (q 0) (p 0)) (t : ℝ) :
    0 < planarAngularMomentum (q t) (p t) := by
  sorry

/-- The canonical integral of the sign of the angular momentum vanishes. -/
theorem canonical_integral_sign_angularMomentum (m β : ℝ) (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hA : Integrable (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      Real.sign (planarAngularMomentum x.1 x.2) * langevinGibbsEuclid m β U x.1 x.2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      Real.sign (planarAngularMomentum x.1 x.2) * langevinGibbsEuclid m β U x.1 x.2) = 0 := by
  sorry

/-- Counterexample to orbitwise canonical sampling: along every orbit with positive initial
angular momentum the sign of the angular momentum has time average `1`, and its canonical
average is `0`. -/
theorem noseHoover_central_time_average_fails {m β Q : ℝ} {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCentral : ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 * fderiv ℝ U x (EuclideanSpace.single 1 1) =
        x 1 * fderiv ℝ U x (EuclideanSpace.single 0 1))
    (hA : Integrable (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      Real.sign (planarAngularMomentum x.1 x.2) * langevinGibbsEuclid m β U x.1 x.2))
    {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {ξ : ℝ → ℝ}
    (hOrbit : IsNoseHooverOrbit m β Q U q p ξ)
    (hStart : 0 < planarAngularMomentum (q 0) (p 0)) :
    Tendsto (fun t => (∫ s in (0 : ℝ)..t,
        Real.sign (planarAngularMomentum (q s) (p s))) / t) atTop (𝓝 1) ∧
      ¬ Tendsto (fun t => (∫ s in (0 : ℝ)..t,
          Real.sign (planarAngularMomentum (q s) (p s))) / t) atTop
        (𝓝 ((∫ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            Real.sign (planarAngularMomentum x.1 x.2) * langevinGibbsEuclid m β U x.1 x.2) /
          ∫ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            langevinGibbsEuclid m β U x.1 x.2)) := by
  sorry

end Coelestis.ClassicalDynamics
