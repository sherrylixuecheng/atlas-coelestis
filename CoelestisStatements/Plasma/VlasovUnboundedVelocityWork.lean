import Mathlib

/-!
# PL-63 · Kinetic work for periodic Vlasov transport with unbounded velocities (part of PL-05)

The velocity integration by parts is taken over [-R,R] and then passed
to the improper limit. Integrability of the differentiated moment and
the current, plus decay of v² f at both velocity infinities, eliminate
the boundary term. Spatial periodicity and Fubini eliminate the transport
term. Temporal differentiation under the phase integral is supplied.
Combining this with the electrostatic work cancellation yields energy
conservation under the corresponding field hypotheses.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter intervalIntegral
open scoped Topology

/-- Velocity integration by parts on the whole line under two-sided moment decay. -/
theorem vlasov_velocity_moment_parts (f df : ℝ → ℝ)
    (hDeriv : ∀ v, HasDerivAt f (df v) v)
    (hMoment : Integrable (fun v => v ^ 2 / 2 * df v))
    (hCurrent : Integrable (fun v => v * f v))
    (hPos : Tendsto (fun v => v ^ 2 / 2 * f v) atTop (𝓝 0))
    (hNeg : Tendsto (fun v => v ^ 2 / 2 * f v) atBot (𝓝 0)) :
    (∫ v, v ^ 2 / 2 * df v) = -(∫ v, v * f v) := by
  sorry

/-- Unbounded-velocity kinetic work after cancellation of spatial and velocity fluxes. -/
theorem vlasov_unbounded_periodic_kinetic_work
    {f ft fx fv : ℝ → ℝ → ℝ} {E K : ℝ → ℝ} {t : ℝ}
    (hspace : ∀ x v, HasDerivAt (fun y => f y v) (fx x v) x)
    (hvelocity : ∀ x v, HasDerivAt (f x) (fv x v) v)
    (hvlasov : ∀ x v, ft x v + v * fx x v + E x * fv x v = 0)
    (hperiodic : ∀ v, f 1 v = f 0 v)
    (hspaceInt : ∀ v, IntervalIntegrable (fun x => v ^ 3 / 2 * fx x v) volume 0 1)
    (hfirstInt : ∀ x, Integrable (fun v => v ^ 3 / 2 * fx x v))
    (hvelInt : ∀ x, Integrable (fun v => v ^ 2 / 2 * fv x v))
    (hcurInt : ∀ x, Integrable (fun v => v * f x v))
    (hPos : ∀ x, Tendsto (fun v => v ^ 2 / 2 * f x v) atTop (𝓝 0))
    (hNeg : ∀ x, Tendsto (fun v => v ^ 2 / 2 * f x v) atBot (𝓝 0))
    (hproductInt : Integrable (fun p : ℝ × ℝ => p.2 ^ 3 / 2 * fx p.1 p.2)
      ((volume.restrict (Set.uIoc 0 1)).prod volume))
    (hfluxInt : IntervalIntegrable (fun x => ∫ v, v ^ 3 / 2 * fx x v) volume 0 1)
    (hworkInt : IntervalIntegrable (fun x => E x * ∫ v, v * f x v) volume 0 1)
    (htime : HasDerivAt K (∫ x in (0 : ℝ)..1, ∫ v, v ^ 2 / 2 * ft x v) t) :
    HasDerivAt K (∫ x in (0 : ℝ)..1, E x * ∫ v, v * f x v) t := by
  sorry

end Coelestis.Plasma
