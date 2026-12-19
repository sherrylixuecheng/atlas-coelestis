import CoelestisStatements.Plasma.VlasovUnboundedVelocityWork
import CoelestisStatements.Plasma.VlasovPoissonConservation

/-!
# PL-05 · Self-consistent energy in periodic 1D Vlasov–Poisson

The velocity domain is the whole line. Integrating Vlasov over velocity
gives the charge continuity equation. Differentiate Gauss's law and
commute the mixed derivatives of the smooth electric field to obtain
the field work identity. The existing unbounded-velocity kinetic work
then cancels it. The regularity conditions specify the exchanges of
differentiation and integration and the velocity tails.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def vlasovDensity (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ v, f t x v

noncomputable def vlasovCurrent (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ v, v * f t x v

noncomputable def vlasovKineticEnergy (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ v, v ^ 2 / 2 * f t x v

private theorem vlasov_derivative_integral_zero (f f' : ℝ → ℝ)
    (hd : ∀ v, HasDerivAt f (f' v) v) (hi : Integrable f')
    (hpos : Tendsto f atTop (𝓝 0)) (hneg : Tendsto f atBot (𝓝 0)) :
    (∫ v, f' v) = 0 := by
  sorry

/-- At any fixed position, velocity integration gives the continuity equation. -/
theorem vlasov_unbounded_continuity_at (f ft fx fv : ℝ → ℝ → ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (t x : ℝ)
    (hvel : ∀ v, HasDerivAt (f t x) (fv t x v) v)
    (hV : ∀ v, ft t x v + v * fx t x v + E (t, x) * fv t x v = 0)
    (hiv : Integrable (fv t x)) (hix : Integrable (fun v => v * fx t x v))
    (hpos : Tendsto (f t x) atTop (𝓝 0)) (hneg : Tendsto (f t x) atBot (𝓝 0))
    (hρ : HasDerivAt (fun s => vlasovDensity f s x) (∫ v, ft t x v) t)
    (hj : HasDerivAt (vlasovCurrent f t) (∫ v, v * fx t x v) x) :
    HasDerivAt (fun s => vlasovDensity f s x) (-deriv (vlasovCurrent f t) x) t := by
  sorry

/-- Gauss's law and charge continuity determine the spatial derivative
of the time derivative of the electric field. -/
theorem vlasov_poisson_mixed_field_derivative (E : ℝ × ℝ → ℝ)
    (ρ j : ℝ → ℝ → ℝ) (background : ℝ)
    (hE : ContDiff ℝ 2 E)
    (hGauss : ∀ t x, fderiv ℝ E (t, x) (0, 1) = ρ t x - background)
    (hContinuity : ∀ t x, HasDerivAt (fun s => ρ s x) (-deriv (j t) x) t)
    (t x : ℝ) :
    HasDerivAt (fun y => fderiv ℝ E (t, y) (1, 0)) (-deriv (j t) x) x := by
  sorry

/-- Total energy of a smooth self-consistent periodic solution with
unbounded velocities and integrable moments. -/
theorem vlasov_poisson_unbounded_total_energy (f ft fx fv : ℝ → ℝ → ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (background : ℝ)
    (hE : ContDiff ℝ 2 E)
    (hmean : ∀ t, (∫ x in (0 : ℝ)..1, E (t, x)) = 0)
    (hGauss : ∀ t x, fderiv ℝ E (t, x) (0, 1) = vlasovDensity f t x - background)
    (hx : ∀ t x v, HasDerivAt (fun y => f t y v) (fx t x v) x)
    (hv : ∀ t x v, HasDerivAt (f t x) (fv t x v) v)
    (hPDE : ∀ t x v, ft t x v + v * fx t x v + E (t, x) * fv t x v = 0)
    (hperiodic : ∀ t v, f t 1 v = f t 0 v)
    (hDensityTime : ∀ t x, HasDerivAt (fun s => vlasovDensity f s x) (∫ v, ft t x v) t)
    (hCurrentSpace : ∀ t x, HasDerivAt (vlasovCurrent f t) (∫ v, v * fx t x v) x)
    (hDensityFlux : ∀ t x, Integrable (fv t x))
    (hCurrentFlux : ∀ t x, Integrable (fun v => v * fx t x v))
    (hpos : ∀ t x, Tendsto (f t x) atTop (𝓝 0))
    (hneg : ∀ t x, Tendsto (f t x) atBot (𝓝 0))
    (hspaceInt : ∀ t v, IntervalIntegrable (fun x => v ^ 3 / 2 * fx t x v) volume 0 1)
    (hfirstInt : ∀ t x, Integrable (fun v => v ^ 3 / 2 * fx t x v))
    (hvelInt : ∀ t x, Integrable (fun v => v ^ 2 / 2 * fv t x v))
    (hcurInt : ∀ t x, Integrable (fun v => v * f t x v))
    (hweightedPos : ∀ t x, Tendsto (fun v => v ^ 2 / 2 * f t x v) atTop (𝓝 0))
    (hweightedNeg : ∀ t x, Tendsto (fun v => v ^ 2 / 2 * f t x v) atBot (𝓝 0))
    (hproductInt : ∀ t, Integrable (fun z : ℝ × ℝ => z.2 ^ 3 / 2 * fx t z.1 z.2)
      ((volume.restrict (Set.uIoc 0 1)).prod volume))
    (hfluxInt : ∀ t, IntervalIntegrable (fun x => ∫ v, v ^ 3 / 2 * fx t x v) volume 0 1)
    (hworkInt : ∀ t, IntervalIntegrable (fun x => E (t, x) * vlasovCurrent f t x) volume 0 1)
    (hKineticTime : ∀ t, HasDerivAt (vlasovKineticEnergy f)
      (∫ x in (0 : ℝ)..1, ∫ v, v ^ 2 / 2 * ft t x v) t)
    (hFieldTime : ∀ t, HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, E (s, x) ^ 2 / 2)
      (∫ x in (0 : ℝ)..1, E (t, x) * fderiv ℝ E (t, x) (1, 0)) t)
    (t s : ℝ) :
    vlasovKineticEnergy f t + (∫ x in (0 : ℝ)..1, E (t, x) ^ 2 / 2) =
      vlasovKineticEnergy f s + (∫ x in (0 : ℝ)..1, E (s, x) ^ 2 / 2) := by
  sorry

/-- Periodic one-dimensional Casimir conservation on the whole velocity line.
The hypotheses on the composed distribution specify its tails and the
differentiation under the integrals, and allow the identity Casimir (mass). -/
theorem vlasov_unbounded_periodic_casimir (f ft fx fv : ℝ → ℝ → ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (G : ℝ → ℝ)
    (hG : Differentiable ℝ G)
    (hv : ∀ t x v, HasDerivAt (f t x) (fv t x v) v)
    (hPDE : ∀ t x v, ft t x v + v * fx t x v + E (t, x) * fv t x v = 0)
    (hperiodic : ∀ t v, f t 1 v = f t 0 v)
    (hvelInt : ∀ t x, Integrable (fun v => deriv G (f t x v) * fv t x v))
    (hfluxInt : ∀ t x, Integrable (fun v => v * (deriv G (f t x v) * fx t x v)))
    (hpos : ∀ t x, Tendsto (fun v => G (f t x v)) atTop (𝓝 0))
    (hneg : ∀ t x, Tendsto (fun v => G (f t x v)) atBot (𝓝 0))
    (hTime : ∀ t x, HasDerivAt (fun s => ∫ v, G (f s x v))
      (∫ v, deriv G (f t x v) * ft t x v) t)
    (hSpace : ∀ t x, HasDerivAt (fun y => ∫ v, v * G (f t y v))
      (∫ v, v * (deriv G (f t x v) * fx t x v)) x)
    (hSpaceInt : ∀ t, IntervalIntegrable (fun x => ∫ v, v * (deriv G (f t x v) * fx t x v))
      volume 0 1)
    (hPhaseTime : ∀ t, HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, ∫ v, G (f s x v))
      (∫ x in (0 : ℝ)..1, ∫ v, deriv G (f t x v) * ft t x v) t)
    (t s : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ v, G (f t x v)) = ∫ x in (0 : ℝ)..1, ∫ v, G (f s x v) := by
  sorry

end Coelestis.Plasma
