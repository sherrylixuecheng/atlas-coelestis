import CoelestisStatements.Plasma.VlasovKineticWork
import CoelestisStatements.Plasma.VlasovPoissonConservation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# PL-25 · Energy conservation for periodic 1D Vlasov–Poisson with the kinetic step derived

**Theory.** For the periodic one-dimensional Vlasov–Poisson system the total energy
`∫∫ (v²/2) f + ∫ E²/2` is conserved: `dK/dt = ∫ E j` by integrating the Vlasov equation against
`v²/2` (periodicity in `x`, integration by parts in `v`), and `∫ E ∂ₜE = -∫ E j` by the field
equations.

`vlasov_poisson_total_energy_conserved` (formerly PL-25.3, wrapper PL-25.8) takes the kinetic
step `dK/dt = ∫ E j` as the hypothesis
`hkinetic`, for an abstract `K` and `j`. `vlasov_periodic_kinetic_work` (PL-37) derives
it in the same geometry, but still takes the exchange of `d/dt` with the phase-space integral and
seven integrability conditions as hypotheses. This module discharges all of these for continuous
derivatives, with `K` and `j` the actual moments of `f`.

**Setting and assumptions (same geometry as PL-25).** Position period one (`f(t, 1, v) =
f(t, 0, v)`), velocity interval `[a, b]` with `f = 0` at both ends, unit mass and charge, Vlasov
equation `∂ₜf + v ∂ₓf + E ∂ᵥf = 0` with the partial derivatives `ft`, `fx`, `fv` given as
`HasDerivAt` and jointly continuous in `(t, x, v)`, `f` jointly continuous. Current
`j = ∫ₐᵇ v f dv` (`vlasovIntervalCurrent`) and kinetic energy `K = ∫₀¹∫ₐᵇ (v²/2) f`
(`vlasovIntervalKinetic`). For the energy theorem, the field `E` and its time derivative `Et` are
jointly continuous, `E` has zero spatial mean, and the differentiated Gauss–continuity relation
`∂ₓ∂ₜE = -∂ₓ j` holds (`hgauss`, as in PL-25.8, now with the actual current).

**Derived here.**
* `vlasov_interval_kinetic_work_of_vlasov`: `dK/dt = ∫₀¹ E j`. Differentiation under both interval
  integrals is proved from joint continuity (a uniform bound on a compact box); the integrability
  hypotheses of PL-37 follow from continuity; PL-37 does the integration by parts.
* `vlasov_interval_poisson_energy_conserved`: `K + ∫₀¹ E²/2` is constant. The kinetic step is the
  theorem above; differentiability of `j` in `x` and of the field energy in `t` are proved the
  same way; PL-25.8 gives the field-work cancellation.

**Not covered.** Existence of solutions; derivation of `hgauss` from Gauss's law and the
continuity equation (the unbounded-velocity version is `VlasovPoissonSelfConsistentEnergy`,
PL-42); unbounded velocities; higher dimensions (PL-05).

Catalogue ids: PL-25.4, PL-25.5; wrappers PL-25.6–PL-25.8 (formerly PL-25.1–PL-25.3,
GPT-6.2 Sol medium). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory intervalIntegral

/-- Current `j(t, x) = ∫ₐᵇ v f(t, x, v) dv` on the velocity interval `[a, b]`. -/
noncomputable def vlasovIntervalCurrent (f : ℝ → ℝ → ℝ → ℝ) (a b t x : ℝ) : ℝ :=
  ∫ v in a..b, v * f t x v

/-- Kinetic energy `∫₀¹ ∫ₐᵇ (v²/2) f(t, x, v) dv dx` over one spatial period. -/
noncomputable def vlasovIntervalKinetic (f : ℝ → ℝ → ℝ → ℝ) (a b t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ v in a..b, v ^ 2 / 2 * f t x v

/-- The kinetic-energy step of PL-25, derived from the Vlasov equation. -/
theorem vlasov_interval_kinetic_work_of_vlasov {f ft fx fv : ℝ → ℝ → ℝ → ℝ}
    {E : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hft : Continuous fun p : ℝ × ℝ × ℝ => ft p.1 p.2.1 p.2.2)
    (hfx : Continuous fun p : ℝ × ℝ × ℝ => fx p.1 p.2.1 p.2.2)
    (hfv : Continuous fun p : ℝ × ℝ × ℝ => fv p.1 p.2.1 p.2.2)
    (hE : ∀ t, Continuous (E t))
    (htimeD : ∀ t x v, HasDerivAt (fun s ↦ f s x v) (ft t x v) t)
    (hspace : ∀ t x v, HasDerivAt (fun y ↦ f t y v) (fx t x v) x)
    (hvelocity : ∀ t x v, HasDerivAt (f t x) (fv t x v) v)
    (hvlasov : ∀ t x v, ft t x v + v * fx t x v + E t x * fv t x v = 0)
    (hperiodic : ∀ t v, f t 1 v = f t 0 v)
    (hleft : ∀ t x, f t x a = 0) (hright : ∀ t x, f t x b = 0) (t : ℝ) :
    HasDerivAt (vlasovIntervalKinetic f a b)
      (∫ x in (0 : ℝ)..1, E t x * vlasovIntervalCurrent f a b t x) t := by
  sorry

/-- Energy conservation for periodic one-dimensional Vlasov–Poisson with the kinetic step
derived from the Vlasov equation. -/
theorem vlasov_interval_poisson_energy_conserved {f ft fx fv : ℝ → ℝ → ℝ → ℝ}
    {E Et : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hft : Continuous fun p : ℝ × ℝ × ℝ => ft p.1 p.2.1 p.2.2)
    (hfx : Continuous fun p : ℝ × ℝ × ℝ => fx p.1 p.2.1 p.2.2)
    (hfv : Continuous fun p : ℝ × ℝ × ℝ => fv p.1 p.2.1 p.2.2)
    (hE : Continuous (Function.uncurry E)) (hEt : Continuous (Function.uncurry Et))
    (htimeD : ∀ t x v, HasDerivAt (fun s ↦ f s x v) (ft t x v) t)
    (hspace : ∀ t x v, HasDerivAt (fun y ↦ f t y v) (fx t x v) x)
    (hvelocity : ∀ t x v, HasDerivAt (f t x) (fv t x v) v)
    (hvlasov : ∀ t x v, ft t x v + v * fx t x v + E t x * fv t x v = 0)
    (hperiodic : ∀ t v, f t 1 v = f t 0 v)
    (hleft : ∀ t x, f t x a = 0) (hright : ∀ t x, f t x b = 0)
    (hfieldD : ∀ t x, HasDerivAt (fun s ↦ E s x) (Et t x) t)
    (hmean : ∀ t, (∫ x in (0 : ℝ)..1, E t x) = 0)
    (hgauss : ∀ t x, HasDerivAt (Et t) (-deriv (vlasovIntervalCurrent f a b t) x) x)
    (t s : ℝ) :
    vlasovIntervalKinetic f a b t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
      vlasovIntervalKinetic f a b s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2) := by
  sorry

/-! ## PL-25 hypothesis versions re-exposed

Wrappers, with the hypotheses of the originals intact, of the three theorems of
`Plasma.VlasovPoissonConservation` (written by GPT-6.2 Sol medium), so that every PL-25
proposition lives in this module. -/

/-- PL-25.6 (formerly PL-25.1). Conservation of the Casimir integrals ∫∫ C(f) for periodic Vlasov
transport on a velocity interval, with the time-derivative exchange and integrability as
hypotheses.
Wrapper of `vlasov_periodic_casimir_conserved` (`VlasovPoissonConservation`). -/
theorem vie_vlasov_periodic_casimir_conserved
    {f ft fx fv : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {a b : ℝ}
    (hC : Differentiable ℝ C)
    (hspace : ∀ t x v, HasDerivAt (fun y ↦ f t y v) (fx t x v) x)
    (hvelocity : ∀ t x v, HasDerivAt (f t x) (fv t x v) v)
    (hvlasov : ∀ t x v, ft t x v + v * fx t x v + E t x * fv t x v = 0)
    (hperiodic : ∀ t v, f t 1 v = f t 0 v)
    (hleft : ∀ t x, f t x a = 0) (hright : ∀ t x, f t x b = 0)
    (hspace_int : ∀ t v, IntervalIntegrable (fun x ↦ v * (deriv C (f t x v) * fx t x v))
      volume 0 1)
    (hfirst_int : ∀ t x, IntervalIntegrable (fun v ↦ v * (deriv C (f t x v) * fx t x v))
      volume a b)
    (hvelocity_int : ∀ t x, IntervalIntegrable
      (fun v ↦ E t x * (deriv C (f t x v) * fv t x v)) volume a b)
    (hproduct_int : ∀ t, IntegrableOn
      (fun p : ℝ × ℝ ↦ p.2 * (deriv C (f t p.1 p.2) * fx t p.1 p.2))
      (Set.uIoc 0 1 ×ˢ Set.uIoc a b))
    (htime : ∀ t, HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f s x v))
      (∫ x in (0 : ℝ)..1, ∫ v in a..b, deriv C (f t x v) * ft t x v) t)
    (t s : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f t x v)) =
      (∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f s x v)) := by
  sorry

/-- PL-25.7 (formerly PL-25.2). Field work cancellation ∫ E ∂ₜE + ∫ E j = 0 from the differentiated
Gauss–continuity relation and zero-mean field.
Wrapper of `vlasov_poisson_field_work_cancel` (`VlasovPoissonConservation`). -/
theorem vie_vlasov_poisson_field_work_cancel {E Et j : ℝ → ℝ}
    (hmean : (∫ x in (0 : ℝ)..1, E x) = 0)
    (het : IntervalIntegrable (fun x ↦ E x * Et x) volume 0 1)
    (hj : IntervalIntegrable (fun x ↦ E x * j x) volume 0 1)
    (hgauss : ∀ x, HasDerivAt Et (-deriv j x) x)
    (hcurrent : Differentiable ℝ j) :
    (∫ x in (0 : ℝ)..1, E x * Et x) + (∫ x in (0 : ℝ)..1, E x * j x) = 0 := by
  sorry

/-- PL-25.8 (formerly PL-25.3). Total energy conservation for an abstract kinetic energy `K` and
current `j`, with the kinetic step `hkinetic` and the field-energy derivative as hypotheses.
Wrapper of `vlasov_poisson_total_energy_conserved` (`VlasovPoissonConservation`). -/
theorem vie_vlasov_poisson_total_energy_conserved {K : ℝ → ℝ} {E Et j : ℝ → ℝ → ℝ}
    (hmean : ∀ t, (∫ x in (0 : ℝ)..1, E t x) = 0)
    (het : ∀ t, IntervalIntegrable (fun x ↦ E t x * Et t x) volume 0 1)
    (hj : ∀ t, IntervalIntegrable (fun x ↦ E t x * j t x) volume 0 1)
    (hgauss : ∀ t x, HasDerivAt (Et t) (-deriv (j t) x) x)
    (hcurrent : ∀ t, Differentiable ℝ (j t))
    (hkinetic : ∀ t, HasDerivAt K (∫ x in (0 : ℝ)..1, E t x * j t x) t)
    (hfield : ∀ t, HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)
      (∫ x in (0 : ℝ)..1, E t x * Et t x) t)
    (t s : ℝ) :
    K t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
      K s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2) := by
  sorry

end Coelestis.Plasma
