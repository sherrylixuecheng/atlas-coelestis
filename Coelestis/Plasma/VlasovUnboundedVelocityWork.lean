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
  let g (v : ℝ) := v * f v + v ^ 2 / 2 * df v
  have hg : Integrable g := hCurrent.add hMoment
  have hd (v : ℝ) : HasDerivAt (fun y => y ^ 2 / 2 * f y) (g v) v := by
    apply ((((hasDerivAt_id v).pow 2).div_const 2).mul (hDeriv v)).congr_deriv
    simp only [g, Pi.pow_apply, id_eq]
    ring
  have hFTC (R : ℝ) : (∫ v in (-R)..R, g v) = R ^ 2 / 2 * f R - (-R) ^ 2 / 2 * f (-R) :=
    integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hg.intervalIntegrable
  have hB : Tendsto (fun R : ℝ => R ^ 2 / 2 * f R - (-R) ^ 2 / 2 * f (-R))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_zero] using hPos.sub (hNeg.comp tendsto_neg_atTop_atBot)
  have hI := intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id
  have hI₀ : Tendsto (fun R : ℝ => ∫ v in (-R)..R, g v) atTop (𝓝 0) := by
    simpa only [hFTC] using hB
  have hZero : (∫ v, g v) = 0 := tendsto_nhds_unique hI hI₀
  unfold g at hZero
  rw [integral_add hCurrent hMoment] at hZero
  linarith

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
  let X (x v : ℝ) := v ^ 3 / 2 * fx x v
  have hspaceZero (v : ℝ) : (∫ x in (0 : ℝ)..1, X x v) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt
      (fun x _ => (hspace x v).const_mul (v ^ 3 / 2)) (hspaceInt v), hperiodic, sub_self]
  have hlocal (x : ℝ) : (∫ v, v ^ 2 / 2 * ft x v) =
      -(∫ v, X x v) + E x * ∫ v, v * f x v := by
    calc
      _ = ∫ v, -(X x v + E x * (v ^ 2 / 2 * fv x v)) := by
        apply MeasureTheory.integral_congr_ae
        exact Eventually.of_forall fun v => by
          dsimp [X]
          linear_combination (v ^ 2 / 2) * hvlasov x v
      _ = _ := by
        rw [MeasureTheory.integral_neg, MeasureTheory.integral_add (hfirstInt x)
          ((hvelInt x).const_mul (E x)), MeasureTheory.integral_const_mul,
          vlasov_velocity_moment_parts (f x) (fv x) (hvelocity x) (hvelInt x) (hcurInt x)
            (hPos x) (hNeg x)]
        ring
  have hspacePhase : (∫ x in (0 : ℝ)..1, ∫ v, X x v) = 0 := by
    rw [intervalIntegral_integral_swap (f := X) hproductInt]
    simp [hspaceZero]
  refine htime.congr_deriv ?_
  have hfluxNeg : IntervalIntegrable (fun x => -(∫ v, X x v)) volume 0 1 := hfluxInt.neg
  rw [integral_congr (fun x _ => hlocal x), intervalIntegral.integral_add hfluxNeg hworkInt,
    intervalIntegral.integral_neg, hspacePhase, neg_zero, zero_add]

end Coelestis.Plasma
