import Coelestis.Plasma.VlasovUnboundedVelocityWork
import Coelestis.Plasma.VlasovPoissonConservation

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
  have hFTC (R : ℝ) : (∫ v in (-R)..R, f' v) = f R - f (-R) :=
    integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi.intervalIntegrable
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) ?_
  simpa only [hFTC, Function.comp_def, sub_zero, id_eq] using
    hpos.sub (hneg.comp tendsto_neg_atTop_atBot)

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
  rw [hj.deriv]
  refine hρ.congr_deriv ?_
  calc
    (∫ v, ft t x v) = ∫ v, -(v * fx t x v + E (t, x) * fv t x v) := by
      apply MeasureTheory.integral_congr_ae
      exact Eventually.of_forall fun v => by linarith [hV v]
    _ = _ := by
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_add hix (hiv.const_mul (E (t, x))),
        MeasureTheory.integral_const_mul, vlasov_derivative_integral_zero _ _ hvel hiv hpos hneg,
        mul_zero, add_zero]

set_option maxHeartbeats 1000000 in
/-- Gauss's law and charge continuity determine the spatial derivative
of the time derivative of the electric field. -/
theorem vlasov_poisson_mixed_field_derivative (E : ℝ × ℝ → ℝ)
    (ρ j : ℝ → ℝ → ℝ) (background : ℝ)
    (hE : ContDiff ℝ 2 E)
    (hGauss : ∀ t x, fderiv ℝ E (t, x) (0, 1) = ρ t x - background)
    (hContinuity : ∀ t x, HasDerivAt (fun s => ρ s x) (-deriv (j t) x) t)
    (t x : ℝ) :
    HasDerivAt (fun y => fderiv ℝ E (t, y) (1, 0)) (-deriv (j t) x) x := by
  have hD := ((hE.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) (t, x)).hasFDerivAt
  have ht : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hx : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have hxt : HasDerivAt (fun s => fderiv ℝ E (s, x) (0, 1))
      (fderiv ℝ (fderiv ℝ E) (t, x) (1, 0) (0, 1)) t := by
    simpa using (hD.comp_hasDerivAt t ht).clm_apply (hasDerivAt_const t ((0 : ℝ), (1 : ℝ)))
  have htx : HasDerivAt (fun y => fderiv ℝ E (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ E) (t, x) (0, 1) (1, 0)) x := by
    simpa using (hD.comp_hasDerivAt x hx).clm_apply (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))
  have hsym : fderiv ℝ (fderiv ℝ E) (t, x) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ E) (t, x) (1, 0) (0, 1) :=
    (hE.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp) _ _
  have heq : (fun s => fderiv ℝ E (s, x) (0, 1)) = fun s => ρ s x - background :=
    funext (fun s => hGauss s x)
  rw [heq] at hxt
  rw [hsym, ← hxt.deriv, ((hContinuity t x).sub_const background).deriv] at htx
  exact htx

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
  let Et := fun t x => fderiv ℝ E (t, x) (1, 0)
  have hcont (t x : ℝ) := vlasov_unbounded_continuity_at f ft fx fv E t x (hv t x) (hPDE t x)
    (hDensityFlux t x) (hCurrentFlux t x) (hpos t x) (hneg t x) (hDensityTime t x) (hCurrentSpace t x)
  have hderiv := vlasov_poisson_mixed_field_derivative E (vlasovDensity f) (vlasovCurrent f)
    background hE hGauss hcont
  have hFieldInt (t : ℝ) : IntervalIntegrable (fun x => E (t, x) * Et t x) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply (hE.continuous.comp (continuous_const.prodMk continuous_id)).mul
    exact ((hE.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hKe (t : ℝ) : HasDerivAt (vlasovKineticEnergy f)
      (∫ x in (0 : ℝ)..1, E (t, x) * vlasovCurrent f t x) t :=
    vlasov_unbounded_periodic_kinetic_work (hx t) (hv t) (hPDE t) (hperiodic t)
      (hspaceInt t) (hfirstInt t) (hvelInt t) (hcurInt t) (hweightedPos t) (hweightedNeg t)
      (hproductInt t) (hfluxInt t) (hworkInt t) (hKineticTime t)
  exact vlasov_poisson_total_energy_conserved hmean hFieldInt hworkInt hderiv
    (fun t x => (hCurrentSpace t x).differentiableAt) hKe hFieldTime t s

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
  let g := fun t x v => G (f t x v)
  let gt := fun t x v => deriv G (f t x v) * ft t x v
  let gx := fun t x v => deriv G (f t x v) * fx t x v
  let gv := fun t x v => deriv G (f t x v) * fv t x v
  have hvel t x v : HasDerivAt (g t x) (gv t x v) v :=
    (hG (f t x v)).hasDerivAt.comp v (hv t x v)
  have hTransport t x v : gt t x v + v * gx t x v + E (t, x) * gv t x v = 0 := by
    dsimp [gt, gx, gv]
    linear_combination deriv G (f t x v) * hPDE t x v
  have hbalance (r x : ℝ) :
      (∫ v, gt r x v) = -(∫ v, v * gx r x v) := by
    have h := vlasov_unbounded_continuity_at g gt gx gv E r x (hvel r x) (hTransport r x)
      (hvelInt r x) (hfluxInt r x) (hpos r x) (hneg r x) (hTime r x) (hSpace r x)
    change HasDerivAt (fun s => ∫ v, G (f s x v))
      (-deriv (fun y => ∫ v, v * G (f r y v)) x) r at h
    rw [(hSpace r x).deriv] at h
    exact (hTime r x).unique h
  have hd (r : ℝ) : HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, ∫ v, G (f s x v)) 0 r := by
    refine (hPhaseTime r).congr_deriv ?_
    change (∫ x in (0 : ℝ)..1, ∫ v, gt r x v) = 0
    simp_rw [hbalance]
    rw [intervalIntegral.integral_neg,
      integral_eq_sub_of_hasDerivAt (fun x _ => hSpace r x) (hSpaceInt r)]
    simp_rw [hperiodic r]
    simp
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t s

end Coelestis.Plasma
