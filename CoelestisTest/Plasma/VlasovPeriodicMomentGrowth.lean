import Coelestis.Plasma.VlasovPeriodicMomentGrowth

/-!
# PL-33 · A stationary, positive-mass periodic solution

A smooth velocity bump independent of time and position solves free transport.
The first moment is constant, and the order-zero moment equals the conserved mass.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

private noncomputable def bump : ContDiffBump (0 : Fin 1 → ℝ) := default

private noncomputable def profile (_ : ℝ) (z : VlasovPhaseSpace 1) : ℝ := bump z.2

private lemma mass_positive : 0 < ∫ z, profile 0 z ∂(vlasovTorusMeasure 1) := by
  have hb : 0 < ∫ v, bump v :=
    bump.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      bump.hasCompactSupport (fun _ => bump.nonneg)
      (bump.pos_of_mem_ball (Metric.mem_ball_self bump.rOut_pos)).ne'
  have hprod := integral_prod_mul (μ := volume.restrict (vlasovCell 1)) (ν := volume)
    (fun _ => (1 : ℝ)) bump
  simpa only [profile, one_mul] using
    (show 0 < ∫ z : VlasovPhaseSpace 1, (1 : ℝ) * bump z.2 ∂(vlasovTorusMeasure 1) by
      rw [hprod]
      have hcell : volume (vlasovCell 1) = 1 := by simp [vlasovCell, Real.volume_Icc_pi]
      simpa [Measure.real, hcell] using hb)

example (t : ℝ) : vlasovSpeedMoment profile 0 0 t =
    ∫ z, profile 0 z ∂(vlasovTorusMeasure 1) := by
  simp [vlasovSpeedMoment, profile]

example (t : ℝ) (ht : 0 ≤ t) :
    vlasovSpeedMoment profile 1 0 t ≤ vlasovSpeedMoment profile 1 0 0 := by
  have hf : ContDiff ℝ 1 (Function.uncurry profile) :=
    bump.contDiff.comp contDiff_snd.snd
  have hVlasov : ∀ s z, fderiv ℝ (Function.uncurry profile) (s, z) (1, (z.2, 0)) = 0 := by
    intro s z
    have hd := ((bump.contDiff (n := 1)).differentiable (by simp) z.2).hasFDerivAt.comp (s, z)
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).comp (s, z) (hasFDerivAt_snd (𝕜 := ℝ)))
    change fderiv ℝ (bump ∘ Prod.snd ∘ Prod.snd) (s, z) _ = 0
    rw [hd.fderiv]
    exact map_zero (fderiv ℝ (↑bump) z.2)
  have h := vlasov_periodic_speed_moment_le profile (fun _ _ => 0) 1 0 one_ne_zero le_rfl
    hf (fun _ => continuous_const) (fun _ _ _ _ => rfl)
    (fun _ => ⟨bump.rOut, fun _ _ _ v hv => bump.zero_of_le_dist (by simpa using hv.le)⟩)
    hVlasov (fun _ _ => bump.nonneg) mass_positive t (by simp) t ⟨ht, le_rfl⟩
  simpa using h

end Coelestis.Plasma
