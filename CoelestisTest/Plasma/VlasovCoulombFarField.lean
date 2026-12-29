import Coelestis.Plasma.VlasovCoulombFarField

open Coelestis.Plasma MeasureTheory Metric Set

private noncomputable def unitBallCharge : VlasovVelocity3 → ℝ :=
  (ball (0 : VlasovVelocity3) 1).indicator (fun _ => (1 : ℝ))

private theorem unitBallCharge_integrable : Integrable unitBallCharge :=
  (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness))

private theorem unitBallCharge_support : ∀ᵐ y ∂volume, (1 : ℝ) < ‖y‖ → unitBallCharge y = 0 :=
  ae_of_all _ (fun y hy => by
    simp [unitBallCharge, indicator_of_notMem (show y ∉ ball (0 : VlasovVelocity3) 1 from
      fun h => (not_lt_of_ge hy.le) (mem_ball_zero_iff.mp h))])

/-- The source is nonzero inside the ball. -/
example : unitBallCharge 0 = 1 := by simp [unitBallCharge]

/-- The unit-ball charge satisfies the exterior estimate past radius one. -/
example (x : VlasovVelocity3) (hx : 1 < ‖x‖) :
    |vlasovCoulombPotentialOfDensity unitBallCharge x| ≤ (∫ y, |unitBallCharge y|) / (‖x‖ - 1) ∧
    ‖vlasovCoulombFieldOfDensity unitBallCharge x‖ ≤ (∫ y, |unitBallCharge y|) / (‖x‖ - 1) ^ 2 :=
  (vlasov_compact_charge_exterior_coulomb unitBallCharge 1 unitBallCharge_integrable
    unitBallCharge_support x hx).2.2

/-- The unit-ball charge can be paired with a cutoff derivative factor
of one half on the annulus of radii two and four. -/
example :
    (∫ x : VlasovVelocity3 in {x | 2 < ‖x‖ ∧ ‖x‖ < 4},
      |(1 / 2 : ℝ) * (vlasovCoulombPotentialOfDensity unitBallCharge x *
        vlasovCoulombFieldOfDensity unitBallCharge x 0)|) ≤
      32 * Real.pi * Real.log 2 * (∫ y, |unitBallCharge y|) ^ 2 * 1 / 2 := by
  have h := (vlasov_compact_charge_coulomb_cutoff_error unitBallCharge (fun _ => 1 / 2)
    1 1 2 0 (by norm_num) (by norm_num) (by norm_num)
    unitBallCharge_integrable unitBallCharge_support aestronglyMeasurable_const
    (fun _ _ _ => by norm_num)).2
  norm_num at h ⊢
  exact h

/-- The exterior Coulomb integrals of zero charge vanish. -/
example (x : VlasovVelocity3) :
    vlasovCoulombPotentialOfDensity (fun _ => 0) x = 0 ∧
    vlasovCoulombFieldOfDensity (fun _ => 0) x = 0 := by
  simp [vlasovCoulombPotentialOfDensity, vlasovCoulombFieldOfDensity]
