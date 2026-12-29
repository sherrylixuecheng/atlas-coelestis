import CoelestisStatements.Plasma.VlasovCoulombEnergyDerivative

/-! The derivative at zero for a genuinely time-dependent compact signed charge. -/

set_option autoImplicit false
open MeasureTheory Metric Set

namespace Coelestis.Plasma

private noncomputable def unitBallCharge (x : VlasovVelocity3) : ℝ :=
  (closedBall (0 : VlasovVelocity3) 1).indicator (fun _ => (1 : ℝ)) x

example : unitBallCharge 0 = 1 := by
  exact indicator_of_mem (mem_closedBall_self (by norm_num)) _

example :
    HasDerivAt (fun s => vlasovCoulombSelfEnergy (fun x => s * unitBallCharge x)) 0 0 := by
  have hχ : Measurable unitBallCharge := measurable_const.indicator measurableSet_closedBall
  have hχBound (x : VlasovVelocity3) : |unitBallCharge x| ≤ 1 := by
    by_cases hx : x ∈ closedBall (0 : VlasovVelocity3) 1 <;> simp [unitBallCharge, hx]
  have h := vlasov_compact_charge_coulomb_selfEnergy_hasDerivAt
    (fun s x => s * unitBallCharge x) (fun _ => unitBallCharge) 0 1 1 1
    (by norm_num) (by norm_num) (fun s _ => measurable_const.mul hχ) hχ (by
      intro s hs x
      have habs : |s| ≤ 1 := mem_ball_zero_iff.mp hs |>.le
      rw [abs_mul]
      exact ⟨by simpa using mul_le_mul habs (hχBound x) (abs_nonneg _) zero_le_one, hχBound x⟩)
    (by
      intro s _ x hx
      have hNot : x ∉ closedBall (0 : VlasovVelocity3) 1 :=
        fun hw => (not_le_of_gt hx) (mem_closedBall_zero_iff.mp hw)
      simp [unitBallCharge, hNot])
    (by
      intro s _ x
      simpa using (hasDerivAt_id s).mul_const (unitBallCharge x))
  simpa [vlasovCoulombPotentialOfDensity] using h

end Coelestis.Plasma
