import Coelestis.Elasticity.BoussinesqPacketDerivatives

/-!
# EA-22 · A nonzero compact-spectrum packet

A unit depth-linear coefficient on the frequency unit disk has an inward derivative
at the surface equal to the area of the unit disk.
-/

set_option autoImplicit false

open Real Set MeasureTheory Coelestis.Elasticity

private noncomputable def compactPacket : ℂ → ℂ :=
  (Metric.closedBall (0 : ℂ) 1).indicator (fun _ => 1)

private theorem compactPacketMoments : boussinesqPacketMoments 0 compactPacket := by
  refine ⟨measurable_const, measurable_const.indicator measurableSet_closedBall, fun R => ?_⟩
  have hInt : IntegrableOn (fun ξ : ℂ => exp (R * ‖ξ‖)) (Metric.closedBall (0 : ℂ) 1) :=
    (by fun_prop : Continuous fun ξ : ℂ => exp (R * ‖ξ‖)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hEq : (fun ξ : ℂ => exp (R * ‖ξ‖) * (‖(0 : ℂ → ℂ) ξ‖ + ‖compactPacket ξ‖)) =
      (Metric.closedBall (0 : ℂ) 1).indicator (fun ξ : ℂ => exp (R * ‖ξ‖)) := by
    funext ξ
    by_cases h : ξ ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [compactPacket, h]
  rw [hEq]
  exact (integrable_indicator_iff measurableSet_closedBall).2 hInt

example : deriv (fun t : ℝ => boussinesqPacket 0 compactPacket 0 t) 0 =
    ∫ ξ : ℂ, compactPacket ξ := by
  have h := (boussinesq_packet_hasDerivAt compactPacketMoments 0 0 0 1).2.deriv
  rw [show (fun t : ℝ => boussinesqPacket 0 compactPacket (0 + t • 0) (0 + t * 1)) =
    (fun t : ℝ => boussinesqPacket 0 compactPacket 0 t) by funext t; simp] at h
  simpa [boussinesqPacket, boussinesqPacketRate] using h

private theorem compactPacketDampedMoments : boussinesqPacketDampedMoments 0 compactPacket :=
  ⟨compactPacketMoments.1, compactPacketMoments.2.1, fun R _ => compactPacketMoments.2.2 (-R)⟩

example : HasDerivAt (fun t : ℝ => boussinesqPacket 0 compactPacket 0 (1 + t))
    (boussinesqPacket compactPacket
      (fun ξ => boussinesqPacketRate 0 1 ξ * compactPacket ξ) 0 1) 0 := by
  simpa using (boussinesq_packet_hasDerivAt_of_pos compactPacketDampedMoments
    0 0 zero_lt_one 1).2
