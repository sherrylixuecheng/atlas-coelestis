import Coelestis.QuantumFieldTheory.WeinbergWittenPacketRate

/-!
# QF-242 · Tests for the Hölder packet bound

A point mass wholly outside the core ball gives a nonzero tail contribution
and saturates the bound with a constant core. A nonzero charge example uses
the time component of a rank-one tensor and a sequence of sampled momenta
approaching zero through positive displacements.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory.WeinbergWittenPacketRateTest

private noncomputable def stepKernel (x : ℝ) : ℂ :=
  if dist x (0 : ℝ) ≤ 1 then 3 else 5

private noncomputable abbrev tailPacket : Measure ℝ := Measure.dirac (2 : ℝ)

example : ‖stepKernel 0 - (5 : ℂ)‖ ≤ 2 := by
  have hInt : Integrable stepKernel tailPacket := integrable_dirac (by simp)
  have hAtZero : stepKernel 0 = 3 := by norm_num [stepKernel]
  have hCore : ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
      ‖stepKernel x - stepKernel 0‖ ≤ (0 : ℝ) * dist x 0 ^ (1 / 2 : ℝ) := by
    intro x hx
    rw [hAtZero, stepKernel, ite_eq_left (Metric.mem_closedBall.mp hx)]
    simp
  have hTail : ∀ᵐ x ∂tailPacket, x ∉ Metric.closedBall (0 : ℝ) 1 →
      ‖stepKernel x - stepKernel 0‖ ≤ 2 := by
    apply ae_of_all
    intro x hx
    have hx' : ¬ dist x (0 : ℝ) ≤ 1 := fun h => hx (Metric.mem_closedBall.mpr h)
    have hTwo : stepKernel x - stepKernel 0 = ((2 : ℝ) : ℂ) := by
      rw [hAtZero, stepKernel, ite_eq_right hx']
      norm_num
    rw [hTwo, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hReadout : ‖(∫ x, stepKernel x ∂tailPacket) - (5 : ℂ)‖ ≤ 0 := by
    rw [integral_dirac]
    norm_num [stepKernel, Metric.mem_closedBall, Real.dist_eq]
  have h := forward_packet_charge_holder_error tailPacket 0 1 (1 / 2) 0 2 0
    zero_le_one (by norm_num) le_rfl stepKernel hInt hCore hTail 5 hReadout
  simpa [Measure.real, Metric.mem_closedBall, Real.dist_eq] using h

private noncomputable def approaching (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private noncomputable def testCurrent (a : Fin 1 → Fin 4) : ℂ →L[ℂ] ℂ :=
  if axialTensorWeight a = 0 then ContinuousLinearMap.id ℂ ℂ else 0

private def evalTime : ((Fin 1 → Fin 4) → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (fun _ => 0)

example : Tendsto (fun _ : ℕ => evalTime (fun a => ⟪(1 : ℂ), testCurrent a 1⟫_ℂ))
    atTop (𝓝 1) := by
  let μ : ℕ → Measure ℝ := fun _ => Measure.dirac 0
  have hApproach (n : ℕ) : dist (approaching n) 0 ≤ approaching n ∧ approaching n ≤ 1 := by
    have hNonneg : 0 ≤ approaching n := by unfold approaching; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
    refine ⟨le_rfl, (div_le_one (by positivity)).mpr ?_⟩
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have h := weinberg_witten_holder_packet_bound (r := 1) 0 μ (fun _ => inferInstance)
    0 1 1 1 0 one_pos zero_le_one (fun _ => 1) (fun _ => integrable_const _)
    (fun _ _ => by simp) (fun _ => 0) tendsto_const_nhds (fun _ => ⟨le_rfl, zero_le_one⟩)
    (fun _ => by simp) (by simp [μ, Measure.real])
    1 one_ne_zero (fun _ => by simp [μ]) approaching approaching
    tendsto_one_div_add_atTop_nhds_zero_nat hApproach
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ) testCurrent (fun _ => 1) (fun _ => 1)
    (by
      intro θ a x
      by_cases ha : axialTensorWeight a = 0
      · simp [testCurrent, ha, axialRotationPhase]
        rfl
      · simp [testCurrent, ha])
    (fun _ _ => by simp [axialRotationPhase]) (fun _ _ => by simp [axialRotationPhase])
    (fun _ => evalTime) (fun _ => by simp [evalTime, testCurrent, axialTensorWeight])
  exact h.2.2.1

end Coelestis.QuantumFieldTheory.WeinbergWittenPacketRateTest
