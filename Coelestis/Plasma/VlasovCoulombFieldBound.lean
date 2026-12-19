import Coelestis.Plasma.VlasovCoulombKernelMoment
import Coelestis.Plasma.VlasovPoissonFieldSplit

/-!
# PL-15 · Actual Coulomb field of a bounded integrable spatial density

Coordinates are centered at the evaluation point. The three-dimensional
kernel x/‖x‖³ has norm ‖x‖⁻² with the origin set to zero. The exact
near-ball kernel integral and the off-ball supremum prove integrability
of the vector integrand and then the near/far estimate for the field
(without the conventional factor 1/(4π)). Choosing the cutoff radius
balances the density and mass terms. These are spatial estimates for
a fixed time slice.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Metric Set Filter

/-- Coulomb kernel in coordinates centered at the evaluation point. -/
noncomputable def vlasovCoulombKernel (x : VlasovVelocity3) : VlasovVelocity3 :=
  (‖x‖ ^ 3)⁻¹ • x

/-- The exact norm of the Coulomb kernel, including its assigned value at zero. -/
theorem vlasov_coulomb_kernel_norm (x : VlasovVelocity3) :
    ‖vlasovCoulombKernel x‖ = (‖x‖ ^ 2)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, vlasovCoulombKernel]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [vlasovCoulombKernel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hn 3))]
    field_simp [hn.ne'] <;> ring

/-- A bounded positive density has an absolutely integrable Coulomb field integrand. -/
theorem vlasov_coulomb_field_bound (ρ : VlasovVelocity3 → ℝ) (M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R) (hρ : ∀ x, 0 ≤ ρ x) (hBound : ∀ x, ρ x ≤ M)
    (hMass : Integrable ρ) :
    Integrable (fun x => ρ x • vlasovCoulombKernel x) ∧
      ‖∫ x, ρ x • vlasovCoulombKernel x‖ ≤
        M * (4 * Real.pi) * R + (∫ x, ρ x) / R ^ 2 := by
  let S := ball (0 : VlasovVelocity3) R
  have hS : MeasurableSet S := measurableSet_ball
  have hKernel : Measurable vlasovCoulombKernel := by
    unfold vlasovCoulombKernel
    fun_prop
  have hMeas : AEStronglyMeasurable (fun x => ρ x • vlasovCoulombKernel x) volume :=
    (hMass.aestronglyMeasurable.aemeasurable.smul hKernel.aemeasurable).aestronglyMeasurable
  obtain ⟨hNear, hIntegral⟩ := vlasov_coulomb_kernel_ball R hR
  simp_rw [← vlasov_coulomb_kernel_norm] at hNear hIntegral
  have hFar : ∀ x ∈ Sᶜ, ‖vlasovCoulombKernel x‖ ≤ (R ^ 2)⁻¹ := by
    intro x hx
    have hRadius : R ≤ ‖x‖ := le_of_not_gt (by simpa [S, mem_ball_zero_iff] using hx)
    rw [vlasov_coulomb_kernel_norm]
    exact inv_anti₀ (pow_pos hR _) (pow_le_pow_left₀ hR.le hRadius _)
  have hNorm (x : VlasovVelocity3) :
      ‖ρ x • vlasovCoulombKernel x‖ = ρ x * ‖vlasovCoulombKernel x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ x)]
  have hFieldNear : IntegrableOn (fun x => ρ x • vlasovCoulombKernel x) S :=
    (hNear.const_mul M).mono' (hMeas.mono_measure Measure.restrict_le_self) (by
      filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
      rw [hNorm]
      exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _))
  have hFieldFar : IntegrableOn (fun x => ρ x • vlasovCoulombKernel x) Sᶜ :=
    ((hMass.mul_const ((R ^ 2)⁻¹)).integrableOn).mono'
      (hMeas.mono_measure Measure.restrict_le_self) (by
        filter_upwards [ae_restrict_mem (μ := volume) hS.compl] with x hx
        rw [hNorm]
        exact mul_le_mul_of_nonneg_left (hFar x hx) (hρ x))
  have hField : Integrable (fun x => ρ x • vlasovCoulombKernel x) := by
    rw [← integrableOn_univ, ← union_compl_self S, integrableOn_union]
    exact ⟨hFieldNear, hFieldFar⟩
  have hKernelIntegral : (∫ x in S, ‖vlasovCoulombKernel x‖) ≤ 4 * Real.pi * R :=
    hIntegral.le
  exact ⟨hField, vlasovPoisson_field_near_far volume S hS vlasovCoulombKernel ρ
    (4 * Real.pi) R M hR hM hρ (fun x _ => hBound x) hFar hMass hNear
    hKernelIntegral hField⟩

/-- Balancing the two pieces yields the cubic density–mass field estimate. -/
theorem vlasov_coulomb_field_interpolation (ρ : VlasovVelocity3 → ℝ) (M : ℝ)
    (hM : 0 < M) (hρ : ∀ x, 0 ≤ ρ x) (hBound : ∀ x, ρ x ≤ M)
    (hMass : Integrable ρ) (hMassPos : 0 < ∫ x, ρ x) :
    ‖∫ x, ρ x • vlasovCoulombKernel x‖ ^ 3 ≤
      8 * (4 * Real.pi * M) ^ 2 * (∫ x, ρ x) := by
  let A := 4 * Real.pi * M
  let B := ∫ x, ρ x
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := hMassPos
  let R := (B / A) ^ ((3 : ℝ)⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hB hA) _
  have hCube : R ^ 3 = B / A := by
    change ((B / A) ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) = B / A
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hB.le hA.le)]
    norm_num
  have hBalance : A * R ^ 3 = B := by
    rw [hCube]
    field_simp [hA.ne']
  have hFar : B / R ^ 2 = A * R := by
    apply (div_eq_iff (pow_ne_zero 2 hR.ne')).mpr
    rw [← hBalance]
    ring
  have hBoundField := (vlasov_coulomb_field_bound ρ M R hM.le hR hρ hBound hMass).2
  have hBound' : ‖∫ x, ρ x • vlasovCoulombKernel x‖ ≤ 2 * A * R := by
    change ‖∫ x, ρ x • vlasovCoulombKernel x‖ ≤
      M * (4 * Real.pi) * R + B / R ^ 2 at hBoundField
    rw [hFar] at hBoundField
    simpa [A, mul_comm M (4 * Real.pi), two_mul, add_mul] using hBoundField
  calc
    _ ≤ (2 * A * R) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hBound' _
    _ = 8 * A ^ 2 * (A * R ^ 3) := by ring
    _ = _ := by rw [hBalance]

end Coelestis.Plasma
