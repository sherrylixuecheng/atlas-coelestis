import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# CR-07 · Convergence disk for the finite fermionic linked-cluster expansion

The interaction-picture Dyson remainder bounds the normalized partition function's
distance from 1. On the resulting coupling disk its principal logarithm is holomorphic,
and the imported analytic linked-cluster theorem identifies its Taylor coefficients.
The input is a nonnegative inverse temperature and a uniform bound on the actual
imaginary-time interaction. The conclusion concerns finite fermionic modes.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open scoped BigOperators NNReal ENNReal

noncomputable section

/-- The free thermal trace divided by the zero-coupling partition function. -/
def linkedClusterThermalTrace {Config : Type*} [Fintype Config] (energy : Config → ℝ)
    (β : ℝ) : FiniteContinuousOperator Config →L[ℂ] ℂ :=
  (PowerSeries.constantCoeff (dysonTraceSeries energy β 0))⁻¹ •
    ContinuousLinearMap.finiteDimensionalOperatorTrace.comp
      (ContinuousLinearMap.compL ℂ (FiniteAnalyticFock Config) (FiniteAnalyticFock Config)
        (FiniteAnalyticFock Config) (continuousDiagonalEvolution energy (-β)))

/-- A positive convergence radius from the thermal trace norm and the order-one Dyson tail. -/
def linkedClusterRadius {Config : Type*} [Fintype Config] (energy : Config → ℝ)
    (β M : ℝ) : ℝ :=
  (1 + ‖linkedClusterThermalTrace energy β‖ * ∑' n : ℕ, Dyson.majorant M β (n + 1))⁻¹

/-- The normalized finite partition function stays within unit distance of 1 on the disk. -/
theorem linked_cluster_partition_norm_sub_one_lt {Config : Type*} [Fintype Config] [Nonempty Config]
    (energy : Config → ℝ) {β M : ℝ} (hβ : 0 ≤ β)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hBound : Dyson.BoundedInteraction (continuousInteractionPicture energy V) β M)
    {z : ℂ} (hz : ‖z‖ < linkedClusterRadius energy β M) :
    ‖normalizedAnalyticDysonPartitionFunction energy β V z - 1‖ < 1 := by
  let thermalTrace := linkedClusterThermalTrace energy β
  let tail := ∑' n : ℕ, Dyson.majorant M β (n + 1)
  have htail : 0 ≤ tail :=
    tsum_nonneg fun n => Dyson.majorant_nonneg hBound.bound_nonneg hβ (n + 1)
  have hconstant : PowerSeries.constantCoeff (dysonTraceSeries energy β 0) =
      PowerSeries.constantCoeff (dysonTraceSeries energy β V) := by
    rw [constantCoeff_dysonTraceSeries, constantCoeff_dysonTraceSeries]
  have htrace (w : ℂ) :
      normalizedAnalyticDysonPartitionFunction energy β V w =
        thermalTrace (Dyson.evolution (continuousInteractionPicture energy V) w β) := by
    simp only [normalizedAnalyticDysonPartitionFunction,
      analyticDysonPartitionFunction_eq_trace_dysonEvolution energy hβ V,
      thermalTrace, linkedClusterThermalTrace, smul_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, Pi.smul_apply, hconstant]
  have htraceOne : thermalTrace 1 = 1 := by
    simpa using (htrace 0).symm
  have hdenom : 0 < 1 + ‖thermalTrace‖ * tail := by positivity
  have hRle : linkedClusterRadius energy β M ≤ 1 := by
    change (1 + ‖thermalTrace‖ * tail)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg (ContinuousLinearMap.opNorm_nonneg thermalTrace) htail))
  have hzOne : ‖z‖ ≤ 1 := hz.le.trans hRle
  have hrem : ‖Dyson.evolution (continuousInteractionPicture energy V) z β - 1‖ ≤ ‖z‖ * tail := by
    simpa [tail] using
      Dyson.norm_evolution_sub_partialSum_le_pow_mul_of_bound hBound z hzOne ⟨hβ, le_rfl⟩ 1
  have hscale : ‖z‖ * (1 + ‖thermalTrace‖ * tail) < 1 := by
    apply (lt_div_iff₀ hdenom).mp
    simpa [one_div, linkedClusterRadius, thermalTrace, tail] using hz
  rw [htrace, ← htraceOne, ← map_sub]
  calc
    ‖thermalTrace (Dyson.evolution (continuousInteractionPicture energy V) z β - 1)‖ ≤
        ‖thermalTrace‖ * (‖z‖ * tail) := thermalTrace.le_opNorm_of_le hrem
    _ < 1 := by nlinarith [norm_nonneg z]

/-- Within the explicit disk the connected diagram series sums to the actual fermionic log
partition function normalized at zero coupling. -/
theorem fermionic_linked_cluster_hasSum
    {Mode : Type*} [LinearOrder Mode] [Fintype Mode]
    {Label : Type*} [Fintype Label] {width : Label → ℕ} (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) {β M : ℝ} (hβ : 0 ≤ β) (g : Label → ℂ)
    (hBound : Dyson.BoundedInteraction
      (continuousInteractionPicture (fermionEnergy ε)
        (fieldInteractionOn Finset.univ create annihilate legs g)) β M)
    {z : ℂ} (hz : ‖z‖ < linkedClusterRadius (fermionEnergy ε) β M) :
    HasSum
      (fun n : ℕ => if n = 0 then 0 else
        (∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
          (Finset.univ : Finset (Fin n)) // d.IsConnected},
          wickDiagramAmplitude legs ε β g d.1) * z ^ n / (n.factorial : ℂ))
      (analyticNormalizedLogPartitionFunction (fermionEnergy ε) β
        (fieldInteractionOn Finset.univ create annihilate legs g) z) := by
  let energy := fermionEnergy ε
  let V := fieldInteractionOn Finset.univ create annihilate legs g
  let Z := normalizedAnalyticDysonPartitionFunction energy β V
  let logZ := analyticNormalizedLogPartitionFunction energy β V
  let r := linkedClusterRadius energy β M
  let R : ℝ≥0 := ⟨(‖z‖ + r) / 2, by linarith [norm_nonneg z, hz]⟩
  have hRz : ‖z‖ < (R : ℝ) := by change ‖z‖ < (‖z‖ + r) / 2; linarith
  have hRr : (R : ℝ) < r := by change (‖z‖ + r) / 2 < r; linarith
  have hR : 0 < R := by exact_mod_cast (norm_nonneg z).trans_lt hRz
  have hZ : Differentiable ℂ Z := by
    let H := fun w : ℂ => (-β) • continuousInteractingHamiltonian energy V w
    have hH : Differentiable ℂ H := by
      unfold H continuousInteractingHamiltonian
      fun_prop
    have hExp : Differentiable ℂ
        (NormedSpace.exp : FiniteContinuousOperator (Fermionic.Occupation Mode) → _) :=
      fun w => (NormedSpace.exp_analytic (𝕂 := ℂ) w).differentiableAt
    let trace := ContinuousLinearMap.finiteDimensionalOperatorTrace
      (H := FiniteAnalyticFock (Fermionic.Occupation Mode))
    have hTrace : Differentiable ℂ (fun w : ℂ => trace (NormedSpace.exp (H w))) :=
      trace.differentiable.comp (hExp.comp hH)
    change Differentiable ℂ (fun w : ℂ =>
      (PowerSeries.constantCoeff (dysonTraceSeries energy β V))⁻¹ * trace (NormedSpace.exp (H w)))
    exact (differentiable_const _).mul hTrace
  have hDisk : ∀ w ∈ Metric.closedBall (0 : ℂ) R, Z w ∈ Complex.slitPlane := by
    intro w hw
    have hwNorm : ‖w‖ ≤ (R : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hnorm := linked_cluster_partition_norm_sub_one_lt energy hβ V hBound (hwNorm.trans_lt hRr)
    have hslit := Complex.mem_slitPlane_of_norm_lt_one hnorm
    simpa [Z, add_comm (1 : ℂ), sub_add_cancel] using hslit
  have hd : DifferentiableOn ℂ logZ (Metric.closedBall (0 : ℂ) R) :=
    hZ.differentiableOn.clog hDisk
  have hSeries := hd.hasFPowerSeriesOnBall hR
  have hCanonical := hSeries.analyticAt.hasFPowerSeriesAt
  have hEq := hSeries.hasFPowerSeriesAt.eq_formalMultilinearSeries hCanonical
  have hMem : z ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    simpa [Metric.mem_eball, edist_zero_right, NNReal.coe_lt_coe, eNorm_lt_coe] using hRz
  have hSum := hSeries.hasSum_sub hMem
  rw [hEq] at hSum
  convert hSum using 1
  funext n
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  by_cases hn : n = 0
  · subst n
    simp [logZ, analyticNormalizedLogPartitionFunction]
  · simp only [hn, ↓reduceIte]
    rw [show iteratedDeriv n logZ 0 =
      ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.IsConnected},
        wickDiagramAmplitude legs ε β g d.1 from
          iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
            heven legs ε hβ g n hn]
    ring

end
end Coelestis.Correlation
