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
  sorry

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
  sorry

end
end Coelestis.Correlation
