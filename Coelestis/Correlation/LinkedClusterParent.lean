import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.Theorem
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.Analytic
import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.LinkedCluster
import Coelestis.Correlation.LinkedClusterConvergenceAssembly
import Coelestis.Correlation.GoldstoneOrderedVacuum

/-!
# CR-07 · Linked-cluster theorem for finitely many modes

The imported thermal results identify the connected fermionic diagrams in the formal
logarithm and, for nonnegative inverse temperature, in the derivatives of the analytic
logarithm. The imported bosonic theorem identifies formal grand-canonical coefficients
when β (εᵢ − μ) > 0 for every mode i. These declarations retain their original namespaces.

The finite fermionic convergence module sums the thermal connected series on an explicit
coupling disk from a bound on the imaginary-time interaction. With a positive free
occupation gap and a matrix row-sum interaction bound, the Goldstone modules give a
common disk in the zero-temperature limit and identify the limiting coefficients by
ordered vacuum diagrams. For Hermitian interactions and real coupling the series sums
to the ground-energy shift.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open scoped BigOperators

/-- Every finite fermionic interaction at nonnegative inverse temperature admits
a positive thermal convergence disk. On that disk the normalized partition
function stays within unit distance of one, and its logarithm is the sum of the
connected-diagram series. -/
theorem fermionic_linked_cluster_converges
    {Mode : Type*} [LinearOrder Mode] [Fintype Mode]
    {Label : Type*} [Fintype Label] {width : Label → ℕ} (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) {β : ℝ} (hβ : 0 ≤ β) (g : Label → ℂ) :
    let V := fieldInteractionOn Finset.univ create annihilate legs g
    ∃ M : ℝ, Dyson.BoundedInteraction (continuousInteractionPicture (fermionEnergy ε) V) β M ∧
      0 < linkedClusterRadius (fermionEnergy ε) β M ∧
      ∀ z : ℂ, ‖z‖ < linkedClusterRadius (fermionEnergy ε) β M →
        ‖normalizedAnalyticDysonPartitionFunction (fermionEnergy ε) β V z - 1‖ < 1 ∧
        HasSum
          (fun n : ℕ => if n = 0 then 0 else
            (∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
              (Finset.univ : Finset (Fin n)) // d.IsConnected},
              wickDiagramAmplitude legs ε β g d.1) * z ^ n / (n.factorial : ℂ))
          (analyticNormalizedLogPartitionFunction (fermionEnergy ε) β V z) := by
  dsimp only
  let V := fieldInteractionOn Finset.univ create annihilate legs g
  obtain ⟨M, hContinuous⟩ := Dyson.exists_continuousBoundedInteraction
    (continuousInteractionPicture (fermionEnergy ε) V) hβ
    (continuous_continuousInteractionPicture (fermionEnergy ε) V)
    ContinuousLinearMap.norm_id_le
  have hBound := hContinuous.toBoundedInteraction
  have hTail : 0 ≤ ∑' n : ℕ, Dyson.majorant M β (n + 1) :=
    tsum_nonneg fun n => Dyson.majorant_nonneg hBound.bound_nonneg hβ (n + 1)
  have hRadius : 0 < linkedClusterRadius (fermionEnergy ε) β M := by
    unfold linkedClusterRadius
    positivity
  exact ⟨M, hBound, hRadius, fun z hz =>
    ⟨linked_cluster_partition_norm_sub_one_lt (fermionEnergy ε) hβ V hBound hz,
      fermionic_linked_cluster_hasSum heven legs ε hβ g hBound hz⟩⟩

end Coelestis.Correlation
