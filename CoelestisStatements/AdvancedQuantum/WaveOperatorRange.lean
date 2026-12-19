import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# QA-41 · Strong comparison limits and the range of a wave operator

Let the comparison dynamics be a family of complex-linear isometric equivalences, for example
`U(-t) U₀(t)` on a common Hilbert space. The filter may be either time direction. A vector lies
in the range of a forward strong limit precisely when its reverse comparison orbit is Cauchy.
The common distance to the proposed asymptotic states is preserved at each comparison time.
The closedness of the isometric range extends the criterion from a dense set to a sector.
These are abstract comparison results. Short-range Schrödinger propagation estimates and
identification of the interacting absolutely continuous subspace are outside their scope.
-/

open Filter Topology

namespace Coelestis.AdvancedQuantum

variable {T E F : Type*} {l : Filter T}
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For each incoming vector, forward convergence to an outgoing vector is equivalent to
reverse convergence to that incoming vector. -/
theorem comparison_tendsto_iff_reverse
    (A : T → E ≃ₗᵢ[ℂ] F) (x : E) (y : F) :
    Tendsto (fun t => A t x) l (𝓝 y) ↔ Tendsto (fun t => (A t).symm y) l (𝓝 x) := by
  sorry

variable [NeBot l]

/-- Given a forward wave operator, its range consists exactly of the vectors whose reverse
comparison orbits are Cauchy in the complete reference space. -/
theorem mem_waveOperator_range_iff_reverse_cauchy [CompleteSpace E]
    (A : T → E ≃ₗᵢ[ℂ] F) (W : E →ₗᵢ[ℂ] F)
    (hForward : ∀ x, Tendsto (fun t => A t x) l (𝓝 (W x))) (y : F) :
    y ∈ Set.range W ↔ Cauchy (Filter.map (fun t => (A t).symm y) l) := by
  sorry

/-- Reverse Cauchy convergence on a set whose closure contains the scattering sector suffices
for completeness on that sector, provided the forward range is contained in it. -/
theorem waveOperator_range_eq_of_dense_reverse_cauchy [CompleteSpace E]
    (A : T → E ≃ₗᵢ[ℂ] F) (W : E →ₗᵢ[ℂ] F)
    (hForward : ∀ x, Tendsto (fun t => A t x) l (𝓝 (W x))) {D S : Set F}
    (hRange : Set.range W ⊆ S) (hDense : S ⊆ closure D)
    (hReverse : ∀ y ∈ D, Cauchy (Filter.map (fun t => (A t).symm y) l)) :
    Set.range W = S := by
  sorry

end Coelestis.AdvancedQuantum
