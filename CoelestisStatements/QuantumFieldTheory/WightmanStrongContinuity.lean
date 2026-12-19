import Mathlib

/-!
# QF-09 · Strong continuity from diagonal Wightman coefficients

For the unitary covariance action, continuity at the identity of the
diagonal vacuum Gram coefficients on a dense cyclic domain suffices
for strong continuity on the reconstructed Hilbert space. Norm preservation
first upgrades the diagonal coefficient to a norm limit on the domain.
Uniform isometry bounds then extend the limit to every vector, and the group
law gives continuity at arbitrary group elements. The joint translation
spectrum condition remains separate.
-/

set_option autoImplicit false

open Filter
open scoped InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

/-- Continuous diagonal coefficients on a dense family yield a strongly continuous action. -/
theorem wightman_strong_continuity
    {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (j : A → H) (hj : DenseRange j)
    (hCoeff : ∀ a, ContinuousAt (fun g => ⟪U g (j a), j a⟫_ℂ) 1) :
    ∀ v : H, Continuous (fun g => U g v) := by
  sorry

end Coelestis.QuantumFieldTheory
