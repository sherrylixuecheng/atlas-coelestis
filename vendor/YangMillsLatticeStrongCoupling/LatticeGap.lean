-- YangMillsTarget snapshot of `lattice/LatticeGap.lean` (working repository); text identical to the source except this line and the import lines.
import Clustering
import Animals

/-! # Exponential clustering of Wilson lattice gauge theory at strong coupling, unconditional

`strongCouplingClustering`: `Clustering.clustering_of_animals` with the counting hypothesis discharged by
`Animals.animalBound_of_neighborSet` (each plaquette shares a link with at most 24 others).

The `example` restates the theorem with every auxiliary definition unfolded (only `wilsonLaw`, `Site`,
`Configuration` of YangMillsTarget/WilsonLattice.lean and Mathlib remain), as a statement check. -/

namespace YangMills.Strong
open MeasureTheory ClusteringProof

theorem strongCouplingClustering : StrongCouplingClustering :=
  clustering_of_animals (animalConst 24) fun l =>
    animalBound_of_neighborSet (plaqGraph l) 24 fun p => plaqGraph_neighborSet_ncard_le p

example : ∃ β₀ c K : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < K ∧
    ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] (l : ℕ+) (β : ℝ),
      0 ≤ β → β ≤ β₀ →
      ∀ (SA SB : Finset (Site l × Axis)) (A B : Configuration g l → ℂ), Measurable A → Measurable B →
        DependsOn A (SA : Set (Site l × Axis)) → DependsOn B (SB : Set (Site l × Axis)) →
        ∀ a b : ℝ, (∀ U, ‖A U‖ ≤ a) → (∀ U, ‖B U‖ ≤ b) →
        ∀ d : ℕ, (∀ e ∈ SA, ∀ f ∈ SB,
            ∀ x ∈ ({e.1, e.1 + Pi.single e.2 1} : Finset (Site l)),
            ∀ y ∈ ({f.1, f.1 + Pi.single f.2 1} : Finset (Site l)),
            d ≤ Finset.univ.sup fun ax : Axis => (x ax - y ax).valMinAbs.natAbs) →
          ‖∫ U, A U * B U ∂wilsonLaw g l β haar -
              (∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar‖ ≤
            K * SA.card * a * b * (c * β) ^ d :=
  strongCouplingClustering

end YangMills.Strong

#print axioms YangMills.Strong.strongCouplingClustering
