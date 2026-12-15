-- YangMillsTarget snapshot of `lattice/LatticeAreaLaw.lean` (working repository); text identical to the source except this line and the import lines.
import AreaLaw
import Animals

/-! # The area law for Wilson lattice gauge theory at strong coupling, unconditional

`strongCouplingAreaLaw`: `AreaLaw.areaLawFor_of_animals` with the counting hypothesis discharged by
`Animals.animalBound_of_neighborSet` (the proof's graph has degree at most 1377). `uniformAreaLaw` is the
version with constants independent of the group.

The `example` restates the theorem with the auxiliary definitions unfolded (only `wilsonLaw`, `holonomy`,
`rectangle`, `CentreActs` of the public files and Mathlib remain), as a statement check.
(Kept separate from LatticeGap.lean: AreaLaw.lean and Clustering.lean each define their own `plaqGraph`.) -/

namespace YangMills.Strong
open MeasureTheory

theorem uniformAreaLaw : UniformAreaLaw :=
  uniformAreaLaw_of_animals (animalConst 1377)
    (fun l => animalBound_of_neighborSet _ 1377 (plaqGraph_neighborSet_ncard_le l))

theorem strongCouplingAreaLaw : StrongCouplingAreaLaw := fun g hg =>
  areaLawFor_of_animals g hg (animalConst 1377)
    (fun l => animalBound_of_neighborSet _ 1377 (plaqGraph_neighborSet_ncard_le l))

example (g : GaugeGroup) (hg : g.CentreActs) :
    ∃ β₀ c K : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < K ∧
      ∀ (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
        (l : ℕ+) (β : ℝ), 0 ≤ β → β ≤ β₀ →
        ∀ (i j : Axis), i ≠ j → ∀ (x : Site l) (R S : ℕ), 2 * R ≤ l.val → 2 * S ≤ l.val →
          ‖∫ U, (holonomy U x (rectangle i j R S)).1.1.trace ∂wilsonLaw g l β haar‖ ≤ K * (c * β) ^ (R * S) :=
  strongCouplingAreaLaw g hg

end YangMills.Strong

#print axioms YangMills.Strong.strongCouplingAreaLaw
#print axioms YangMills.Strong.uniformAreaLaw
