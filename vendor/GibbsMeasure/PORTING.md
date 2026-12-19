# GibbsMeasure selection

Matteo Cipollina and contributors, [GibbsMeasure v4.34.1](https://github.com/or4nge19/GibbsMeasure/tree/v4.34.1),
pinned to [0be14fa913f7bbf29b27d72b104148430bb6e70d](https://github.com/or4nge19/GibbsMeasure/tree/0be14fa913f7bbf29b27d72b104148430bb6e70d).
The [upstream Apache-2.0 licence](LICENSE) and the individual source headers are retained.
The upstream toolchain and Mathlib version are v4.34.1.

The catalogue selects Georgii Theorem (8.7) from
[`GibbsMeasure/Specification/DobrushinUniqueness.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/DobrushinUniqueness.lean).
The other 66 files are the transitive Lean import closure of that module.
The file list below records each path relative to the pinned repository.

## Toolchain port to Lean and Mathlib v4.37.0-rc2

- `GibbsMeasure/Mathlib/MeasureTheory/Constructions/CompactSystemCylinders.lean` — Adapt the compact-system predicate and bounded intersections, and mark the affected definitions noncomputable.
- `GibbsMeasure/Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean` — Supply the explicit family parameter to the compact-cylinder theorem.
- `GibbsMeasure/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean` — Import the Mathlib module now declaring uniqueness from set lintegrals.
- `GibbsMeasure/Mathlib/MeasureTheory/Measure/GiryMonad.lean` — Rename the upstream measurable-argument variants of bind_map and map_bind to avoid collision with the new Mathlib declarations.
- `GibbsMeasure/Mathlib/MeasureTheory/Measure/RegularContent.lean` — Use the bounded-intersection API for order predicates.
- `GibbsMeasure/Mathlib/Probability/Kernel/Proper.lean` — Use simplification for the membership equivalence left by convert.
- `GibbsMeasure/Mathlib/Probability/Martingale/Convergence.lean` — Supply the supremum bound and use the current equivalence of MemLp with finiteness of eLpNorm at positive exponent.
- `GibbsMeasure/Specification/DobrushinUniqueness.lean` — Use the renamed measurable-argument bind lemma.
- `GibbsMeasure/Specification/Structure.lean` — Use simplification for the membership equivalence left by convert.
- `GibbsMeasure/Specification.lean` — Rewrite the kernel value before applying measurability of the conditional, allowing Lean to infer the actual decidability instance.

- `GibbsMeasure/Mathlib/Analysis/Normed/Group/Tannery.lean` — Import the ENNReal sum module privately to make its helper available to the local proof.

## Selected files and dependencies

- [`GibbsMeasure/Mathlib/Analysis/Normed/Algebra/ClosedSubalgebra.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Analysis/Normed/Algebra/ClosedSubalgebra.lean)
- [`GibbsMeasure/Mathlib/Analysis/Normed/Group/Tannery.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Analysis/Normed/Group/Tannery.lean)
- [`GibbsMeasure/Mathlib/Analysis/Normed/Lp/LpEquiv.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Analysis/Normed/Lp/LpEquiv.lean)
- [`GibbsMeasure/Mathlib/Analysis/Normed/Lp/lpSpace.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Analysis/Normed/Lp/lpSpace.lean)
- [`GibbsMeasure/Mathlib/Analysis/SpecialFunctions/Tanh.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Analysis/SpecialFunctions/Tanh.lean)
- [`GibbsMeasure/Mathlib/Data/ENNReal/Basic.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Data/ENNReal/Basic.lean)
- [`GibbsMeasure/Mathlib/Data/Finset/Map.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Data/Finset/Map.lean)
- [`GibbsMeasure/Mathlib/Data/Finset/Update.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Data/Finset/Update.lean)
- [`GibbsMeasure/Mathlib/Logic/Function/DependsOn.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Logic/Function/DependsOn.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Constructions/CompactSystemCylinders.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Constructions/CompactSystemCylinders.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Constructions/Cylinders.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Constructions/Cylinders.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Constructions/PiWithDensity.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Constructions/PiWithDensity.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Function/BoundedMeasurable.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Function/BoundedMeasurable.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Function/SimpleFunc.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Function/SimpleFunc.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Integral/IntegrableOn.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Integral/IntegrableOn.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/MeasurableSpace/TrivialOn.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/MeasurableSpace/TrivialOn.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Measure/GiryMonad.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Measure/GiryMonad.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Measure/RegularContent.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Measure/RegularContent.lean)
- [`GibbsMeasure/Mathlib/MeasureTheory/Measure/WithSetwiseTopology.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/MeasureTheory/Measure/WithSetwiseTopology.lean)
- [`GibbsMeasure/Mathlib/Order/Cofinal.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Order/Cofinal.lean)
- [`GibbsMeasure/Mathlib/Probability/Kernel/Composition/MeasureComp.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Probability/Kernel/Composition/MeasureComp.lean)
- [`GibbsMeasure/Mathlib/Probability/Kernel/Proper.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Probability/Kernel/Proper.lean)
- [`GibbsMeasure/Mathlib/Probability/Martingale/Convergence.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Probability/Martingale/Convergence.lean)
- [`GibbsMeasure/Mathlib/Probability/TailTriviality.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Probability/TailTriviality.lean)
- [`GibbsMeasure/Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean)
- [`GibbsMeasure/Mathlib/Topology/Algebra/InfiniteSum/ENNRealMatrix.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Topology/Algebra/InfiniteSum/ENNRealMatrix.lean)
- [`GibbsMeasure/Mathlib/Topology/Algebra/InfiniteSum/Volume.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Topology/Algebra/InfiniteSum/Volume.lean)
- [`GibbsMeasure/Mathlib/Topology/MetricSpace/DependsOn.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Topology/MetricSpace/DependsOn.lean)
- [`GibbsMeasure/Mathlib/Topology/Order/LiminfLimsup.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Topology/Order/LiminfLimsup.lean)
- [`GibbsMeasure/Mathlib/Topology/UniformSpace/Pi.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Mathlib/Topology/UniformSpace/Pi.lean)
- [`GibbsMeasure/Potential/Existence.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential/Existence.lean)
- [`GibbsMeasure/Potential/FiniteReference.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential/FiniteReference.lean)
- [`GibbsMeasure/Potential/Quasilocal.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential/Quasilocal.lean)
- [`GibbsMeasure/Potential/QuasilocalSpecification.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential/QuasilocalSpecification.lean)
- [`GibbsMeasure/Potential/Space.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential/Space.lean)
- [`GibbsMeasure/Potential/Summable.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential/Summable.lean)
- [`GibbsMeasure/Potential/Transformation.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential/Transformation.lean)
- [`GibbsMeasure/Potential/UniformConvergence.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential/UniformConvergence.lean)
- [`GibbsMeasure/Potential.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Potential.lean)
- [`GibbsMeasure/Prereqs/Filtration/Consistent.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/Filtration/Consistent.lean)
- [`GibbsMeasure/Prereqs/Juxt.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/Juxt.lean)
- [`GibbsMeasure/Prereqs/Kernel/CondExp.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/Kernel/CondExp.lean)
- [`GibbsMeasure/Prereqs/Kernel/CondExpBind.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/Kernel/CondExpBind.lean)
- [`GibbsMeasure/Prereqs/Kernel/CondExpClass.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/Kernel/CondExpClass.lean)
- [`GibbsMeasure/Prereqs/Kernel/Feller.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/Kernel/Feller.lean)
- [`GibbsMeasure/Prereqs/MeasureExt.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/MeasureExt.lean)
- [`GibbsMeasure/Prereqs/SquareCylinders.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/SquareCylinders.lean)
- [`GibbsMeasure/Prereqs/Transformation.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Prereqs/Transformation.lean)
- [`GibbsMeasure/Specification/Dobrushin.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/Dobrushin.lean)
- [`GibbsMeasure/Specification/DobrushinUniqueness.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/DobrushinUniqueness.lean)
- [`GibbsMeasure/Specification/Existence.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/Existence.lean)
- [`GibbsMeasure/Specification/LocalContinuity.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/LocalContinuity.lean)
- [`GibbsMeasure/Specification/NetEquicontinuity.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/NetEquicontinuity.lean)
- [`GibbsMeasure/Specification/Oscillation.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/Oscillation.lean)
- [`GibbsMeasure/Specification/QuasilocalAlgebra.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/QuasilocalAlgebra.lean)
- [`GibbsMeasure/Specification/QuasilocalSpecification.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/QuasilocalSpecification.lean)
- [`GibbsMeasure/Specification/Quasilocality.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/Quasilocality.lean)
- [`GibbsMeasure/Specification/Rescaling.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/Rescaling.lean)
- [`GibbsMeasure/Specification/Structure.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification/Structure.lean)
- [`GibbsMeasure/Specification.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Specification.lean)
- [`GibbsMeasure/Topology/ClusterPoints.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Topology/ClusterPoints.lean)
- [`GibbsMeasure/Topology/LocalConvergence.lean`](https://github.com/or4nge19/GibbsMeasure/blob/0be14fa913f7bbf29b27d72b104148430bb6e70d/GibbsMeasure/Topology/LocalConvergence.lean)
