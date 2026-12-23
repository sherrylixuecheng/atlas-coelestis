import GibbsMeasure.Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# GibbsMeasure kernel-composition admission

This anchor exposes the pinned integral composition lemmas for probability kernels.
It remains independent from the aggregate root because the GibbsMeasure probability
closure has a Kolmogorov-extension namespace that conflicts with the Mathlib root.

Shared infrastructure, not the admission of a single catalogue entry: it lies in the import
closure of every GibbsMeasure-based entry (SM-37, CP-03, CP-13, CP-109, CP-111).
-/
