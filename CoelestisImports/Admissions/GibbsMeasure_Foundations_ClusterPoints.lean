import GibbsMeasure.Topology.ClusterPoints

/-!
# GibbsMeasure cluster-point admission

This anchor exposes the pinned GibbsMeasure cluster-point results for downstream
Atlas entries. It is kept as an independent admission because the GibbsMeasure
Kolmogorov extension namespace conflicts with the Mathlib extension in the
aggregate import root.

Shared infrastructure, not the admission of a single catalogue entry: it lies in the import
closure of every GibbsMeasure-based entry (SM-37, CP-03, CP-13, CP-109, CP-111).
-/
