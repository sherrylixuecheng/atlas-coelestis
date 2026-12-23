import GibbsMeasure.Mathlib.Probability.TailTriviality

/-!
# GibbsMeasure tail-triviality admission

This independent anchor exposes the pinned tail zero-one law and its conditional-expectation
form for later Gibbs and Ising assemblies. It stays outside the aggregate import root because
the GibbsMeasure Kolmogorov extension namespace conflicts with the Mathlib declaration already
used there.

Shared infrastructure, not the admission of a single catalogue entry: it lies in the import
closure of every GibbsMeasure-based entry (SM-37, CP-03, CP-13, CP-109, CP-111).
-/
