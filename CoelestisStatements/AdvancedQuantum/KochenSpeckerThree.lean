import CoelestisStatements.AdvancedQuantum.KochenSpecker

/-!
# QA-12 · Kochen–Specker theorem in dimension 3 (statement)

**Theory.** Kochen and Specker (1967): no noncontextual 0/1 value assignment exists on a
three-dimensional real or complex Hilbert space. With `kochen_specker` (QA-12.1, dimension `≥ 4`)
this covers every finite dimension `≥ 3`.

**Setting.** `E` is a real or complex (`RCLike 𝕜`) inner-product space; `IsKSAssignment` is the
definition of `AdvancedQuantum.KochenSpecker`: `v : E → ℕ` with values in `{0, 1}` and sum 1 over
every orthonormal basis given as a `Finset` of `dim E` orthonormal vectors.

**Assumptions.** `finrank 𝕜 E = 3` (QA-12.9), or `3 ≤ finrank 𝕜 E` (QA-12.10). Nothing else.

**Not covered.** Infinite dimension, state-independent inequalities, explicit finite
Kochen–Specker sets in dimension 3 (117, 33 or 31 vectors). The proof
(`Coelestis/AdvancedQuantum/KochenSpeckerThree.lean`) goes through the continuity part of
Gleason's theorem (QA-10) and is non-constructive.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
Catalogue id QA-12 (proposed propositions QA-12.9, QA-12.10).
-/

namespace Coelestis.AdvancedQuantum

open Module

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **QA-12.9 · Kochen–Specker theorem, dimension 3.** On a real or complex inner-product space
of dimension 3 there is no Kochen–Specker value assignment. -/
theorem kochen_specker_three [FiniteDimensional 𝕜 E] (hdim : finrank 𝕜 E = 3) (v : E → ℕ) :
    ¬ IsKSAssignment 𝕜 v := by
  sorry

/-- **QA-12.10 · Kochen–Specker theorem, every dimension `≥ 3`.** On a real or complex
inner-product space of finite dimension at least 3 there is no Kochen–Specker value assignment
(QA-12.9 for dimension 3, QA-12.1 for dimension at least 4). -/
theorem kochen_specker_of_three_le [FiniteDimensional 𝕜 E] (hdim : 3 ≤ finrank 𝕜 E)
    (v : E → ℕ) : ¬ IsKSAssignment 𝕜 v := by
  sorry

end Coelestis.AdvancedQuantum
