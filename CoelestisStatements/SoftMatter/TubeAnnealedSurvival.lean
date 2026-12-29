import CoelestisStatements.SoftMatter.TubeAnnealedCentroid

/-!
# PS-11 · Original tube survival under the sliding bead dynamics

An original bond label survives exactly while its contour site belongs
to every past occupied window. Site labels are `0,…,N−1` initially, and
newly inserted end bonds always get labels at least `N`, even on a
reversal. Original labels are exhausted precisely when the signed walk
has attained span at least `N`.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The finite-prefix condition in the physical erasure clock is exactly
the presence of an original bond in the actual chain window. -/
theorem tube_annealed_original_bond_survival (N : ℕ) (hN : 0 < N) (k : ℕ) (signs : ℕ → Bool) :
    (∃ i ∈ tubeWindowBonds N signs k, i < N) ↔
      ∀ i ≤ k, ∀ j ≤ k, tubeSignedContour i signs - tubeSignedContour j signs < (N : ℤ) := by
  sorry

end Coelestis.SoftMatter
