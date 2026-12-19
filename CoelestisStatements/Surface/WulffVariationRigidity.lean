import Mathlib

/-!
# SF-09 · From first-variation equality to Brunn–Minkowski equality

For a volume-matched convex competitor, assume the cube root of outer
parallel volume is concave in the offset and lies above its
Brunn–Minkowski affine lower bound. Its one-sided derivative is the
same as that lower bound exactly in the equality case. Concavity then
forces equality at every positive offset. The geometric
Brunn–Minkowski equality theorem and its hypotheses remain separate.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Set Filter Topology
/-- Concavity converts matching initial slope to equality at each positive offset. -/
theorem wulff_variation_rigidity (f : ℝ → ℝ) (m : ℝ)
    (hConc : ConcaveOn ℝ (Ici 0) f)
    (hDeriv : HasDerivWithinAt f m (Ici 0) 0)
    (hLower : ∀ t > 0, f 0 + m * t ≤ f t) (t : ℝ) (ht : 0 < t) :
    f t = f 0 + m * t := by
  sorry

end Coelestis.Surface
