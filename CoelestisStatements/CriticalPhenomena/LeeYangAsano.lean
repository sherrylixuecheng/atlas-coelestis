import Mathlib

/-!
# CP-08 · Open unit disk stability under Asano contraction

Bivariate multiaffine nonvanishing implies a norm inequality on each
one-variable slice. Extend the two families of inequalities to the closed
disk and evaluate at ±1. Adding the four squared inequalities bounds the
bilinear coefficient by the constant coefficient. This permits a single
vertex-variable contraction. Iterating on an arbitrary finite Ising graph
also requires a compatible edge-product encoding.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- If a bivariate multiaffine polynomial is nonzero on the bidisc,
its Asano contraction is nonzero on the disc. -/
theorem leeYang_asano_contract (A B C D : ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
      A + B * z + (C + D * z) * w ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) : A + D * z ≠ 0 := by
  sorry

end Coelestis.CriticalPhenomena
