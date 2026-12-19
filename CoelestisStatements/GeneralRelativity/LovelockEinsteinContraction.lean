import CoelestisStatements.GeneralRelativity.LovelockDimensionCutoff

/-!
# First-order Lovelock contraction and the mixed Einstein tensor (GR-15 supplement)

For curvature components alternating in both pairs of indices, the determinant
with three Kronecker-delta rows expands into six terms. Contracting its first
two columns against the curvature tensor leaves the Ricci contraction and half
the scalar contraction with the identity. This is the same index convention
as the first-order Lovelock term. It does not classify arbitrary natural
divergence-free metric tensors.
-/

open scoped BigOperators

namespace Coelestis.GeneralRelativity

set_option autoImplicit false


/-- The first-order generalized-delta contraction equals the mixed Einstein
tensor, with the curvature pair antisymmetries made explicit. -/
theorem lovelockEinstein_explicit_contraction {n : ℕ}
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n)
    (hLeft : ∀ c d e f, R c d e f = -R d c e f)
    (hRight : ∀ c d e f, R c d e f = -R c d f e) :
    -(1 / 4 : ℝ) * (∑ c, ∑ d, ∑ e, ∑ f,
      (Matrix.of (fun i j : Fin 3 =>
        if (![a, c, d] : Fin 3 → Fin n) i = (![b, e, f] : Fin 3 → Fin n) j
        then (1 : ℝ) else 0)).det * R e f c d) =
    (∑ d, R a d b d) - (if a = b then (1 : ℝ) else 0) *
      (∑ c, ∑ d, R c d c d) / 2 := by
  sorry

/-- The order-one component in the existing Lovelock definition is the mixed Einstein tensor. -/
theorem lovelockTensorComponent_one_eq_einstein {n : ℕ}
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n)
    (hLeft : ∀ c d e f, R c d e f = -R d c e f)
    (hRight : ∀ c d e f, R c d e f = -R c d f e) :
    lovelockTensorComponent 1 R a b =
      (∑ d, R a d b d) - (if a = b then (1 : ℝ) else 0) *
        (∑ c, ∑ d, R c d c d) / 2 := by
  sorry

end Coelestis.GeneralRelativity
