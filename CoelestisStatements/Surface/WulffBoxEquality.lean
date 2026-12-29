import CoelestisStatements.Surface.WulffMixedVolume
import CoelestisStatements.Surface.WulffBoxMinkowski

/-!
# SF-13 · Equality case of the Wulff comparison in the box class

Setting as in `Surface.WulffBoxMinkowski`: sets in `ℝ³ = Fin 3 → ℝ` with Lebesgue measure, a
competitor box `K = [p, q]` and a Wulff box `W = [r, s]`, support function
`h_W(v) = sup_{x ∈ W} v · x`, and the anisotropic perimeter
`P_W(K) = Σ_F area(F) · h_W(ν_F)` (`boxWulffPerimeter`).

* `boxWulffPerimeter_Icc`: with the support values of `W`, `P_W(K)` is the mixed term
  `Σᵢ (sᵢ - rᵢ) ∏_{j ≠ i} (q_j - p_j)` (so `P_W(K) = 3 V(K, K, W)` for boxes).
* `box_wulff_scaled_le`: if `|K| = k³ |W|`, then `3 k² |W| ≤ P_W(K)`.
* `box_wulff_eq_iff`: if moreover `K` has positive volume and `k > 0`, equality holds
  exactly when `K = {c} + k • W` for some translation `c`: the equal-volume scaled translate
  of the Wulff box is the only minimizer among boxes.
* `box_wulff_unique`: at fixed volume `|K| = |W|`, if `P_W(K) ≤ P_W(W)` then `K` is a
  translate `{c} + W` of the Wulff box.

Proof: the three terms of `P_W(K)` have product `(k² |W|)³`; the three-term AM–GM inequality
gives the bound, and equality in AM–GM forces the three terms to be equal, which (after
cancelling the positive volume) gives `qᵢ - pᵢ = k (sᵢ - rᵢ)` for each `i`.

**Scope.** Labelled special case: both bodies are axis-parallel boxes (six coordinate
normals). Polytope or general convex competitors, and the equality case of the general
Brunn–Minkowski inequality, are not covered.

Proof author: Claude Opus 5.5 medium. Catalogue: SF-13.5–SF-13.7 (proposed).
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped Pointwise

namespace Coelestis.Surface

/-- The anisotropic perimeter of `[p, q]` with respect to the Wulff box `[r, s]`, with the
support values of `[r, s]` inserted. -/
theorem boxWulffPerimeter_Icc {r s : Fin 3 → ℝ} (hrs : r ≤ s) (p q : Fin 3 → ℝ) :
    boxWulffPerimeter (Icc r s) p q =
      (s 0 - r 0) * ((q 1 - p 1) * (q 2 - p 2)) + (s 1 - r 1) * ((q 0 - p 0) * (q 2 - p 2)) +
        (s 2 - r 2) * ((q 0 - p 0) * (q 1 - p 1)) := by
  sorry

/-- Scaled Wulff comparison in the box class: if `|K| = k³ |W|`, then
`3 k² |W| ≤ P_W(K)`; `3 k² |W|` is the perimeter of the scaled Wulff box `k W`. -/
theorem box_wulff_scaled_le {p q r s : Fin 3 → ℝ} {k : ℝ} (hpq : p ≤ q) (hrs : r ≤ s)
    (hVol : (volume (Icc p q)).toReal = k ^ 3 * (volume (Icc r s)).toReal) :
    3 * (k ^ 2 * (volume (Icc r s)).toReal) ≤ boxWulffPerimeter (Icc r s) p q := by
  sorry

/-- Equality case of the scaled Wulff comparison in the box class: for a box `K = [p, q]` of
positive volume with `|K| = k³ |W|`, `k > 0`, the perimeter `P_W(K)` attains its lower bound
`3 k² |W|` exactly when `K = {c} + k • W` is a translate of the scaled Wulff box. -/
theorem box_wulff_eq_iff {p q r s : Fin 3 → ℝ} {k : ℝ} (hpq : ∀ i, p i < q i) (hrs : r ≤ s)
    (hk : 0 < k) (hVol : (volume (Icc p q)).toReal = k ^ 3 * (volume (Icc r s)).toReal) :
    boxWulffPerimeter (Icc r s) p q = 3 * (k ^ 2 * (volume (Icc r s)).toReal) ↔
      ∃ c : Fin 3 → ℝ, Icc p q = {c} + k • Icc r s := by
  sorry

/-- Uniqueness of the Wulff box at fixed volume: a box `K = [p, q]` of positive volume with
`|K| = |W|` whose anisotropic perimeter does not exceed that of the Wulff box `W = [r, s]` is a
translate of `W`. -/
theorem box_wulff_unique {p q r s : Fin 3 → ℝ} (hpq : ∀ i, p i < q i) (hrs : r ≤ s)
    (hVol : (volume (Icc r s)).toReal = (volume (Icc p q)).toReal)
    (hMin : boxWulffPerimeter (Icc r s) p q ≤ boxWulffPerimeter (Icc r s) r s) :
    ∃ c : Fin 3 → ℝ, Icc p q = {c} + Icc r s := by
  sorry

end Coelestis.Surface
