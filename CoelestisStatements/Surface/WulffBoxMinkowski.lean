import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SF-13 · Wulff comparison from the Minkowski variation: axis-parallel boxes

`Surface.WulffMixedVolume` (SF-13.1) derives `3 V ≤ P` from two geometric inputs about an
outer parallel volume `t ↦ |K + tW|`: its right derivative at `0` is the anisotropic perimeter
(`hVariation`), and the Brunn–Minkowski bound `V (1+t)³ ≤ |K + tW|` holds for equal volumes
(`hBrunnMinkowski`). Here both inputs are derived, for actual sets in `ℝ³ = Fin 3 → ℝ` with
Lebesgue measure, in the class where the competitor `K = [p, q]` and the Wulff body
`W = [r, s]` are axis-parallel boxes.

* `box_add_smul_box`: the Minkowski sum `[p,q] + t•[r,s] = [p + t r, q + t s]` for `t ≥ 0`.
* `box_parallelVolume`: its Lebesgue volume is `∏ᵢ (qᵢ - pᵢ + t (sᵢ - rᵢ))`.
* `wulffSupport_Icc_single`, `wulffSupport_Icc_neg_single`: the support function
  `h_W(v) = sup_{x ∈ W} v · x` of the box `W` in the directions `±eᵢ` is `sᵢ`, `-rᵢ`.
* `box_parallelVolume_hasDerivWithinAt` (first Minkowski variation): the right derivative of
  `t ↦ |K + tW|` at `0` is `boxWulffPerimeter W p q = Σ_facets area(F) · h_W(ν_F)`, the
  anisotropic perimeter of `K` (the facets of `K` have normals `±eᵢ` and area
  `∏_{j ≠ i} (q_j - p_j)`). This discharges `hVariation`.
* `box_brunnMinkowski`: `(|K|^{1/3} + t |W|^{1/3})³ ≤ |K + tW|`, written with cube roots
  `α³ = |K|`, `β³ = |W|`; proof by expanding the product and applying the
  three-term AM–GM inequality to the mixed terms. This discharges `hBrunnMinkowski`.
* `wulff_box_of_minkowski`: for a box `K` of positive volume and a box `W` of the same volume,
  `3 |K| ≤ P_W(K)`, obtained by applying `wulff_of_minkowski_volume_variation` to the actual
  parallel volume. Since `P_W(W) = 3|W|`, this is the Wulff inequality in the box class.

**Scope.** Labelled special case: only axis-parallel boxes as both competitor and Wulff body
(six coordinate normals). The facet area is the product of the side lengths, written into
`boxWulffPerimeter`; the support values are proved from the definition of `wulffSupport`.
General convex bodies need the general Brunn–Minkowski inequality and the first-variation
formula for mixed volumes; neither is proved here. Uniqueness (equality case) is not covered.

Statement file. Catalogue: SF-13.2–SF-13.4 (proposed).
-/

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Pointwise

namespace Coelestis.Surface

/-- Support function `h_W(v) = sup_{x ∈ W} v · x` of a set `W ⊆ ℝ³`. -/
noncomputable def wulffSupport (W : Set (Fin 3 → ℝ)) (v : Fin 3 → ℝ) : ℝ :=
  sSup ((fun x => ∑ i, v i * x i) '' W)

/-- Anisotropic perimeter `Σ_F area(F) · h_W(ν_F)` of the box `[p, q]` with respect to `W`:
the two facets with normals `±eᵢ` have area `∏_{j ≠ i} (q_j - p_j)`. -/
noncomputable def boxWulffPerimeter (W : Set (Fin 3 → ℝ)) (p q : Fin 3 → ℝ) : ℝ :=
  (wulffSupport W (Pi.single 0 1) + wulffSupport W (-Pi.single 0 1)) *
      ((q 1 - p 1) * (q 2 - p 2)) +
    (wulffSupport W (Pi.single 1 1) + wulffSupport W (-Pi.single 1 1)) *
      ((q 0 - p 0) * (q 2 - p 2)) +
    (wulffSupport W (Pi.single 2 1) + wulffSupport W (-Pi.single 2 1)) *
      ((q 0 - p 0) * (q 1 - p 1))

/-- Minkowski sum of two boxes: `[p, q] + t • [r, s] = [p + t r, q + t s]` for `t ≥ 0`. -/
theorem box_add_smul_box {p q r s : Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t) (hpq : p ≤ q)
    (hrs : r ≤ s) : Icc p q + t • Icc r s = Icc (p + t • r) (q + t • s) := by
  sorry

/-- Lebesgue volume of the outer parallel box `[p, q] + t • [r, s]`. -/
theorem box_parallelVolume {p q r s : Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t) (hpq : p ≤ q)
    (hrs : r ≤ s) :
    (volume (Icc p q + t • Icc r s)).toReal = ∏ i, (q i - p i + t * (s i - r i)) := by
  sorry

/-- The support function of the box `[r, s]` in the direction `eᵢ` is `sᵢ`. -/
theorem wulffSupport_Icc_single {r s : Fin 3 → ℝ} (hrs : r ≤ s) (i : Fin 3) :
    wulffSupport (Icc r s) (Pi.single i 1) = s i := by
  sorry

/-- The support function of the box `[r, s]` in the direction `-eᵢ` is `-rᵢ`. -/
theorem wulffSupport_Icc_neg_single {r s : Fin 3 → ℝ} (hrs : r ≤ s) (i : Fin 3) :
    wulffSupport (Icc r s) (-Pi.single i 1) = -r i := by
  sorry

/-- First Minkowski variation for boxes: the right derivative at `0` of the actual parallel
volume `t ↦ |[p, q] + t • [r, s]|` is the anisotropic perimeter of `[p, q]` with respect to the
Wulff box `[r, s]`. -/
theorem box_parallelVolume_hasDerivWithinAt {p q r s : Fin 3 → ℝ} (hpq : p ≤ q)
    (hrs : r ≤ s) :
    HasDerivWithinAt (fun t : ℝ => (volume (Icc p q + t • Icc r s)).toReal)
      (boxWulffPerimeter (Icc r s) p q) (Ici 0) 0 := by
  sorry

/-- Brunn–Minkowski inequality for boxes, cubed: if `α³ = |K|` and `β³ = |W|` (so `α, β` are
the real cube roots of the volumes), then `(α + t β)³ ≤ |K + t • W|` for `t ≥ 0`. -/
theorem box_brunnMinkowski {p q r s : Fin 3 → ℝ} {t α β : ℝ} (ht : 0 ≤ t) (hpq : p ≤ q)
    (hrs : r ≤ s)
    (hK : (volume (Icc p q)).toReal = α ^ 3) (hW : (volume (Icc r s)).toReal = β ^ 3) :
    (α + t * β) ^ 3 ≤ (volume (Icc p q + t • Icc r s)).toReal := by
  sorry

/-- Wulff comparison in the box class, through the first Minkowski variation: a box `K = [p, q]`
of positive volume and a Wulff box `W = [r, s]` of the same volume satisfy
`3 |K| ≤ P_W(K)`. Both geometric inputs of `wulff_of_minkowski_volume_variation` are derived
for the actual parallel volume `t ↦ |K + t • W|`. -/
theorem wulff_box_of_minkowski {p q r s : Fin 3 → ℝ} (hpq : ∀ i, p i < q i) (hrs : r ≤ s)
    (hVol : (volume (Icc r s)).toReal = (volume (Icc p q)).toReal) :
    3 * (volume (Icc p q)).toReal ≤ boxWulffPerimeter (Icc r s) p q := by
  sorry

end Coelestis.Surface
