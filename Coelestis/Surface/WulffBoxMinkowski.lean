import Coelestis.Surface.WulffMixedVolume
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

Proof author: Claude Opus 5.5 medium. Catalogue: SF-13.2–SF-13.4 (proposed).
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

private lemma exists_split_Icc {p q r s t x : ℝ} (ht : 0 ≤ t) (hpq : p ≤ q) (hrs : r ≤ s)
    (hlo : p + t * r ≤ x) (hhi : x ≤ q + t * s) :
    ∃ y z, (p ≤ y ∧ y ≤ q) ∧ (r ≤ z ∧ z ≤ s) ∧ y + t * z = x := by
  by_cases hx : x ≤ q + t * r
  · exact ⟨x - t * r, r, ⟨by linarith, by linarith⟩, ⟨le_rfl, hrs⟩, by ring⟩
  · push Not at hx
    have htpos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht
      subst ht0
      linarith
    refine ⟨q, (x - q) / t, ⟨hpq, le_rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ htpos]; linarith
    · rw [div_le_iff₀ htpos]; linarith
    · field_simp
      ring

/-- Minkowski sum of two boxes: `[p, q] + t • [r, s] = [p + t r, q + t s]` for `t ≥ 0`. -/
theorem box_add_smul_box {p q r s : Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t) (hpq : p ≤ q)
    (hrs : r ≤ s) : Icc p q + t • Icc r s = Icc (p + t • r) (q + t • s) := by
  ext x
  simp only [Set.mem_add, Set.mem_smul_set, Set.mem_Icc, Pi.le_def, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, _, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := mul_le_mul_of_nonneg_left (hz1 i) ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hy1 i]
    · have := mul_le_mul_of_nonneg_left (hz2 i) ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hy2 i]
  · rintro ⟨hlo, hhi⟩
    have key : ∀ i, ∃ yz : ℝ × ℝ, (p i ≤ yz.1 ∧ yz.1 ≤ q i) ∧ (r i ≤ yz.2 ∧ yz.2 ≤ s i) ∧
        yz.1 + t * yz.2 = x i := by
      intro i
      obtain ⟨y, z, hy, hz, hyz⟩ := exists_split_Icc ht (hpq i) (hrs i) (hlo i) (hhi i)
      exact ⟨(y, z), hy, hz, hyz⟩
    choose yz hyz using key
    refine ⟨fun i => (yz i).1, ⟨fun i => (hyz i).1.1, fun i => (hyz i).1.2⟩,
      t • fun i => (yz i).2, ⟨fun i => (yz i).2, ⟨fun i => (hyz i).2.1.1,
        fun i => (hyz i).2.1.2⟩, rfl⟩, ?_⟩
    funext i
    simpa using (hyz i).2.2

/-- Lebesgue volume of the outer parallel box `[p, q] + t • [r, s]`. -/
theorem box_parallelVolume {p q r s : Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t) (hpq : p ≤ q)
    (hrs : r ≤ s) :
    (volume (Icc p q + t • Icc r s)).toReal = ∏ i, (q i - p i + t * (s i - r i)) := by
  rw [box_add_smul_box ht hpq hrs, Real.volume_Icc_pi_toReal]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro i
    have := mul_le_mul_of_nonneg_left (hrs i) ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hpq i]

/-- The support function of the box `[r, s]` in the direction `eᵢ` is `sᵢ`. -/
theorem wulffSupport_Icc_single {r s : Fin 3 → ℝ} (hrs : r ≤ s) (i : Fin 3) :
    wulffSupport (Icc r s) (Pi.single i 1) = s i := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨s, ⟨hrs, le_rfl⟩, by simp [Pi.single_apply]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [Pi.single_apply] using hx.2 i

/-- The support function of the box `[r, s]` in the direction `-eᵢ` is `-rᵢ`. -/
theorem wulffSupport_Icc_neg_single {r s : Fin 3 → ℝ} (hrs : r ≤ s) (i : Fin 3) :
    wulffSupport (Icc r s) (-Pi.single i 1) = -r i := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨r, ⟨le_rfl, hrs⟩, by simp [Pi.single_apply]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [Pi.single_apply] using hx.1 i

/-- First Minkowski variation for boxes: the right derivative at `0` of the actual parallel
volume `t ↦ |[p, q] + t • [r, s]|` is the anisotropic perimeter of `[p, q]` with respect to the
Wulff box `[r, s]`. -/
theorem box_parallelVolume_hasDerivWithinAt {p q r s : Fin 3 → ℝ} (hpq : p ≤ q)
    (hrs : r ≤ s) :
    HasDerivWithinAt (fun t : ℝ => (volume (Icc p q + t • Icc r s)).toReal)
      (boxWulffPerimeter (Icc r s) p q) (Ici 0) 0 := by
  have hLin : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => q i - p i + t * (s i - r i)) (s i - r i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (s i - r i)).const_add (q i - p i)
  have hPoly : HasDerivAt (fun t : ℝ => ∏ i, (q i - p i + t * (s i - r i)))
      (boxWulffPerimeter (Icc r s) p q) 0 := by
    simp only [Fin.prod_univ_three]
    convert ((hLin 0).mul (hLin 1)).mul (hLin 2) using 1
    simp only [boxWulffPerimeter, wulffSupport_Icc_single hrs, wulffSupport_Icc_neg_single hrs,
      Pi.mul_apply]
    ring
  exact hPoly.hasDerivWithinAt.congr (fun t ht => box_parallelVolume (mem_Ici.mp ht) hpq hrs)
    (box_parallelVolume le_rfl hpq hrs)

private lemma three_mul_le_add_of_mul_eq_cube {x y z m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hprod : x * y * z = m ^ 3) : 3 * m ≤ x + y + z := by
  have hS : 0 ≤ x + y + z := by positivity
  have h27 : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    nlinarith [mul_nonneg hS (sq_nonneg (x - y)), mul_nonneg hS (sq_nonneg (y - z)),
      mul_nonneg hS (sq_nonneg (x - z)), mul_nonneg hx (sq_nonneg (y - z)),
      mul_nonneg hy (sq_nonneg (x - z)), mul_nonneg hz (sq_nonneg (x - y))]
  apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hS
  calc (3 * m) ^ 3 = 27 * (x * y * z) := by rw [hprod]; ring
    _ ≤ (x + y + z) ^ 3 := h27

/-- Brunn–Minkowski inequality for boxes, cubed: if `α³ = |K|` and `β³ = |W|` (so `α, β` are
the real cube roots of the volumes), then `(α + t β)³ ≤ |K + t • W|` for `t ≥ 0`. -/
theorem box_brunnMinkowski {p q r s : Fin 3 → ℝ} {t α β : ℝ} (ht : 0 ≤ t) (hpq : p ≤ q)
    (hrs : r ≤ s)
    (hK : (volume (Icc p q)).toReal = α ^ 3) (hW : (volume (Icc r s)).toReal = β ^ 3) :
    (α + t * β) ^ 3 ≤ (volume (Icc p q + t • Icc r s)).toReal := by
  rw [box_parallelVolume ht hpq hrs, Fin.prod_univ_three]
  rw [Real.volume_Icc_pi_toReal hpq, Fin.prod_univ_three] at hK
  rw [Real.volume_Icc_pi_toReal hrs, Fin.prod_univ_three] at hW
  have ha0 : 0 ≤ q 0 - p 0 := sub_nonneg.mpr (hpq 0)
  have ha1 : 0 ≤ q 1 - p 1 := sub_nonneg.mpr (hpq 1)
  have ha2 : 0 ≤ q 2 - p 2 := sub_nonneg.mpr (hpq 2)
  have hb0 : 0 ≤ s 0 - r 0 := sub_nonneg.mpr (hrs 0)
  have hb1 : 0 ≤ s 1 - r 1 := sub_nonneg.mpr (hrs 1)
  have hb2 : 0 ≤ s 2 - r 2 := sub_nonneg.mpr (hrs 2)
  generalize q 0 - p 0 = a0 at *
  generalize q 1 - p 1 = a1 at *
  generalize q 2 - p 2 = a2 at *
  generalize s 0 - r 0 = b0 at *
  generalize s 1 - r 1 = b1 at *
  generalize s 2 - r 2 = b2 at *
  have hX := three_mul_le_add_of_mul_eq_cube (m := α ^ 2 * β) (mul_nonneg (mul_nonneg hb0 ha1) ha2)
    (mul_nonneg (mul_nonneg ha0 hb1) ha2) (mul_nonneg (mul_nonneg ha0 ha1) hb2)
    (by rw [show b0 * a1 * a2 * (a0 * b1 * a2) * (a0 * a1 * b2) =
        (a0 * a1 * a2) ^ 2 * (b0 * b1 * b2) by ring, hK, hW]; ring)
  have hY := three_mul_le_add_of_mul_eq_cube (m := α * β ^ 2) (mul_nonneg (mul_nonneg ha0 hb1) hb2)
    (mul_nonneg (mul_nonneg hb0 ha1) hb2) (mul_nonneg (mul_nonneg hb0 hb1) ha2)
    (by rw [show a0 * b1 * b2 * (b0 * a1 * b2) * (b0 * b1 * a2) =
        (a0 * a1 * a2) * (b0 * b1 * b2) ^ 2 by ring, hK, hW]; ring)
  have hX' := mul_le_mul_of_nonneg_left hX ht
  have hY' := mul_le_mul_of_nonneg_left hY (sq_nonneg t)
  have hW3 : t ^ 3 * (b0 * b1 * b2) = t ^ 3 * β ^ 3 := by rw [hW]
  nlinarith [hX', hY', hK, hW3]

/-- Wulff comparison in the box class, through the first Minkowski variation: a box `K = [p, q]`
of positive volume and a Wulff box `W = [r, s]` of the same volume satisfy
`3 |K| ≤ P_W(K)`. Both geometric inputs of `wulff_of_minkowski_volume_variation` are derived
for the actual parallel volume `t ↦ |K + t • W|`. -/
theorem wulff_box_of_minkowski {p q r s : Fin 3 → ℝ} (hpq : ∀ i, p i < q i) (hrs : r ≤ s)
    (hVol : (volume (Icc r s)).toReal = (volume (Icc p q)).toReal) :
    3 * (volume (Icc p q)).toReal ≤ boxWulffPerimeter (Icc r s) p q := by
  have hpq' : p ≤ q := fun i => (hpq i).le
  have hVpos : 0 < (volume (Icc p q)).toReal := by
    rw [Real.volume_Icc_pi_toReal hpq']
    exact Finset.prod_pos fun i _ => sub_pos.mpr (hpq i)
  set V := (volume (Icc p q)).toReal with hV
  have hα3 : (V ^ (1 / 3 : ℝ)) ^ 3 = V := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hVpos.le]
    norm_num
  refine wulff_of_minkowski_volume_variation
    (fun t : ℝ => (volume (Icc p q + t • Icc r s)).toReal) V _ hVpos ?_
    (box_parallelVolume_hasDerivWithinAt hpq' hrs) ?_
  · show (volume (Icc p q + (0 : ℝ) • Icc r s)).toReal = V
    rw [box_parallelVolume le_rfl hpq' hrs, hV, Real.volume_Icc_pi_toReal hpq']
    simp
  · intro t ht
    have hBM := box_brunnMinkowski ht.le hpq' hrs hα3.symm (hVol.trans hα3.symm)
    calc V * (1 + t) ^ 3 = (V ^ (1 / 3 : ℝ)) ^ 3 * (1 + t) ^ 3 := by rw [hα3]
      _ = (V ^ (1 / 3 : ℝ) + t * V ^ (1 / 3 : ℝ)) ^ 3 := by ring
      _ ≤ _ := hBM

end Coelestis.Surface
