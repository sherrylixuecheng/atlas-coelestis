import Coelestis.Surface.WulffBoxMinkowski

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
  simp only [boxWulffPerimeter, wulffSupport_Icc_single hrs, wulffSupport_Icc_neg_single hrs]
  ring

private lemma amgm3_le {x y z m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hprod : x * y * z = m ^ 3) : 3 * m ≤ x + y + z := by
  have hS : 0 ≤ x + y + z := by positivity
  have h27 : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    nlinarith [mul_nonneg hS (sq_nonneg (x - y)), mul_nonneg hS (sq_nonneg (y - z)),
      mul_nonneg hS (sq_nonneg (x - z)), mul_nonneg hx (sq_nonneg (y - z)),
      mul_nonneg hy (sq_nonneg (x - z)), mul_nonneg hz (sq_nonneg (x - y))]
  apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hS
  calc (3 * m) ^ 3 = 27 * (x * y * z) := by rw [hprod]; ring
    _ ≤ (x + y + z) ^ 3 := h27

/-- Equality in the three-term AM–GM inequality. -/
private lemma amgm3_eq {x y z m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hm : 0 < m)
    (hprod : x * y * z = m ^ 3) (hsum : x + y + z = 3 * m) : x = m ∧ y = m ∧ z = m := by
  have hcube : (x + y + z) ^ 3 = 27 * (x * y * z) := by rw [hsum, hprod]; ring
  have hE : (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2) +
      6 * (x * (y - z) ^ 2 + y * (x - z) ^ 2 + z * (x - y) ^ 2) = 0 := by
    linear_combination 2 * hcube
  have hR : 0 ≤ x * (y - z) ^ 2 + y * (x - z) ^ 2 + z * (x - y) ^ 2 := by positivity
  have hS : 0 < x + y + z := by rw [hsum]; linarith
  have hQ0 : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 := by positivity
  have hSQ : (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2) = 0 := by
    have := mul_nonneg hS.le hQ0
    linarith
  have hQ := (mul_eq_zero.mp hSQ).resolve_left hS.ne'
  have hxy : (x - y) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have hyz : (y - z) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have hxy' := sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp hxy)
  have hyz' := sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp hyz)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Scaled Wulff comparison in the box class: if `|K| = k³ |W|`, then
`3 k² |W| ≤ P_W(K)`; `3 k² |W|` is the perimeter of the scaled Wulff box `k W`. -/
theorem box_wulff_scaled_le {p q r s : Fin 3 → ℝ} {k : ℝ} (hpq : p ≤ q) (hrs : r ≤ s)
    (hVol : (volume (Icc p q)).toReal = k ^ 3 * (volume (Icc r s)).toReal) :
    3 * (k ^ 2 * (volume (Icc r s)).toReal) ≤ boxWulffPerimeter (Icc r s) p q := by
  rw [boxWulffPerimeter_Icc hrs]
  rw [Real.volume_Icc_pi_toReal hpq, Real.volume_Icc_pi_toReal hrs, Fin.prod_univ_three,
    Fin.prod_univ_three] at hVol
  rw [Real.volume_Icc_pi_toReal hrs, Fin.prod_univ_three]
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
  have h := amgm3_le (m := k ^ 2 * (b0 * b1 * b2)) (mul_nonneg hb0 (mul_nonneg ha1 ha2))
    (mul_nonneg hb1 (mul_nonneg ha0 ha2)) (mul_nonneg hb2 (mul_nonneg ha0 ha1))
    (by rw [show b0 * (a1 * a2) * (b1 * (a0 * a2)) * (b2 * (a0 * a1)) =
        (a0 * a1 * a2) ^ 2 * (b0 * b1 * b2) by ring, hVol]; ring)
  linarith

/-- Equality case of the scaled Wulff comparison in the box class: for a box `K = [p, q]` of
positive volume with `|K| = k³ |W|`, `k > 0`, the perimeter `P_W(K)` attains its lower bound
`3 k² |W|` exactly when `K = {c} + k • W` is a translate of the scaled Wulff box. -/
theorem box_wulff_eq_iff {p q r s : Fin 3 → ℝ} {k : ℝ} (hpq : ∀ i, p i < q i) (hrs : r ≤ s)
    (hk : 0 < k) (hVol : (volume (Icc p q)).toReal = k ^ 3 * (volume (Icc r s)).toReal) :
    boxWulffPerimeter (Icc r s) p q = 3 * (k ^ 2 * (volume (Icc r s)).toReal) ↔
      ∃ c : Fin 3 → ℝ, Icc p q = {c} + k • Icc r s := by
  have hpq' : p ≤ q := fun i => (hpq i).le
  rw [boxWulffPerimeter_Icc hrs, Real.volume_Icc_pi_toReal hrs, Fin.prod_univ_three]
  rw [Real.volume_Icc_pi_toReal hpq', Real.volume_Icc_pi_toReal hrs, Fin.prod_univ_three,
    Fin.prod_univ_three] at hVol
  constructor
  · intro hEq
    have ha0 : 0 < q 0 - p 0 := sub_pos.mpr (hpq 0)
    have ha1 : 0 < q 1 - p 1 := sub_pos.mpr (hpq 1)
    have ha2 : 0 < q 2 - p 2 := sub_pos.mpr (hpq 2)
    have hb0 : 0 ≤ s 0 - r 0 := sub_nonneg.mpr (hrs 0)
    have hb1 : 0 ≤ s 1 - r 1 := sub_nonneg.mpr (hrs 1)
    have hb2 : 0 ≤ s 2 - r 2 := sub_nonneg.mpr (hrs 2)
    have hKpos : 0 < (q 0 - p 0) * (q 1 - p 1) * (q 2 - p 2) := by positivity
    have hBpos : 0 < (s 0 - r 0) * (s 1 - r 1) * (s 2 - r 2) :=
      (pos_iff_pos_of_mul_pos (hVol ▸ hKpos)).mp (pow_pos hk 3)
    have hm : 0 < k ^ 2 * ((s 0 - r 0) * (s 1 - r 1) * (s 2 - r 2)) := by positivity
    obtain ⟨hx, hy, hz⟩ := amgm3_eq (mul_nonneg hb0 (mul_nonneg ha1.le ha2.le))
      (mul_nonneg hb1 (mul_nonneg ha0.le ha2.le)) (mul_nonneg hb2 (mul_nonneg ha0.le ha1.le))
      hm (by rw [show (s 0 - r 0) * ((q 1 - p 1) * (q 2 - p 2)) *
          ((s 1 - r 1) * ((q 0 - p 0) * (q 2 - p 2))) *
          ((s 2 - r 2) * ((q 0 - p 0) * (q 1 - p 1))) =
          ((q 0 - p 0) * (q 1 - p 1) * (q 2 - p 2)) ^ 2 *
            ((s 0 - r 0) * (s 1 - r 1) * (s 2 - r 2)) by ring, hVol]; ring)
      (by linarith)
    have e0 : q 0 - p 0 = k * (s 0 - r 0) := mul_right_cancel₀ hm.ne' (by
      linear_combination (-(q 0 - p 0)) * hx + (s 0 - r 0) * hVol)
    have e1 : q 1 - p 1 = k * (s 1 - r 1) := mul_right_cancel₀ hm.ne' (by
      linear_combination (-(q 1 - p 1)) * hy + (s 1 - r 1) * hVol)
    have e2 : q 2 - p 2 = k * (s 2 - r 2) := mul_right_cancel₀ hm.ne' (by
      linear_combination (-(q 2 - p 2)) * hz + (s 2 - r 2) * hVol)
    refine ⟨p - k • r, ?_⟩
    rw [← Icc_self, box_add_smul_box hk.le le_rfl hrs]
    congr 1 <;> funext i <;> fin_cases i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp <;> linarith
  · rintro ⟨c, hc⟩
    rw [← Icc_self, box_add_smul_box hk.le le_rfl hrs, Icc_eq_Icc_iff hpq'] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Uniqueness of the Wulff box at fixed volume: a box `K = [p, q]` of positive volume with
`|K| = |W|` whose anisotropic perimeter does not exceed that of the Wulff box `W = [r, s]` is a
translate of `W`. -/
theorem box_wulff_unique {p q r s : Fin 3 → ℝ} (hpq : ∀ i, p i < q i) (hrs : r ≤ s)
    (hVol : (volume (Icc r s)).toReal = (volume (Icc p q)).toReal)
    (hMin : boxWulffPerimeter (Icc r s) p q ≤ boxWulffPerimeter (Icc r s) r s) :
    ∃ c : Fin 3 → ℝ, Icc p q = {c} + Icc r s := by
  have hpq' : p ≤ q := fun i => (hpq i).le
  have hVol1 : (volume (Icc p q)).toReal = (1 : ℝ) ^ 3 * (volume (Icc r s)).toReal := by
    rw [hVol]; ring
  have hSelf : boxWulffPerimeter (Icc r s) r s = 3 * ((1 : ℝ) ^ 2 * (volume (Icc r s)).toReal) := by
    rw [boxWulffPerimeter_Icc hrs, Real.volume_Icc_pi_toReal hrs, Fin.prod_univ_three]
    ring
  have hLow := box_wulff_scaled_le hpq' hrs hVol1
  obtain ⟨c, hc⟩ := (box_wulff_eq_iff hpq hrs one_pos hVol1).mp (by linarith)
  exact ⟨c, by rw [hc, one_smul]⟩

end Coelestis.Surface
