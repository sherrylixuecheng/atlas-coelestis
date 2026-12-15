import A4Proof.Core
import A4Proof.MainGoal
import A4Proof.Proof01_Foundation
import A4Proof.Proof02_NonPositiveL0
import A4Proof.Proof04_ConcaveReduction
import A4Proof.Proof07_NeutralSufficiency
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Positive-definite sector and inverse quadratic form

For a negative offset, dual couplings bound the inverse form at a unit kernel vector. Weighted Cauchy–Schwarz then gives nonnegativity of the original quartic. For related inverse-form arguments, see the same-model work cited in the manuscript.
-/

namespace A4Proof

/-! ## 1. Easy branch `Λ₀ ≥ 0` under `S1` -/

private lemma sector_S1_nonneg_l0 (l : Couplings) (hS1 : S1 l) (h0 : 0 ≤ l.l0)
    (u v w : Doublet) : 0 ≤ potential l u v w := by
  rcases hS1 with ⟨h3, hs⟩
  have ep (r i : ℝ) : 0 ≤ edge l r i :=
    le_trans (mul_nonneg (le_of_lt hs) (by positivity)) (edge_lower l r i)
  have hdiag :
      (l.l0 + l.l3) / 3 * ((re u u) ^ 2 + (re v v) ^ 2 + (re w w) ^ 2) +
      (2 * l.l0 - l.l3) / 3 * (re u u * re v v + re v v * re w w + re w w * re u u) =
      l.l0 / 3 * (re u u + re v v + re w w) ^ 2 +
      l.l3 / 6 * ((re u u - re v v) ^ 2 + (re v v - re w w) ^ 2 + (re w w - re u u) ^ 2) := by
    ring
  have hdiag_nn : 0 ≤ l.l0 / 3 * (re u u + re v v + re w w) ^ 2 +
      l.l3 / 6 * ((re u u - re v v) ^ 2 + (re v v - re w w) ^ 2 + (re w w - re u u) ^ 2) := by
    positivity
  unfold potential
  dsimp only
  linarith only [hdiag, hdiag_nn, ep (re u v) (im u v), ep (re v w) (im v w), ep (re w u) (im w u)]

/-! ## 2. Strict positivities (`P05-L1`) and maximum-term auto-activation (`P05-L2`) -/

private lemma S1_strict_pos (l : Couplings) (hS1 : S1 l) :
    0 < high l ∧ 0 < discriminant l ∧ 0 < l.l1 ∧ 0 < l.l2 ∧ 0 < Tplus l ∧ 0 < Tminus l := by
  rcases hS1 with ⟨_, hs⟩
  have hhigh : 0 < high l := lt_of_lt_of_le hs (low_le_high l)
  have hdisc : 0 < discriminant l := by
    rw [← low_mul_high l]
    positivity
  have hrad_nn : 0 ≤ radius l := radius_nonneg l
  have hrad_sq : (radius l) ^ 2 = (l.l1 - l.l2) ^ 2 + l.l4 ^ 2 := radius_sq l
  have hdiff1 : l.l1 - l.l2 ≤ radius l := by nlinarith [sq_nonneg l.l4]
  have hdiff2 : l.l2 - l.l1 ≤ radius l := by nlinarith [sq_nonneg l.l4]
  unfold low at hs
  have hl1 : 0 < l.l1 := by linarith
  have hl2 : 0 < l.l2 := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hTp_id : 4 * l.l1 * Tplus l = (2 * Real.sqrt 3 * l.l1 + l.l4) ^ 2 + discriminant l := by
    unfold Tplus discriminant
    linear_combination -4 * l.l1 ^ 2 * hsq3
  have hTm_id : 4 * l.l1 * Tminus l = (2 * Real.sqrt 3 * l.l1 - l.l4) ^ 2 + discriminant l := by
    unfold Tminus discriminant
    linear_combination -4 * l.l1 ^ 2 * hsq3
  have hTp : 0 < Tplus l := by
    have hpos : 0 < 4 * l.l1 * Tplus l := by
      rw [hTp_id]; nlinarith [sq_nonneg (2 * Real.sqrt 3 * l.l1 + l.l4)]
    nlinarith
  have hTm : 0 < Tminus l := by
    have hpos : 0 < 4 * l.l1 * Tminus l := by
      rw [hTm_id]; nlinarith [sq_nonneg (2 * Real.sqrt 3 * l.l1 - l.l4)]
    nlinarith
  exact ⟨hhigh, hdisc, hl1, hl2, hTp, hTm⟩

private noncomputable def xmaxOf (l : Couplings) : ℝ :=
  max (4 * l.l2) (max (Tminus l) (Tplus l))

private lemma abs_sub_lt_three_mul {a b M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haM : a ≤ M) (hbM : b ≤ M) :
    |a - b| < 3 * M :=
  abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Maximum-term auto-activation (`P05-L2`): the largest of `(4 Λ₂, T₋, T₊)` strictly activates
its corresponding conditional inequality in `(44)–(46)`, giving `Λ₀ + Δ / (4 X_max) ≥ 0`. -/
private lemma xmax_auto_activate (l : Couplings) (hC : C l) (hS1 : S1 l) :
    0 < xmaxOf l ∧ 0 ≤ l.l0 + discriminant l / (4 * xmaxOf l) := by
  obtain ⟨_, _, _, hl2, hTp, hTm⟩ := S1_strict_pos l hS1
  set X0 := 4 * l.l2
  set Xm := Tminus l
  set Xp := Tplus l
  have hX0 : 0 < X0 := by dsimp [X0]; linarith
  have hxmax_pos : 0 < xmaxOf l := lt_of_lt_of_le hX0 (le_max_left _ _)
  refine ⟨hxmax_pos, ?_⟩
  by_cases h0m : max Xm Xp ≤ X0
  · have hmax_eq : xmaxOf l = X0 := max_eq_left h0m
    have hXm_le : Xm ≤ X0 := le_trans (le_max_left _ _) h0m
    have hXp_le : Xp ≤ X0 := le_trans (le_max_right _ _) h0m
    have habs : |Xp - Xm| < 3 * X0 := abs_sub_lt_three_mul hTp hTm hXp_le hXm_le
    have hdiff : Xp - Xm = 2 * Real.sqrt 3 * l.l4 := by
      dsimp [Xp, Xm]; unfold Tplus Tminus; ring
    have hact44 : |l.l4| < 2 * Real.sqrt 3 * l.l2 := by
      rw [hdiff] at habs
      have hs3p : 0 < 2 * Real.sqrt 3 := by positivity
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [abs_mul, abs_of_pos hs3p] at habs
      have h12 : 3 * X0 = 2 * Real.sqrt 3 * (2 * Real.sqrt 3 * l.l2) := by
        dsimp [X0]; linear_combination -4 * l.l2 * hsq3
      rw [h12] at habs
      exact lt_of_mul_lt_mul_left habs (le_of_lt hs3p)
    have h44 := hC.h44 hact44
    rw [hmax_eq]
    dsimp [X0]
    have h16 : 4 * (4 * l.l2) = 16 * l.l2 := by ring
    rw [h16]
    exact h44
  · have h0lt : X0 < max Xm Xp := not_le.mp h0m
    by_cases hpm : Xp ≤ Xm
    · have hmax_eq : xmaxOf l = Xm := by
        unfold xmaxOf; rw [max_eq_right (le_of_lt h0lt), max_eq_left hpm]
      have hX0_le : X0 ≤ Xm := by rw [max_eq_left hpm] at h0lt; exact le_of_lt h0lt
      have habs : |X0 - Xp| < 3 * Xm := abs_sub_lt_three_mul hX0 hTp hX0_le hpm
      have hdiff : X0 - Xp = 3 * (l.l2 - l.l1) - Real.sqrt 3 * l.l4 := by
        dsimp [X0, Xp]; unfold Tplus; ring
      rw [hdiff] at habs
      have h45 := hC.h45 habs
      rw [hmax_eq]; exact h45
    · have hmlt : Xm < Xp := not_le.mp hpm
      have hmax_eq : xmaxOf l = Xp := by
        unfold xmaxOf; rw [max_eq_right (le_of_lt h0lt), max_eq_right (le_of_lt hmlt)]
      have hX0_le : X0 ≤ Xp := by rw [max_eq_right (le_of_lt hmlt)] at h0lt; exact le_of_lt h0lt
      have habs : |X0 - Xm| < 3 * Xp := abs_sub_lt_three_mul hX0 hTm hX0_le (le_of_lt hmlt)
      have hdiff : X0 - Xm = 3 * (l.l2 - l.l1) + Real.sqrt 3 * l.l4 := by
        dsimp [X0, Xm]; unfold Tminus; ring
      rw [hdiff] at habs
      have h46 := hC.h46 habs
      rw [hmax_eq]; exact h46

/-! ## 3. Explicit dual couplings `Λ'` satisfying `(43a)–(43d)` (`P05-L3`) -/

private noncomputable def dualCouplings (l : Couplings) : Couplings :=
  let Δ := discriminant l
  ⟨-1 / (2 * l.l0), -8 * l.l2 / Δ, -8 * l.l1 / Δ, -2 / l.l3, 8 * l.l4 / Δ⟩

private lemma dual_cond43ad (l : Couplings) (hC : C l) (hS1 : S1 l) (hl0 : l.l0 < 0) :
    cond43a (dualCouplings l) ∧ cond43b (dualCouplings l) ∧
    cond43c (dualCouplings l) ∧ cond43d (dualCouplings l) := by
  obtain ⟨h3, hs⟩ := hS1
  obtain ⟨hhigh, hdisc, hl1, hl2, hTp, hTm⟩ := S1_strict_pos l ⟨h3, hs⟩
  obtain ⟨hxmax_pos, hxmax_ineq⟩ := xmax_auto_activate l hC ⟨h3, hs⟩
  have hΔne : discriminant l ≠ 0 := ne_of_gt hdisc
  have hl0ne : l.l0 ≠ 0 := ne_of_lt hl0
  have hl3ne : l.l3 ≠ 0 := ne_of_gt h3
  have hsne : low l ≠ 0 := ne_of_gt hs
  -- Key master bound from P05-L2: `2 * xmaxOf l / Δ ≤ -1 / (2 * l.l0)`
  have hmaster : 2 * xmaxOf l / discriminant l ≤ -1 / (2 * l.l0) := by
    have h1 : 0 ≤ l.l0 * (4 * xmaxOf l) + discriminant l := by
      have hden : 0 < 4 * xmaxOf l := by linarith
      have := (le_div_iff₀ hden).mp (by linarith : -l.l0 ≤ discriminant l / (4 * xmaxOf l))
      linarith
    have hdiff : -1 / (2 * l.l0) - 2 * xmaxOf l / discriminant l =
        (discriminant l + l.l0 * (4 * xmaxOf l)) / ((-2 * l.l0) * discriminant l) := by
      field_simp [hl0ne, hΔne]; ring
    have hden_pos : 0 < (-2 * l.l0) * discriminant l := mul_pos (by linarith) hdisc
    have hnn : 0 ≤ -1 / (2 * l.l0) - 2 * xmaxOf l / discriminant l := by
      rw [hdiff]; exact div_nonneg (by linarith) (le_of_lt hden_pos)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- cond43a
    unfold cond43a dualCouplings
    dsimp only
    have h43e : 0 ≤ l.l0 + l.l3 / 4 := hC.h43e
    have heq : -1 / (2 * l.l0) + -2 / l.l3 = (l.l3 + 4 * l.l0) / (-2 * l.l0 * l.l3) := by
      field_simp [hl0ne, hl3ne]; ring
    rw [heq]
    exact div_nonneg (by linarith) (by nlinarith)
  · -- cond43b
    unfold cond43b dualCouplings
    dsimp only
    have hle : 4 * l.l2 ≤ xmaxOf l := le_max_left _ _
    have hstep : 8 * l.l2 / discriminant l ≤ 2 * xmaxOf l / discriminant l := by
      rw [div_le_div_iff_of_pos_right hdisc]; linarith
    have hneg : -8 * l.l2 / discriminant l = -(8 * l.l2 / discriminant l) := by ring
    linarith
  · -- cond43c
    unfold cond43c dualCouplings
    dsimp only
    have habs_div : |8 * l.l4 / discriminant l| = 8 * |l.l4| / discriminant l := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hdisc]
    rw [habs_div]
    have hcomb : 3 * l.l1 + l.l2 + Real.sqrt 3 * |l.l4| ≤ xmaxOf l := by
      rcases le_total 0 l.l4 with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      · rw [abs_of_nonpos hneg]
        have heq : 3 * l.l1 + l.l2 + Real.sqrt 3 * -l.l4 = Tminus l := by unfold Tminus; ring
        rw [heq]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hrew : (-8 * l.l2 / discriminant l + 3 * (-8 * l.l1 / discriminant l)
        - Real.sqrt 3 * (8 * |l.l4| / discriminant l)) / 4 =
        -(2 * (3 * l.l1 + l.l2 + Real.sqrt 3 * |l.l4|) / discriminant l) := by
      field_simp [hΔne]; ring
    rw [hrew]
    have hstep : 2 * (3 * l.l1 + l.l2 + Real.sqrt 3 * |l.l4|) / discriminant l ≤
        2 * xmaxOf l / discriminant l := by
      rw [div_le_div_iff_of_pos_right hdisc]; linarith
    linarith
  · -- cond43d
    unfold cond43d
    have hrad_dual : radius (dualCouplings l) = 8 * radius l / discriminant l := by
      change Real.sqrt ((-8 * l.l2 / discriminant l - -8 * l.l1 / discriminant l) ^ 2 +
          (8 * l.l4 / discriminant l) ^ 2) = 8 * radius l / discriminant l
      have hsq : (-8 * l.l2 / discriminant l - -8 * l.l1 / discriminant l) ^ 2 +
          (8 * l.l4 / discriminant l) ^ 2 = (8 * radius l / discriminant l) ^ 2 := by
        have hrs := radius_sq l
        have h1 : (-8 * l.l2 / discriminant l - -8 * l.l1 / discriminant l) ^ 2 +
            (8 * l.l4 / discriminant l) ^ 2 =
            64 * ((l.l1 - l.l2) ^ 2 + l.l4 ^ 2) / (discriminant l) ^ 2 := by
          field_simp [hΔne]; ring
        rw [h1, ← hrs]
        field_simp [hΔne]; ring
      rw [hsq, Real.sqrt_sq (div_nonneg (by linarith [radius_nonneg l]) (le_of_lt hdisc))]
    rw [hrad_dual]
    have hlm : (-8 * l.l2 / discriminant l + -8 * l.l1 / discriminant l -
        8 * radius l / discriminant l) = -4 / low l := by
      have hmul := low_mul_high l
      have hhigh_ne : high l ≠ 0 := ne_of_gt hhigh
      have hsum : l.l1 + l.l2 + radius l = 2 * high l := by unfold high; ring
      have h1 : -8 * l.l2 / discriminant l + -8 * l.l1 / discriminant l -
          8 * radius l / discriminant l = -8 * (l.l1 + l.l2 + radius l) / discriminant l := by
        field_simp [hΔne]; ring
      rw [h1, hsum, ← hmul]
      field_simp [hsne, hhigh_ne]; ring
    change 0 ≤ -1 / (2 * l.l0) + (-2 / l.l3) / 4 +
      3 * (-8 * l.l2 / discriminant l + -8 * l.l1 / discriminant l -
        8 * radius l / discriminant l) / 8
    rw [hlm]
    have hact47 : max 0 (2 * l.l0) < l.l3 := max_lt h3 (by linarith)
    have h47 := le_max_iff.mp (hC.h47 hact47)
    have hright : radius l ≤ l.l1 + l.l2 + 6 * l.l0 * l.l3 / (l.l0 + l.l3) := by
      rcases h47 with hleft | hok
      · exfalso; linarith [radius_nonneg l]
      · exact hok
    have hden47 : 0 < l.l0 + l.l3 := cond47_den_pos l hC.h43e hact47
    have hs_bound : -2 * low l ≤ 6 * l.l0 * l.l3 / (l.l0 + l.l3) := by
      unfold low; linarith
    have hnum_nn : 0 ≤ 6 * l.l0 * l.l3 + 2 * low l * (l.l0 + l.l3) := by
      have := (le_div_iff₀ hden47).mp hs_bound
      linarith
    have hfrac : -1 / (2 * l.l0) + -2 / l.l3 / 4 + 3 * (-4 / low l) / 8 =
        (6 * l.l0 * l.l3 + 2 * low l * (l.l0 + l.l3)) / (-4 * l.l0 * l.l3 * low l) := by
      field_simp [hl0ne, hl3ne, hsne]; ring
    rw [hfrac]
    exact div_nonneg hnum_nn (by nlinarith [mul_pos h3 hs])

/-! ## 4. Inverse-metric positivity and upper bound `0 < D(n) ≤ -1 / (6 Λ₀)` (`P05-L4`) -/

private noncomputable def invMetric (l : Couplings)
    (n1r n1i n2r n2i n3r n3i : ℝ) : ℝ :=
  let p1 := n1r ^ 2 + n1i ^ 2
  let p2 := n2r ^ 2 + n2i ^ 2
  let p3 := n3r ^ 2 + n3i ^ 2
  let u12 := n1r * n2r + n1i * n2i; let v12 := n1i * n2r - n1r * n2i
  let u23 := n2r * n3r + n2i * n3i; let v23 := n2i * n3r - n2r * n3i
  let u31 := n3r * n1r + n3i * n1i; let v31 := n3i * n1r - n3r * n1i
  ((p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2) / l.l3
  + 8 / discriminant l *
      ((l.l2 * u12 ^ 2 - l.l4 * u12 * v12 + l.l1 * v12 ^ 2)
     + (l.l2 * u23 ^ 2 - l.l4 * u23 * v23 + l.l1 * v23 ^ 2)
     + (l.l2 * u31 ^ 2 - l.l4 * u31 * v31 + l.l1 * v31 ^ 2))

private lemma invMetric_pos (l : Couplings) (hS1 : S1 l)
    {n1r n1i n2r n2i n3r n3i : ℝ}
    (hunit : n1r ^ 2 + n1i ^ 2 + n2r ^ 2 + n2i ^ 2 + n3r ^ 2 + n3i ^ 2 = 1) :
    0 < invMetric l n1r n1i n2r n2i n3r n3i := by
  obtain ⟨h3, hs⟩ := hS1
  obtain ⟨_, hdisc, _, _, _, _⟩ := S1_strict_pos l ⟨h3, hs⟩
  set p1 := n1r ^ 2 + n1i ^ 2
  set p2 := n2r ^ 2 + n2i ^ 2
  set p3 := n3r ^ 2 + n3i ^ 2
  set u12 := n1r * n2r + n1i * n2i; set v12 := n1i * n2r - n1r * n2i
  set u23 := n2r * n3r + n2i * n3i; set v23 := n2i * n3r - n2r * n3i
  set u31 := n3r * n1r + n3i * n1i; set v31 := n3i * n1r - n3r * n1i
  have hedge : ∀ u v : ℝ, low l * (u ^ 2 + v ^ 2) ≤ l.l2 * u ^ 2 - l.l4 * u * v + l.l1 * v ^ 2 := by
    intro u v
    have h := edge_lower l (-v) u
    unfold edge at h
    linarith
  have h12 : low l * (p1 * p2) ≤ l.l2 * u12 ^ 2 - l.l4 * u12 * v12 + l.l1 * v12 ^ 2 := by
    have hsq : u12 ^ 2 + v12 ^ 2 = p1 * p2 := by dsimp [u12, v12, p1, p2]; ring
    rw [← hsq]; exact hedge u12 v12
  have h23 : low l * (p2 * p3) ≤ l.l2 * u23 ^ 2 - l.l4 * u23 * v23 + l.l1 * v23 ^ 2 := by
    have hsq : u23 ^ 2 + v23 ^ 2 = p2 * p3 := by dsimp [u23, v23, p2, p3]; ring
    rw [← hsq]; exact hedge u23 v23
  have h31 : low l * (p3 * p1) ≤ l.l2 * u31 ^ 2 - l.l4 * u31 * v31 + l.l1 * v31 ^ 2 := by
    have hsq : u31 ^ 2 + v31 ^ 2 = p3 * p1 := by dsimp [u31, v31, p3, p1]; ring
    rw [← hsq]; exact hedge u31 v31
  set c := min (1 / l.l3) (4 * low l / discriminant l)
  have hc_pos : 0 < c := lt_min (div_pos one_pos h3) (div_pos (by linarith) hdisc)
  have hc1 : c ≤ 1 / l.l3 := min_le_left _ _
  have hc2 : c ≤ 4 * low l / discriminant l := min_le_right _ _
  have hdiag_nn : 0 ≤ (p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2 := by positivity
  have hoff_nn : 0 ≤ p1 * p2 + p2 * p3 + p3 * p1 := by dsimp [p1, p2, p3]; positivity
  have hterm1 : c * ((p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2) ≤
      ((p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2) / l.l3 := by
    have hrew : ((p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2) / l.l3 =
        (1 / l.l3) * ((p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hc1 hdiag_nn
  have hterm2 : 2 * c * (p1 * p2 + p2 * p3 + p3 * p1) ≤
      8 / discriminant l *
        ((l.l2 * u12 ^ 2 - l.l4 * u12 * v12 + l.l1 * v12 ^ 2)
       + (l.l2 * u23 ^ 2 - l.l4 * u23 * v23 + l.l1 * v23 ^ 2)
       + (l.l2 * u31 ^ 2 - l.l4 * u31 * v31 + l.l1 * v31 ^ 2)) := by
    have h8 : 0 ≤ 8 / discriminant l := div_nonneg (by norm_num) (le_of_lt hdisc)
    have hsum_e : low l * (p1 * p2 + p2 * p3 + p3 * p1) ≤
        (l.l2 * u12 ^ 2 - l.l4 * u12 * v12 + l.l1 * v12 ^ 2)
      + (l.l2 * u23 ^ 2 - l.l4 * u23 * v23 + l.l1 * v23 ^ 2)
      + (l.l2 * u31 ^ 2 - l.l4 * u31 * v31 + l.l1 * v31 ^ 2) := by linarith
    have hmul1 : 8 / discriminant l * (low l * (p1 * p2 + p2 * p3 + p3 * p1)) ≤
        8 / discriminant l *
          ((l.l2 * u12 ^ 2 - l.l4 * u12 * v12 + l.l1 * v12 ^ 2)
         + (l.l2 * u23 ^ 2 - l.l4 * u23 * v23 + l.l1 * v23 ^ 2)
         + (l.l2 * u31 ^ 2 - l.l4 * u31 * v31 + l.l1 * v31 ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_e h8
    have hmul2 : 2 * c * (p1 * p2 + p2 * p3 + p3 * p1) ≤
        8 / discriminant l * (low l * (p1 * p2 + p2 * p3 + p3 * p1)) := by
      have heq : 8 / discriminant l * (low l * (p1 * p2 + p2 * p3 + p3 * p1)) =
          2 * (4 * low l / discriminant l) * (p1 * p2 + p2 * p3 + p3 * p1) := by ring
      rw [heq]
      nlinarith
    linarith
  have hsum23 : ((p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2)
      + 2 * (p1 * p2 + p2 * p3 + p3 * p1) = 2 / 3 := by
    have hp : p1 + p2 + p3 = 1 := by dsimp [p1, p2, p3]; linarith
    linear_combination (p1 + p2 + p3 + 1 / 3) * hp
  have hcomb : c * (2 / 3) ≤ invMetric l n1r n1i n2r n2i n3r n3i := by
    unfold invMetric
    dsimp only
    calc c * (2 / 3)
        = c * ((p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2) +
          2 * c * (p1 * p2 + p2 * p3 + p3 * p1) := by linear_combination -c * hsum23
      _ ≤ _ := by linarith
  linarith

private lemma invMetric_le_bound (l : Couplings) (hC : C l) (hS1 : S1 l) (hl0 : l.l0 < 0)
    {n1r n1i n2r n2i n3r n3i : ℝ}
    (hunit : n1r ^ 2 + n1i ^ 2 + n2r ^ 2 + n2i ^ 2 + n3r ^ 2 + n3i ^ 2 = 1) :
    invMetric l n1r n1i n2r n2i n3r n3i ≤ -1 / (6 * l.l0) := by
  obtain ⟨h43a, h43b, h43c, h43d⟩ := dual_cond43ad l hC hS1 hl0
  have hneut := neutral_sufficient_of_43ad (dualCouplings l) h43a h43b h43c h43d
  let φ1 : Doublet := ⟨n1r, -n1i, 0, 0⟩
  let φ2 : Doublet := ⟨n2r, -n2i, 0, 0⟩
  let φ3 : Doublet := ⟨n3r, -n3i, 0, 0⟩
  have hpos : 0 ≤ potential (dualCouplings l) φ1 φ2 φ3 :=
    hneut φ1 φ2 φ3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hl0ne : l.l0 ≠ 0 := ne_of_lt hl0
  have hl3ne : l.l3 ≠ 0 := ne_of_gt hS1.1
  have hΔne : discriminant l ≠ 0 := ne_of_gt (S1_strict_pos l hS1).2.1
  have hid : potential (dualCouplings l) φ1 φ2 φ3 =
      -1 / (6 * l.l0) - invMetric l n1r n1i n2r n2i n3r n3i := by
    set p1 := n1r ^ 2 + n1i ^ 2
    set p2 := n2r ^ 2 + n2i ^ 2
    set p3 := n3r ^ 2 + n3i ^ 2
    have hpsum : p1 + p2 + p3 = 1 := by dsimp [p1, p2, p3]; linarith
    have hdiag_id :
        (-1 / (2 * l.l0) + -2 / l.l3) / 3 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) +
        (2 * (-1 / (2 * l.l0)) - -2 / l.l3) / 3 * (p1 * p2 + p2 * p3 + p3 * p1) =
        -1 / (6 * l.l0) - ((p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2) / l.l3 := by
      have hsq1 : (p1 + p2 + p3) ^ 2 = 1 := by rw [hpsum]; norm_num
      have hsq2 : (p1 - 1 / 3) ^ 2 + (p2 - 1 / 3) ^ 2 + (p3 - 1 / 3) ^ 2 =
          (2 / 3) * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) - (2 / 3) * (p1 * p2 + p2 * p3 + p3 * p1) := by
        linear_combination (p1 + p2 + p3 - 1) / 3 * hpsum
      rw [hsq2]
      have h1 : (-1 / (2 * l.l0) + -2 / l.l3) / 3 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) +
          (2 * (-1 / (2 * l.l0)) - -2 / l.l3) / 3 * (p1 * p2 + p2 * p3 + p3 * p1) =
          (-1 / (6 * l.l0)) * (p1 + p2 + p3) ^ 2 -
          ((2 / 3) * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) - (2 / 3) * (p1 * p2 + p2 * p3 + p3 * p1)) / l.l3 := by
        field_simp [hl0ne, hl3ne]; ring
      rw [h1, hsq1]; ring
    have hedge_id : ∀ u v : ℝ,
        edge (dualCouplings l) u v =
          -(8 / discriminant l * (l.l2 * u ^ 2 - l.l4 * u * v + l.l1 * v ^ 2)) := by
      intro u v; unfold edge dualCouplings; dsimp only; field_simp [hΔne]; ring
    have hre1 : re φ1 φ1 = p1 := by dsimp [φ1, p1]; unfold re; ring
    have hre2 : re φ2 φ2 = p2 := by dsimp [φ2, p2]; unfold re; ring
    have hre3 : re φ3 φ3 = p3 := by dsimp [φ3, p3]; unfold re; ring
    have h12r : re φ1 φ2 = n1r * n2r + n1i * n2i := by dsimp [φ1, φ2]; unfold re; ring
    have h12i : im φ1 φ2 = n1i * n2r - n1r * n2i := by dsimp [φ1, φ2]; unfold im; ring
    have h23r : re φ2 φ3 = n2r * n3r + n2i * n3i := by dsimp [φ2, φ3]; unfold re; ring
    have h23i : im φ2 φ3 = n2i * n3r - n2r * n3i := by dsimp [φ2, φ3]; unfold im; ring
    have h31r : re φ3 φ1 = n3r * n1r + n3i * n1i := by dsimp [φ3, φ1]; unfold re; ring
    have h31i : im φ3 φ1 = n3i * n1r - n3r * n1i := by dsimp [φ3, φ1]; unfold im; ring
    unfold potential invMetric
    dsimp only
    rw [hre1, hre2, hre3, h12r, h12i, h23r, h23i, h31r, h31i, hedge_id, hedge_id, hedge_id]
    have hdl0 : (dualCouplings l).l0 = -1 / (2 * l.l0) := rfl
    have hdl3 : (dualCouplings l).l3 = -2 / l.l3 := rfl
    rw [hdl0, hdl3, hdiag_id]
    dsimp only [p1, p2, p3]
    ring
  linarith

/-! ## 5. Elementary `2 × 3` explicit unit kernel vector (`P05-L5`) -/

private def detR2 (x y : Doublet) : ℝ :=
  x.a * y.c - x.b * y.d - x.c * y.a + x.d * y.b

private def detI2 (x y : Doublet) : ℝ :=
  x.a * y.d + x.b * y.c - x.c * y.b - x.d * y.a

/-- Normalize a nonzero kernel vector of `F = [u, v, w]` to unit norm with `n† G n = 0`. -/
private lemma normalize_kernel_vector (u v w : Doublet)
    (x1 y1 x2 y2 x3 y3 : ℝ)
    (hnorm : 0 < x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2 + x3 ^ 2 + y3 ^ 2)
    (h1 : u.a * x1 - u.b * y1 + v.a * x2 - v.b * y2 + w.a * x3 - w.b * y3 = 0)
    (h2 : u.a * y1 + u.b * x1 + v.a * y2 + v.b * x2 + w.a * y3 + w.b * x3 = 0)
    (h3 : u.c * x1 - u.d * y1 + v.c * x2 - v.d * y2 + w.c * x3 - w.d * y3 = 0)
    (h4 : u.c * y1 + u.d * x1 + v.c * y2 + v.d * x2 + w.c * y3 + w.d * x3 = 0) :
    ∃ n1r n1i n2r n2i n3r n3i : ℝ,
      n1r ^ 2 + n1i ^ 2 + n2r ^ 2 + n2i ^ 2 + n3r ^ 2 + n3i ^ 2 = 1 ∧
      re u u * (n1r ^ 2 + n1i ^ 2) + re v v * (n2r ^ 2 + n2i ^ 2) + re w w * (n3r ^ 2 + n3i ^ 2)
      + 2 * (re u v * (n1r * n2r + n1i * n2i) + im u v * (n1i * n2r - n1r * n2i))
      + 2 * (re v w * (n2r * n3r + n2i * n3i) + im v w * (n2i * n3r - n2r * n3i))
      + 2 * (re w u * (n3r * n1r + n3i * n1i) + im w u * (n3i * n1r - n3r * n1i)) = 0 := by
  set S := Real.sqrt (x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2 + x3 ^ 2 + y3 ^ 2)
  have hSpos : 0 < S := Real.sqrt_pos.mpr hnorm
  have hSne : S ≠ 0 := ne_of_gt hSpos
  have hSsq : S ^ 2 = x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2 + x3 ^ 2 + y3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hnorm)
  refine ⟨x1 / S, y1 / S, x2 / S, y2 / S, x3 / S, y3 / S, ?_, ?_⟩
  · field_simp [hSne]
    linear_combination -hSsq
  · have hquad :
        re u u * (x1 ^ 2 + y1 ^ 2) + re v v * (x2 ^ 2 + y2 ^ 2) + re w w * (x3 ^ 2 + y3 ^ 2)
        + 2 * (re u v * (x1 * x2 + y1 * y2) + im u v * (y1 * x2 - x1 * y2))
        + 2 * (re v w * (x2 * x3 + y2 * y3) + im v w * (y2 * x3 - x2 * y3))
        + 2 * (re w u * (x3 * x1 + y3 * y1) + im w u * (y3 * x1 - x3 * y1)) = 0 := by
      have hid :
          re u u * (x1 ^ 2 + y1 ^ 2) + re v v * (x2 ^ 2 + y2 ^ 2) + re w w * (x3 ^ 2 + y3 ^ 2)
          + 2 * (re u v * (x1 * x2 + y1 * y2) + im u v * (y1 * x2 - x1 * y2))
          + 2 * (re v w * (x2 * x3 + y2 * y3) + im v w * (y2 * x3 - x2 * y3))
          + 2 * (re w u * (x3 * x1 + y3 * y1) + im w u * (y3 * x1 - x3 * y1)) =
          (u.a * x1 - u.b * y1 + v.a * x2 - v.b * y2 + w.a * x3 - w.b * y3) ^ 2
          + (u.a * y1 + u.b * x1 + v.a * y2 + v.b * x2 + w.a * y3 + w.b * x3) ^ 2
          + (u.c * x1 - u.d * y1 + v.c * x2 - v.d * y2 + w.c * x3 - w.d * y3) ^ 2
          + (u.c * y1 + u.d * x1 + v.c * y2 + v.d * x2 + w.c * y3 + w.d * x3) ^ 2 := by
        unfold re im; ring
      rw [hid, h1, h2, h3, h4]; ring
    field_simp [hSne]
    linear_combination hquad

/-- Elementary `2 × 3` unit kernel vector existence (`P05-L5`), zero spectral theorem. -/
private lemma exists_unit_kernel (u v w : Doublet) (hN : 0 < gramTrace u v w) :
    ∃ n1r n1i n2r n2i n3r n3i : ℝ,
      n1r ^ 2 + n1i ^ 2 + n2r ^ 2 + n2i ^ 2 + n3r ^ 2 + n3i ^ 2 = 1 ∧
      re u u * (n1r ^ 2 + n1i ^ 2) + re v v * (n2r ^ 2 + n2i ^ 2) + re w w * (n3r ^ 2 + n3i ^ 2)
      + 2 * (re u v * (n1r * n2r + n1i * n2i) + im u v * (n1i * n2r - n1r * n2i))
      + 2 * (re v w * (n2r * n3r + n2i * n3i) + im v w * (n2i * n3r - n2r * n3i))
      + 2 * (re w u * (n3r * n1r + n3i * n1i) + im w u * (n3i * n1r - n3r * n1i)) = 0 := by
  set c1r := detR2 v w; set c1i := detI2 v w
  set c2r := detR2 w u; set c2i := detI2 w u
  set c3r := detR2 u v; set c3i := detI2 u v
  by_cases hpos : 0 < c1r ^ 2 + c1i ^ 2 + c2r ^ 2 + c2i ^ 2 + c3r ^ 2 + c3i ^ 2
  · exact normalize_kernel_vector u v w c1r c1i c2r c2i c3r c3i hpos
      (by dsimp [c1r, c1i, c2r, c2i, c3r, c3i]; unfold detR2 detI2; ring)
      (by dsimp [c1r, c1i, c2r, c2i, c3r, c3i]; unfold detR2 detI2; ring)
      (by dsimp [c1r, c1i, c2r, c2i, c3r, c3i]; unfold detR2 detI2; ring)
      (by dsimp [c1r, c1i, c2r, c2i, c3r, c3i]; unfold detR2 detI2; ring)
  · have hzero : c1r ^ 2 + c1i ^ 2 + c2r ^ 2 + c2i ^ 2 + c3r ^ 2 + c3i ^ 2 = 0 :=
      le_antisymm (not_lt.mp hpos) (by positivity)
    have hc1r : c1r = 0 := by nlinarith [sq_nonneg c1r, sq_nonneg c1i, sq_nonneg c2r, sq_nonneg c2i, sq_nonneg c3r, sq_nonneg c3i]
    have hc1i : c1i = 0 := by nlinarith [sq_nonneg c1r, sq_nonneg c1i, sq_nonneg c2r, sq_nonneg c2i, sq_nonneg c3r, sq_nonneg c3i]
    have hc2r : c2r = 0 := by nlinarith [sq_nonneg c1r, sq_nonneg c1i, sq_nonneg c2r, sq_nonneg c2i, sq_nonneg c3r, sq_nonneg c3i]
    have hc2i : c2i = 0 := by nlinarith [sq_nonneg c1r, sq_nonneg c1i, sq_nonneg c2r, sq_nonneg c2i, sq_nonneg c3r, sq_nonneg c3i]
    have hc3r : c3r = 0 := by nlinarith [sq_nonneg c1r, sq_nonneg c1i, sq_nonneg c2r, sq_nonneg c2i, sq_nonneg c3r, sq_nonneg c3i]
    have hc3i : c3i = 0 := by nlinarith [sq_nonneg c1r, sq_nonneg c1i, sq_nonneg c2r, sq_nonneg c2i, sq_nonneg c3r, sq_nonneg c3i]
    by_cases hu : 0 < re u u
    · exact normalize_kernel_vector u v w (-re u v) (-im u v) (re u u) 0 0 0
        (by nlinarith [sq_nonneg (re u v), sq_nonneg (im u v), sq_nonneg (re u u)])
        (by unfold re im; dsimp [c3r, c3i] at hc3r hc3i; unfold detR2 at hc3r; unfold detI2 at hc3i; linear_combination -u.c * hc3r - u.d * hc3i)
        (by unfold re im; dsimp [c3r, c3i] at hc3r hc3i; unfold detR2 at hc3r; unfold detI2 at hc3i; linear_combination u.d * hc3r - u.c * hc3i)
        (by unfold re im; dsimp [c3r, c3i] at hc3r hc3i; unfold detR2 at hc3r; unfold detI2 at hc3i; linear_combination u.a * hc3r + u.b * hc3i)
        (by unfold re im; dsimp [c3r, c3i] at hc3r hc3i; unfold detR2 at hc3r; unfold detI2 at hc3i; linear_combination -u.b * hc3r + u.a * hc3i)
    · by_cases hv : 0 < re v v
      · exact normalize_kernel_vector u v w 0 0 (-re v w) (-im v w) (re v v) 0
          (by nlinarith [sq_nonneg (re v w), sq_nonneg (im v w), sq_nonneg (re v v)])
          (by unfold re im; dsimp [c1r, c1i] at hc1r hc1i; unfold detR2 at hc1r; unfold detI2 at hc1i; linear_combination -v.c * hc1r - v.d * hc1i)
          (by unfold re im; dsimp [c1r, c1i] at hc1r hc1i; unfold detR2 at hc1r; unfold detI2 at hc1i; linear_combination v.d * hc1r - v.c * hc1i)
          (by unfold re im; dsimp [c1r, c1i] at hc1r hc1i; unfold detR2 at hc1r; unfold detI2 at hc1i; linear_combination v.a * hc1r + v.b * hc1i)
          (by unfold re im; dsimp [c1r, c1i] at hc1r hc1i; unfold detR2 at hc1r; unfold detI2 at hc1i; linear_combination -v.b * hc1r + v.a * hc1i)
      · have hw : 0 < re w w := by unfold gramTrace at hN; linarith [re_self_nonneg u, re_self_nonneg v]
        exact normalize_kernel_vector u v w (re w w) 0 0 0 (-re w u) (-im w u)
          (by nlinarith [sq_nonneg (re w u), sq_nonneg (im w u), sq_nonneg (re w w)])
          (by unfold re im; dsimp [c2r, c2i] at hc2r hc2i; unfold detR2 at hc2r; unfold detI2 at hc2i; linear_combination -w.c * hc2r - w.d * hc2i)
          (by unfold re im; dsimp [c2r, c2i] at hc2r hc2i; unfold detR2 at hc2r; unfold detI2 at hc2i; linear_combination w.d * hc2r - w.c * hc2i)
          (by unfold re im; dsimp [c2r, c2i] at hc2r hc2i; unfold detR2 at hc2r; unfold detI2 at hc2i; linear_combination w.a * hc2r + w.b * hc2i)
          (by unfold re im; dsimp [c2r, c2i] at hc2r hc2i; unfold detR2 at hc2r; unfold detI2 at hc2i; linear_combination -w.b * hc2r + w.a * hc2i)

/-! ## 6. Weighted Cauchy–Schwarz and closure of `SectorGoal S1`, `SectorGoal S2` (`P05-L6`) -/

private lemma edge_weighted_cs_id (l : Couplings) (hΔ : discriminant l ≠ 0)
    (r s u v t : ℝ) :
    let ut := (4 * l.l2 * u - 2 * l.l4 * v) / discriminant l
    let vt := (-2 * l.l4 * u + 4 * l.l1 * v) / discriminant l
    2 * edge l (r + t * ut) (s + t * vt) =
      2 * edge l r s + 4 * t * (r * u + s * v)
      + t ^ 2 * (8 / discriminant l * (l.l2 * u ^ 2 - l.l4 * u * v + l.l1 * v ^ 2)) := by
  dsimp only
  unfold edge
  field_simp [hΔ]
  unfold discriminant
  ring

private lemma sector_S1_neg_l0 (l : Couplings) (hC : C l) (hS1 : S1 l) (hl0 : l.l0 < 0)
    (u v w : Doublet) : 0 ≤ potential l u v w := by
  set N := gramTrace u v w
  have hN_nn : 0 ≤ N := gramTrace_nonneg u v w
  by_cases hN0 : N = 0
  · have htr0 : re u u + re v v + re w w = 0 := hN0
    have hu0 : re u u = 0 := by linarith [re_self_nonneg u, re_self_nonneg v, re_self_nonneg w]
    have hv0 : re v v = 0 := by linarith [re_self_nonneg u, re_self_nonneg v, re_self_nonneg w]
    have hw0 : re w w = 0 := by linarith [re_self_nonneg u, re_self_nonneg v, re_self_nonneg w]
    have hz (x y : Doublet) (hx : re x x = 0) : re x y = 0 ∧ im x y = 0 := by
      have hcs := cauchy_schwarz_doublet x y
      rw [hx, zero_mul] at hcs
      exact ⟨by nlinarith [sq_nonneg (re x y), sq_nonneg (im x y)],
             by nlinarith [sq_nonneg (re x y), sq_nonneg (im x y)]⟩
    obtain ⟨h12r, h12i⟩ := hz u v hu0
    obtain ⟨h23r, h23i⟩ := hz v w hv0
    obtain ⟨h31r, h31i⟩ := hz w u hw0
    unfold potential edge
    rw [hu0, hv0, hw0, h12r, h12i, h23r, h23i, h31r, h31i]
    norm_num
  · have hNpos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
    obtain ⟨n1r, n1i, n2r, n2i, n3r, n3i, hunit, hker⟩ := exists_unit_kernel u v w hNpos
    obtain ⟨h3, hs⟩ := hS1
    obtain ⟨_, hdisc, _, _, _, _⟩ := S1_strict_pos l ⟨h3, hs⟩
    have hl3ne : l.l3 ≠ 0 := ne_of_gt h3
    have hΔne : discriminant l ≠ 0 := ne_of_gt hdisc
    set D := invMetric l n1r n1i n2r n2i n3r n3i
    have hDpos : 0 < D := invMetric_pos l ⟨h3, hs⟩ hunit
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have hDle : D ≤ -1 / (6 * l.l0) := invMetric_le_bound l hC ⟨h3, hs⟩ hl0 hunit
    set g1 := re u u / N; set g2 := re v v / N; set g3 := re w w / N
    set r12 := re u v / N; set s12 := im u v / N
    set r23 := re v w / N; set s23 := im v w / N
    set r31 := re w u / N; set s31 := im w u / N
    set x1 := g1 - 1 / 3; set x2 := g2 - 1 / 3; set x3 := g3 - 1 / 3
    set p1 := n1r ^ 2 + n1i ^ 2; set p2 := n2r ^ 2 + n2i ^ 2; set p3 := n3r ^ 2 + n3i ^ 2
    set q1 := p1 - 1 / 3; set q2 := p2 - 1 / 3; set q3 := p3 - 1 / 3
    set u12 := n1r * n2r + n1i * n2i; set v12 := n1i * n2r - n1r * n2i
    set u23 := n2r * n3r + n2i * n3i; set v23 := n2i * n3r - n2r * n3i
    set u31 := n3r * n1r + n3i * n1i; set v31 := n3i * n1r - n3r * n1i
    set QL := l.l3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) +
      2 * (edge l r12 s12 + edge l r23 s23 + edge l r31 s31)
    have hgsum : g1 + g2 + g3 = 1 := by
      dsimp [g1, g2, g3]
      rw [← add_div, ← add_div]
      exact div_self hN0
    have hpsum : p1 + p2 + p3 = 1 := by dsimp [p1, p2, p3]; linarith
    have hpot_id : potential l u v w = N ^ 2 * (l.l0 / 3 + QL / 2) := by
      dsimp [QL, x1, x2, x3, g1, g2, g3, r12, s12, r23, s23, r31, s31]
      unfold potential edge
      field_simp [hN0]
      dsimp [N, gramTrace]
      ring
    have hpair : x1 * q1 + x2 * q2 + x3 * q3 +
        2 * (r12 * u12 + s12 * v12 + r23 * u23 + s23 * v23 + r31 * u31 + s31 * v31) = -1 / 3 := by
      have hker_div : g1 * p1 + g2 * p2 + g3 * p3 +
          2 * (r12 * u12 + s12 * v12 + r23 * u23 + s23 * v23 + r31 * u31 + s31 * v31) = 0 := by
        dsimp [g1, g2, g3, r12, s12, r23, s23, r31, s31, p1, p2, p3, u12, v12, u23, v23, u31, v31]
        field_simp [hN0]
        linear_combination hker
      dsimp only [x1, x2, x3, q1, q2, q3]
      linear_combination hker_div - (1 / 3) * hgsum - (1 / 3) * hpsum
    set t := 1 / (3 * D)
    have hcs_nn : 0 ≤ QL - 1 / (9 * D) := by
      have hed_nn (r s : ℝ) : 0 ≤ edge l r s :=
        le_trans (mul_nonneg (le_of_lt hs) (by positivity)) (edge_lower l r s)
      have h12 := edge_weighted_cs_id l hΔne r12 s12 u12 v12 t
      have h23 := edge_weighted_cs_id l hΔne r23 s23 u23 v23 t
      have h31 := edge_weighted_cs_id l hΔne r31 s31 u31 v31 t
      have hd1 : l.l3 * (x1 + t / l.l3 * q1) ^ 2 = l.l3 * x1 ^ 2 + 2 * t * (x1 * q1) + t ^ 2 * (q1 ^ 2 / l.l3) := by
        field_simp [hl3ne]; ring
      have hd2 : l.l3 * (x2 + t / l.l3 * q2) ^ 2 = l.l3 * x2 ^ 2 + 2 * t * (x2 * q2) + t ^ 2 * (q2 ^ 2 / l.l3) := by
        field_simp [hl3ne]; ring
      have hd3 : l.l3 * (x3 + t / l.l3 * q3) ^ 2 = l.l3 * x3 ^ 2 + 2 * t * (x3 * q3) + t ^ 2 * (q3 ^ 2 / l.l3) := by
        field_simp [hl3ne]; ring
      have hsum_nn : 0 ≤
          l.l3 * (x1 + t / l.l3 * q1) ^ 2 + l.l3 * (x2 + t / l.l3 * q2) ^ 2 + l.l3 * (x3 + t / l.l3 * q3) ^ 2
          + 2 * edge l (r12 + t * ((4 * l.l2 * u12 - 2 * l.l4 * v12) / discriminant l))
                       (s12 + t * ((-2 * l.l4 * u12 + 4 * l.l1 * v12) / discriminant l))
          + 2 * edge l (r23 + t * ((4 * l.l2 * u23 - 2 * l.l4 * v23) / discriminant l))
                       (s23 + t * ((-2 * l.l4 * u23 + 4 * l.l1 * v23) / discriminant l))
          + 2 * edge l (r31 + t * ((4 * l.l2 * u31 - 2 * l.l4 * v31) / discriminant l))
                       (s31 + t * ((-2 * l.l4 * u31 + 4 * l.l1 * v31) / discriminant l)) := by
        have hp1 : 0 ≤ l.l3 * (x1 + t / l.l3 * q1) ^ 2 := by positivity
        have hp2 : 0 ≤ l.l3 * (x2 + t / l.l3 * q2) ^ 2 := by positivity
        have hp3 : 0 ≤ l.l3 * (x3 + t / l.l3 * q3) ^ 2 := by positivity
        linarith only [hp1, hp2, hp3,
          hed_nn (r12 + t * ((4 * l.l2 * u12 - 2 * l.l4 * v12) / discriminant l))
                 (s12 + t * ((-2 * l.l4 * u12 + 4 * l.l1 * v12) / discriminant l)),
          hed_nn (r23 + t * ((4 * l.l2 * u23 - 2 * l.l4 * v23) / discriminant l))
                 (s23 + t * ((-2 * l.l4 * u23 + 4 * l.l1 * v23) / discriminant l)),
          hed_nn (r31 + t * ((4 * l.l2 * u31 - 2 * l.l4 * v31) / discriminant l))
                 (s31 + t * ((-2 * l.l4 * u31 + 4 * l.l1 * v31) / discriminant l))]
      have htot :
          l.l3 * (x1 + t / l.l3 * q1) ^ 2 + l.l3 * (x2 + t / l.l3 * q2) ^ 2 + l.l3 * (x3 + t / l.l3 * q3) ^ 2
          + 2 * edge l (r12 + t * ((4 * l.l2 * u12 - 2 * l.l4 * v12) / discriminant l))
                       (s12 + t * ((-2 * l.l4 * u12 + 4 * l.l1 * v12) / discriminant l))
          + 2 * edge l (r23 + t * ((4 * l.l2 * u23 - 2 * l.l4 * v23) / discriminant l))
                       (s23 + t * ((-2 * l.l4 * u23 + 4 * l.l1 * v23) / discriminant l))
          + 2 * edge l (r31 + t * ((4 * l.l2 * u31 - 2 * l.l4 * v31) / discriminant l))
                       (s31 + t * ((-2 * l.l4 * u31 + 4 * l.l1 * v31) / discriminant l)) =
          QL - 1 / (9 * D) := by
        rw [hd1, hd2, hd3, h12, h23, h31]
        have hDdef : D = (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) / l.l3 +
            8 / discriminant l *
              ((l.l2 * u12 ^ 2 - l.l4 * u12 * v12 + l.l1 * v12 ^ 2)
             + (l.l2 * u23 ^ 2 - l.l4 * u23 * v23 + l.l1 * v23 ^ 2)
             + (l.l2 * u31 ^ 2 - l.l4 * u31 * v31 + l.l1 * v31 ^ 2)) := rfl
        have htd : 2 * t * (-1 / 3) + t ^ 2 * D = -1 / (9 * D) := by
          dsimp only [t]; field_simp [hDne]; ring
        linear_combination 2 * t * hpair - t ^ 2 * hDdef + htd
      linarith
    have hQL_lb : -2 * l.l0 / 3 ≤ QL := by
      have hmul : (-2 * l.l0 / 3) * (9 * D) ≤ 1 := by
        have h1 : 6 * (-l.l0) * D ≤ 1 := by
          have hpos : 0 < -(6 * l.l0) := by linarith
          have hle' : D ≤ 1 / (-(6 * l.l0)) := by
            have : -1 / (6 * l.l0) = 1 / (-(6 * l.l0)) := by field_simp [ne_of_lt hl0]
            linarith
          have := (le_div_iff₀ hpos).mp hle'
          linarith
        linarith
      have h9D : 0 < 9 * D := by linarith
      have hinv : -2 * l.l0 / 3 ≤ 1 / (9 * D) := (le_div_iff₀ h9D).mpr hmul
      linarith
    rw [hpot_id]
    refine mul_nonneg (sq_nonneg N) (by linarith)

/-- Unconditional closure of Sector `S1` (`Λ₃ > 0 ∧ low l > 0`), matching `MainGoal.SectorGoal S1` verbatim. -/
theorem sectorGoal_S1 : SectorGoal S1 := by
  intro l hC hS1 u v w
  rcases lt_or_ge l.l0 0 with hneg | hnn
  · exact sector_S1_neg_l0 l hC hS1 hneg u v w
  · exact sector_S1_nonneg_l0 l hS1 hnn u v w

/-- Unconditional closure of Sector `S2` (`Λ₀ < 0`), matching `MainGoal.SectorGoal S2` verbatim. -/
theorem sectorGoal_S2 : SectorGoal S2 := by
  intro l hC hS2 u v w
  obtain ⟨h3, hlow, _, _⟩ := sector_S2_positive_definite l hC hS2
  exact sectorGoal_S1 l hC ⟨h3, hlow⟩ u v w

/-- Non-emptiness witness for Sector `S1` inside `C` (reusing `witnessNegL0 = ⟨-1/4, 2, 2, 2, 1/4⟩`). -/
theorem S1_nonempty : ∃ l : Couplings, C l ∧ S1 l := by
  obtain ⟨hC, hl0⟩ := C_witnessNegL0
  obtain ⟨h3, hlow, _, _⟩ := sector_S2_positive_definite witnessNegL0 hC hl0
  exact ⟨witnessNegL0, hC, ⟨h3, hlow⟩⟩

#print axioms A4Proof.sectorGoal_S1
#print axioms A4Proof.sectorGoal_S2
#print axioms A4Proof.S1_nonempty

end A4Proof
