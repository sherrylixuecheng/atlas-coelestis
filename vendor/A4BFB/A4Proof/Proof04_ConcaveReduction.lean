import A4Proof.Core
import A4Proof.MainGoal
import A4Proof.Proof01_Foundation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Reduction to neutral configurations

In sector S3 the off-diagonal block is negative semidefinite. A convex decomposition of the Gram data reduces nonnegativity to the neutral configurations.
-/

namespace A4Proof

/-! ## 1. Neutral configurations and equivalence with rank-`≤ 1` Gram matrices -/

/-- A neutral (charge-conserving) doublet triple: all second complex components vanish. -/
def IsNeutral (u v w : Doublet) : Prop :=
  u.c = 0 ∧ u.d = 0 ∧ v.c = 0 ∧ v.d = 0 ∧ w.c = 0 ∧ w.d = 0

/-- Explicit external hypothesis for neutral (rank-`≤ 1`) quartic nonnegativity at coupling `l`
(corresponding to Buskin–Ivanov, arXiv:2104.11428, when `C l` holds). -/
def NeutralSufficient (l : Couplings) : Prop :=
  ∀ u v w : Doublet, IsNeutral u v w → 0 ≤ potential l u v w

/-- General rank-`≤ 1` (collinear) doublet triple, characterized by saturation of all three
pairwise `ℂ²` Cauchy–Schwarz inequalities. -/
def IsRankLeOne (u v w : Doublet) : Prop :=
  (re u v) ^ 2 + (im u v) ^ 2 = re u u * re v v ∧
  (re v w) ^ 2 + (im v w) ^ 2 = re v v * re w w ∧
  (re w u) ^ 2 + (im w u) ^ 2 = re w w * re u u

theorem isNeutral_isRankLeOne {u v w : Doublet} (h : IsNeutral u v w) :
    IsRankLeOne u v w := by
  rcases h with ⟨huc, hud, hvc, hvd, hwc, hwd⟩
  refine ⟨?_, ?_, ?_⟩ <;> (unfold re im; simp [huc, hud, hvc, hvd, hwc, hwd]; ring)

private def detRe (z x : Doublet) : ℝ :=
  z.a * x.c - z.b * x.d - z.c * x.a + z.d * x.b

private def detIm (z x : Doublet) : ℝ :=
  z.a * x.d + z.b * x.c - z.c * x.b - z.d * x.a

private lemma det_zero_of_cs_eq {z x : Doublet}
    (h : (re z x) ^ 2 + (im z x) ^ 2 = re z z * re x x) :
    detRe z x = 0 ∧ detIm z x = 0 := by
  have hid := cauchy_schwarz_identity z x
  change re z z * re x x - ((re z x) ^ 2 + (im z x) ^ 2) =
    (detRe z x) ^ 2 + (detIm z x) ^ 2 at hid
  have hsum : (detRe z x) ^ 2 + (detIm z x) ^ 2 = 0 := by linarith
  have h1 : detRe z x = 0 := by nlinarith [sq_nonneg (detRe z x), sq_nonneg (detIm z x)]
  have h2 : detIm z x = 0 := by nlinarith [sq_nonneg (detRe z x), sq_nonneg (detIm z x)]
  exact ⟨h1, h2⟩

private lemma binet_cauchy_re (z x y : Doublet) :
    re z z * re x y - (re z x * re z y + im z x * im z y) =
      detRe z x * detRe z y + detIm z x * detIm z y := by
  unfold re im detRe detIm; ring

private lemma binet_cauchy_im (z x y : Doublet) :
    re z z * im x y - (re z x * im z y - im z x * re z y) =
      detRe z x * detIm z y - detIm z x * detRe z y := by
  unfold re im detRe detIm; ring

private noncomputable def alignAlong (z x : Doublet) : Doublet :=
  ⟨re z x / Real.sqrt (re z z), im z x / Real.sqrt (re z z), 0, 0⟩

private lemma alignAlong_re {z x y : Doublet} (hz : 0 < re z z)
    (hx : detRe z x = 0 ∧ detIm z x = 0) :
    re (alignAlong z x) (alignAlong z y) = re x y := by
  have hs : Real.sqrt (re z z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (re z z) ^ 2 = re z z := Real.sq_sqrt (le_of_lt hz)
  have hbc := binet_cauchy_re z x y
  rw [hx.1, hx.2] at hbc
  have hmul : re z z * re (alignAlong z x) (alignAlong z y) =
      re z x * re z y + im z x * im z y := by
    change re z z * ((re z x / Real.sqrt (re z z)) * (re z y / Real.sqrt (re z z)) +
      (im z x / Real.sqrt (re z z)) * (im z y / Real.sqrt (re z z)) + 0 * 0 + 0 * 0) = _
    field_simp [hs]
    linear_combination -(re z x * re z y + im z x * im z y) * hsq
  nlinarith

private lemma alignAlong_im {z x y : Doublet} (hz : 0 < re z z)
    (hx : detRe z x = 0 ∧ detIm z x = 0) :
    im (alignAlong z x) (alignAlong z y) = im x y := by
  have hs : Real.sqrt (re z z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (re z z) ^ 2 = re z z := Real.sq_sqrt (le_of_lt hz)
  have hbc := binet_cauchy_im z x y
  rw [hx.1, hx.2] at hbc
  have hmul : re z z * im (alignAlong z x) (alignAlong z y) =
      re z x * im z y - im z x * re z y := by
    change re z z * ((re z x / Real.sqrt (re z z)) * (im z y / Real.sqrt (re z z)) -
      (im z x / Real.sqrt (re z z)) * (re z y / Real.sqrt (re z z)) + 0 * 0 - 0 * 0) = _
    field_simp [hs]
    linear_combination -(re z x * im z y - im z x * re z y) * hsq
  nlinarith

private lemma det_self (z : Doublet) : detRe z z = 0 ∧ detIm z z = 0 :=
  ⟨by unfold detRe; ring, by unfold detIm; ring⟩

private lemma cs_eq_symm {x y : Doublet}
    (h : (re x y) ^ 2 + (im x y) ^ 2 = re x x * re y y) :
    (re y x) ^ 2 + (im y x) ^ 2 = re y y * re x x := by
  rw [re_symm y x, im_antisymm y x]
  linarith

private lemma zero_components_of_re_zero {x : Doublet} (h : re x x = 0) :
    x.c = 0 ∧ x.d = 0 := by
  unfold re at h
  constructor <;> nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]

/-- Every rank-`≤ 1` doublet triple has an `IsNeutral` representative with identical Gram matrix
and identical quartic potential (for all couplings `l`). -/
theorem exists_isNeutral_of_rank_le_one {u v w : Doublet} (h : IsRankLeOne u v w) :
    ∃ u' v' w' : Doublet,
      IsNeutral u' v' w' ∧
      re u' u' = re u u ∧ re v' v' = re v v ∧ re w' w' = re w w ∧
      re u' v' = re u v ∧ im u' v' = im u v ∧
      re v' w' = re v w ∧ im v' w' = im v w ∧
      re w' u' = re w u ∧ im w' u' = im w u := by
  rcases h with ⟨huv, hvw, hwu⟩
  by_cases hu : 0 < re u u
  · have duu := det_self u
    have duv := det_zero_of_cs_eq huv
    have duw := det_zero_of_cs_eq (cs_eq_symm hwu)
    refine ⟨alignAlong u u, alignAlong u v, alignAlong u w,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      alignAlong_re hu duu, alignAlong_re hu duv, alignAlong_re hu duw,
      alignAlong_re hu duu, alignAlong_im hu duu,
      alignAlong_re hu duv, alignAlong_im hu duv,
      alignAlong_re hu duw, alignAlong_im hu duw⟩
  · by_cases hv : 0 < re v v
    · have dvu := det_zero_of_cs_eq (cs_eq_symm huv)
      have dvv := det_self v
      have dvw := det_zero_of_cs_eq hvw
      refine ⟨alignAlong v u, alignAlong v v, alignAlong v w,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        alignAlong_re hv dvu, alignAlong_re hv dvv, alignAlong_re hv dvw,
        alignAlong_re hv dvu, alignAlong_im hv dvu,
        alignAlong_re hv dvv, alignAlong_im hv dvv,
        alignAlong_re hv dvw, alignAlong_im hv dvw⟩
    · by_cases hw : 0 < re w w
      · have dwu := det_zero_of_cs_eq hwu
        have dwv := det_zero_of_cs_eq (cs_eq_symm hvw)
        have dww := det_self w
        refine ⟨alignAlong w u, alignAlong w v, alignAlong w w,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          alignAlong_re hw dwu, alignAlong_re hw dwv, alignAlong_re hw dww,
          alignAlong_re hw dwu, alignAlong_im hw dwu,
          alignAlong_re hw dwv, alignAlong_im hw dwv,
          alignAlong_re hw dww, alignAlong_im hw dww⟩
      · have hu0 : re u u = 0 := le_antisymm (not_lt.mp hu) (re_self_nonneg u)
        have hv0 : re v v = 0 := le_antisymm (not_lt.mp hv) (re_self_nonneg v)
        have hw0 : re w w = 0 := le_antisymm (not_lt.mp hw) (re_self_nonneg w)
        obtain ⟨huc, hud⟩ := zero_components_of_re_zero hu0
        obtain ⟨hvc, hvd⟩ := zero_components_of_re_zero hv0
        obtain ⟨hwc, hwd⟩ := zero_components_of_re_zero hw0
        exact ⟨u, v, w, ⟨huc, hud, hvc, hvd, hwc, hwd⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `NeutralSufficient l` is equivalent to nonnegativity on all rank-`≤ 1` doublet triples. -/
theorem neutralSufficient_iff_rankLeOneSufficient (l : Couplings) :
    NeutralSufficient l ↔ ∀ u v w : Doublet, IsRankLeOne u v w → 0 ≤ potential l u v w := by
  constructor
  · intro hN u v w hR
    obtain ⟨u', v', w', hneut, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_isNeutral_of_rank_le_one hR
    have hpot : potential l u' v' w' = potential l u v w := by
      unfold potential
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rw [← hpot]
    exact hN u' v' w' hneut
  · intro hR u v w hN
    exact hR u v w (isNeutral_isRankLeOne hN)

/-! ## 2. Elementary `3 × 4` homogeneous linear system solver over `ℝ` -/

private lemma exists_nontrivial_1x2 (a1 a2 : ℝ) :
    ∃ x1 x2 : ℝ, (x1 ≠ 0 ∨ x2 ≠ 0) ∧ a1 * x1 + a2 * x2 = 0 := by
  by_cases h1 : a1 = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h1]; ring⟩
  · exact ⟨-a2, a1, Or.inr h1, by ring⟩

private lemma exists_nontrivial_2x3 (a1 a2 a3 b1 b2 b3 : ℝ) :
    ∃ x1 x2 x3 : ℝ, (x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0) ∧
      a1 * x1 + a2 * x2 + a3 * x3 = 0 ∧ b1 * x1 + b2 * x2 + b3 * x3 = 0 := by
  by_cases h1 : a1 ≠ 0
  · obtain ⟨y2, y3, hne, hb⟩ :=
      exists_nontrivial_1x2 (a1 * b2 - b1 * a2) (a1 * b3 - b1 * a3)
    refine ⟨-(a2 * y2 + a3 * y3), a1 * y2, a1 * y3, ?_, by ring, by linear_combination hb⟩
    rcases hne with h | h
    · exact Or.inr (Or.inl (mul_ne_zero h1 h))
    · exact Or.inr (Or.inr (mul_ne_zero h1 h))
  · push Not at h1
    by_cases h2 : a2 ≠ 0
    · obtain ⟨y1, y3, hne, hb⟩ :=
        exists_nontrivial_1x2 (a2 * b1 - b2 * a1) (a2 * b3 - b2 * a3)
      refine ⟨a2 * y1, -(a1 * y1 + a3 * y3), a2 * y3, ?_, by ring, by linear_combination hb⟩
      rcases hne with h | h
      · exact Or.inl (mul_ne_zero h2 h)
      · exact Or.inr (Or.inr (mul_ne_zero h2 h))
    · push Not at h2
      by_cases h3 : a3 ≠ 0
      · obtain ⟨y1, y2, hne, hb⟩ :=
          exists_nontrivial_1x2 (a3 * b1 - b3 * a1) (a3 * b2 - b3 * a2)
        refine ⟨a3 * y1, a3 * y2, -(a1 * y1 + a2 * y2), ?_, by ring, by linear_combination hb⟩
        rcases hne with h | h
        · exact Or.inl (mul_ne_zero h3 h)
        · exact Or.inr (Or.inl (mul_ne_zero h3 h))
      · push Not at h3
        obtain ⟨y1, y2, hne, hb⟩ := exists_nontrivial_1x2 b1 b2
        refine ⟨y1, y2, 0, ?_, by rw [h1, h2, h3]; ring, by linear_combination hb⟩
        rcases hne with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)

private lemma exists_nontrivial_3x4
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : ℝ) :
    ∃ x1 x2 x3 x4 : ℝ, (x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) ∧
      a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0 ∧
      b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4 = 0 ∧
      c1 * x1 + c2 * x2 + c3 * x3 + c4 * x4 = 0 := by
  by_cases h1 : a1 ≠ 0
  · obtain ⟨y2, y3, y4, hne, hb, hc⟩ := exists_nontrivial_2x3
      (a1 * b2 - b1 * a2) (a1 * b3 - b1 * a3) (a1 * b4 - b1 * a4)
      (a1 * c2 - c1 * a2) (a1 * c3 - c1 * a3) (a1 * c4 - c1 * a4)
    refine ⟨-(a2 * y2 + a3 * y3 + a4 * y4), a1 * y2, a1 * y3, a1 * y4,
      ?_, by ring, by linear_combination hb, by linear_combination hc⟩
    rcases hne with h | h | h
    · exact Or.inr (Or.inl (mul_ne_zero h1 h))
    · exact Or.inr (Or.inr (Or.inl (mul_ne_zero h1 h)))
    · exact Or.inr (Or.inr (Or.inr (mul_ne_zero h1 h)))
  · push Not at h1
    by_cases h2 : a2 ≠ 0
    · obtain ⟨y1, y3, y4, hne, hb, hc⟩ := exists_nontrivial_2x3
        (a2 * b1 - b2 * a1) (a2 * b3 - b2 * a3) (a2 * b4 - b2 * a4)
        (a2 * c1 - c2 * a1) (a2 * c3 - c2 * a3) (a2 * c4 - c2 * a4)
      refine ⟨a2 * y1, -(a1 * y1 + a3 * y3 + a4 * y4), a2 * y3, a2 * y4,
        ?_, by ring, by linear_combination hb, by linear_combination hc⟩
      rcases hne with h | h | h
      · exact Or.inl (mul_ne_zero h2 h)
      · exact Or.inr (Or.inr (Or.inl (mul_ne_zero h2 h)))
      · exact Or.inr (Or.inr (Or.inr (mul_ne_zero h2 h)))
    · push Not at h2
      by_cases h3 : a3 ≠ 0
      · obtain ⟨y1, y2, y4, hne, hb, hc⟩ := exists_nontrivial_2x3
          (a3 * b1 - b3 * a1) (a3 * b2 - b3 * a2) (a3 * b4 - b3 * a4)
          (a3 * c1 - c3 * a1) (a3 * c2 - c3 * a2) (a3 * c4 - c3 * a4)
        refine ⟨a3 * y1, a3 * y2, -(a1 * y1 + a2 * y2 + a4 * y4), a3 * y4,
          ?_, by ring, by linear_combination hb, by linear_combination hc⟩
        rcases hne with h | h | h
        · exact Or.inl (mul_ne_zero h3 h)
        · exact Or.inr (Or.inl (mul_ne_zero h3 h))
        · exact Or.inr (Or.inr (Or.inr (mul_ne_zero h3 h)))
      · push Not at h3
        by_cases h4 : a4 ≠ 0
        · obtain ⟨y1, y2, y3, hne, hb, hc⟩ := exists_nontrivial_2x3
            (a4 * b1 - b4 * a1) (a4 * b2 - b4 * a2) (a4 * b3 - b4 * a3)
            (a4 * c1 - c4 * a1) (a4 * c2 - c4 * a2) (a4 * c3 - c4 * a3)
          refine ⟨a4 * y1, a4 * y2, a4 * y3, -(a1 * y1 + a2 * y2 + a3 * y3),
            ?_, by ring, by linear_combination hb, by linear_combination hc⟩
          rcases hne with h | h | h
          · exact Or.inl (mul_ne_zero h4 h)
          · exact Or.inr (Or.inl (mul_ne_zero h4 h))
          · exact Or.inr (Or.inr (Or.inl (mul_ne_zero h4 h)))
        · push Not at h4
          obtain ⟨y1, y2, y3, hne, hb, hc⟩ := exists_nontrivial_2x3 b1 b2 b3 c1 c2 c3
          refine ⟨y1, y2, y3, 0, ?_, by rw [h1, h2, h3, h4]; ring,
            by linear_combination hb, by linear_combination hc⟩
          rcases hne with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))

/-! ## 3. `2 × 2` Hermitian forms, rank-1 neutral factorization, and `S3` concavity -/

/-- Real part of `x† H y` for the `2 × 2` Hermitian matrix `H = [[p, q + i r], [q - i r, s]]`. -/
private def hermRe (p q r s : ℝ) (x y : Doublet) : ℝ :=
  p * (x.a * y.a + x.b * y.b) + s * (x.c * y.c + x.d * y.d)
  + q * (x.a * y.c + x.b * y.d + x.c * y.a + x.d * y.b)
  + r * (-(x.a * y.d - x.b * y.c) + (x.c * y.b - x.d * y.a))

/-- Imaginary part of `x† H y` for `H = [[p, q + i r], [q - i r, s]]`. -/
private def hermIm (p q r s : ℝ) (x y : Doublet) : ℝ :=
  p * (x.a * y.b - x.b * y.a) + s * (x.c * y.d - x.d * y.c)
  + q * ((x.a * y.d - x.b * y.c) + (x.c * y.b - x.d * y.a))
  + r * ((x.a * y.c + x.b * y.d) - (x.c * y.a + x.d * y.b))

private lemma hermRe_perturb (p q r s t : ℝ) (x y : Doublet) :
    hermRe (1 + t * p) (t * q) (t * r) (1 + t * s) x y =
      re x y + t * hermRe p q r s x y := by
  unfold hermRe re; ring

private lemma hermIm_perturb (p q r s t : ℝ) (x y : Doublet) :
    hermIm (1 + t * p) (t * q) (t * r) (1 + t * s) x y =
      im x y + t * hermIm p q r s x y := by
  unfold hermIm im; ring

/-- Rank-1 neutral factorization map `x ↦ (η† x, 0)` for a PSD rank-1 matrix
`A = [[α, β + i γ], [β - i γ, δ]] = η η†` (`α ≥ 0, δ ≥ 0, α δ = β² + γ²`). -/
private noncomputable def herm1NeutralMap (α β γ δ : ℝ) (x : Doublet) : Doublet :=
  if α = 0 then
    ⟨Real.sqrt δ * x.c, Real.sqrt δ * x.d, 0, 0⟩
  else
    ⟨Real.sqrt α * x.a + (β * x.c - γ * x.d) / Real.sqrt α,
     Real.sqrt α * x.b + (β * x.d + γ * x.c) / Real.sqrt α, 0, 0⟩

private lemma herm1NeutralMap_isNeutral (α β γ δ : ℝ) (u v w : Doublet) :
    IsNeutral (herm1NeutralMap α β γ δ u)
      (herm1NeutralMap α β γ δ v) (herm1NeutralMap α β γ δ w) := by
  unfold IsNeutral herm1NeutralMap
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma herm1NeutralMap_re {α β γ δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hdet : α * δ = β ^ 2 + γ ^ 2) (x y : Doublet) :
    re (herm1NeutralMap α β γ δ x) (herm1NeutralMap α β γ δ y) = hermRe α β γ δ x y := by
  unfold herm1NeutralMap
  split_ifs with h0
  · subst h0
    have hβ : β = 0 := by nlinarith [sq_nonneg β, sq_nonneg γ]
    have hγ : γ = 0 := by nlinarith [sq_nonneg β, sq_nonneg γ]
    have hsd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
    unfold re hermRe
    rw [hβ, hγ]
    linear_combination (x.c * y.c + x.d * y.d) * hsd
  · have hpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
    have hs : Real.sqrt α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hsa : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα
    have hmul : α * re
        ⟨Real.sqrt α * x.a + (β * x.c - γ * x.d) / Real.sqrt α,
         Real.sqrt α * x.b + (β * x.d + γ * x.c) / Real.sqrt α, 0, 0⟩
        ⟨Real.sqrt α * y.a + (β * y.c - γ * y.d) / Real.sqrt α,
         Real.sqrt α * y.b + (β * y.d + γ * y.c) / Real.sqrt α, 0, 0⟩ =
        α * hermRe α β γ δ x y := by
      unfold re hermRe
      simp only [mul_zero, add_zero]
      have h1 : Real.sqrt α * x.a + (β * x.c - γ * x.d) / Real.sqrt α =
          (α * x.a + β * x.c - γ * x.d) / Real.sqrt α := by
        field_simp [hs]; linear_combination x.a * hsa
      have h2 : Real.sqrt α * x.b + (β * x.d + γ * x.c) / Real.sqrt α =
          (α * x.b + β * x.d + γ * x.c) / Real.sqrt α := by
        field_simp [hs]; linear_combination x.b * hsa
      have h3 : Real.sqrt α * y.a + (β * y.c - γ * y.d) / Real.sqrt α =
          (α * y.a + β * y.c - γ * y.d) / Real.sqrt α := by
        field_simp [hs]; linear_combination y.a * hsa
      have h4 : Real.sqrt α * y.b + (β * y.d + γ * y.c) / Real.sqrt α =
          (α * y.b + β * y.d + γ * y.c) / Real.sqrt α := by
        field_simp [hs]; linear_combination y.b * hsa
      rw [h1, h2, h3, h4]
      field_simp [hs]
      rw [show Real.sqrt α ^ 2 = α from hsa]
      linear_combination -(x.c * y.c + x.d * y.d) * hdet
    exact mul_left_cancel₀ h0 hmul

private lemma herm1NeutralMap_im {α β γ δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hdet : α * δ = β ^ 2 + γ ^ 2) (x y : Doublet) :
    im (herm1NeutralMap α β γ δ x) (herm1NeutralMap α β γ δ y) = hermIm α β γ δ x y := by
  unfold herm1NeutralMap
  split_ifs with h0
  · subst h0
    have hβ : β = 0 := by nlinarith [sq_nonneg β, sq_nonneg γ]
    have hγ : γ = 0 := by nlinarith [sq_nonneg β, sq_nonneg γ]
    have hsd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
    unfold im hermIm
    rw [hβ, hγ]
    linear_combination (x.c * y.d - x.d * y.c) * hsd
  · have hpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
    have hs : Real.sqrt α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hsa : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα
    have hmul : α * im
        ⟨Real.sqrt α * x.a + (β * x.c - γ * x.d) / Real.sqrt α,
         Real.sqrt α * x.b + (β * x.d + γ * x.c) / Real.sqrt α, 0, 0⟩
        ⟨Real.sqrt α * y.a + (β * y.c - γ * y.d) / Real.sqrt α,
         Real.sqrt α * y.b + (β * y.d + γ * y.c) / Real.sqrt α, 0, 0⟩ =
        α * hermIm α β γ δ x y := by
      unfold im hermIm
      simp only [mul_zero, sub_zero, add_zero]
      have h1 : Real.sqrt α * x.a + (β * x.c - γ * x.d) / Real.sqrt α =
          (α * x.a + β * x.c - γ * x.d) / Real.sqrt α := by
        field_simp [hs]; linear_combination x.a * hsa
      have h2 : Real.sqrt α * x.b + (β * x.d + γ * x.c) / Real.sqrt α =
          (α * x.b + β * x.d + γ * x.c) / Real.sqrt α := by
        field_simp [hs]; linear_combination x.b * hsa
      have h3 : Real.sqrt α * y.a + (β * y.c - γ * y.d) / Real.sqrt α =
          (α * y.a + β * y.c - γ * y.d) / Real.sqrt α := by
        field_simp [hs]; linear_combination y.a * hsa
      have h4 : Real.sqrt α * y.b + (β * y.d + γ * y.c) / Real.sqrt α =
          (α * y.b + β * y.d + γ * y.c) / Real.sqrt α := by
        field_simp [hs]; linear_combination y.b * hsa
      rw [h1, h2, h3, h4]
      field_simp [hs]
      rw [show Real.sqrt α ^ 2 = α from hsa]
      linear_combination -(x.c * y.d - x.d * y.c) * hdet
    exact mul_left_cancel₀ h0 hmul

/-- Under `S3 l` (`high l ≤ 0`), every off-diagonal quadratic form `edge l r i` is nonpositive. -/
theorem edge_nonpos_of_S3 {l : Couplings} (hS3 : S3 l) (r i : ℝ) :
    edge l r i ≤ 0 := by
  unfold S3 at hS3
  have hup := edge_upper l r i
  have hsq : 0 ≤ r ^ 2 + i ^ 2 := by positivity
  nlinarith

/-- Concave secant inequality for `edge l` under `S3 l`: on any line through `(r, i)` with
endpoints at `-b < 0 < a`, the convex combination at endpoints is `≤` the value at `0`. -/
theorem edge_concave_endpoint {l : Couplings} (hS3 : S3 l)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r i dr di : ℝ) :
    a * edge l (r - b * dr) (i - b * di) + b * edge l (r + a * dr) (i + a * di) ≤
      (a + b) * edge l r i := by
  have hid :
      a * edge l (r - b * dr) (i - b * di) + b * edge l (r + a * dr) (i + a * di) -
        (a + b) * edge l r i = a * b * (a + b) * edge l dr di := by
    unfold edge; ring
  have hed := edge_nonpos_of_S3 hS3 dr di
  have hpos : 0 < a * b * (a + b) := by positivity
  nlinarith

/-! ## 4. One-step concave reduction to a neutral configuration -/

/-- Case 1 (`det H ≥ 0, H ≠ 0`): if a nonzero semidefinite `2 × 2` Hermitian matrix annihilates
`u, v, w`, then `(u, v, w)` already has rank `≤ 1` and admits a neutral representative with the
exact same Gram matrix and potential. -/
private lemma neutral_of_semidef_annihilator
    {p q r s : ℝ} (hne : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0)
    (hdet : 0 ≤ p * s - q ^ 2 - r ^ 2)
    {u v w : Doublet}
    (hu : hermRe p q r s u u = 0)
    (hv : hermRe p q r s v v = 0)
    (hw : hermRe p q r s w w = 0) :
    IsRankLeOne u v w := by
  have hsum_ne : p + s ≠ 0 := by
    intro h0
    have hs : s = -p := by linarith
    have hp0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r]
    have hq0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r]
    have hr0 : r = 0 := by nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r]
    have hs0 : s = 0 := by linarith
    rcases hne with h | h | h | h <;> exact h (by assumption)
  have hlin : ∀ (p' q' r' s' : ℝ), 0 < p' + s' → 0 ≤ p' * s' - q' ^ 2 - r' ^ 2 →
      hermRe p' q' r' s' u u = 0 → hermRe p' q' r' s' v v = 0 →
      hermRe p' q' r' s' w w = 0 → IsRankLeOne u v w := by
    intro p' q' r' s' htr hd h1 h2 h3
    have hp_ge : 0 ≤ p' := by nlinarith [sq_nonneg q', sq_nonneg r']
    by_cases hp0 : p' = 0
    · subst hp0
      have hq0 : q' = 0 := by nlinarith [sq_nonneg q', sq_nonneg r']
      have hr0 : r' = 0 := by nlinarith [sq_nonneg q', sq_nonneg r']
      have hspos : 0 < s' := by linarith
      have hc0 : ∀ x : Doublet, hermRe 0 0 0 s' x x = 0 → x.c = 0 ∧ x.d = 0 := by
        intro x hx
        unfold hermRe at hx
        have hcd : s' * (x.c ^ 2 + x.d ^ 2) = 0 := by linear_combination hx
        have hsum0 : x.c ^ 2 + x.d ^ 2 = 0 := (mul_eq_zero.mp hcd).resolve_left (ne_of_gt hspos)
        constructor <;> nlinarith [sq_nonneg x.c, sq_nonneg x.d]
      rw [hq0, hr0] at h1 h2 h3
      obtain ⟨huc, hud⟩ := hc0 u h1
      obtain ⟨hvc, hvd⟩ := hc0 v h2
      obtain ⟨hwc, hwd⟩ := hc0 w h3
      exact isNeutral_isRankLeOne ⟨huc, hud, hvc, hvd, hwc, hwd⟩
    · have hker : ∀ x : Doublet, hermRe p' q' r' s' x x = 0 →
          p' * x.a + q' * x.c - r' * x.d = 0 ∧ p' * x.b + q' * x.d + r' * x.c = 0 := by
        intro x hx
        have hid : p' * hermRe p' q' r' s' x x =
            (p' * x.a + q' * x.c - r' * x.d) ^ 2 +
            (p' * x.b + q' * x.d + r' * x.c) ^ 2 +
            (p' * s' - q' ^ 2 - r' ^ 2) * (x.c ^ 2 + x.d ^ 2) := by
          unfold hermRe; ring
        have hcd : 0 ≤ (p' * s' - q' ^ 2 - r' ^ 2) * (x.c ^ 2 + x.d ^ 2) :=
          mul_nonneg hd (by positivity)
        constructor <;> nlinarith [sq_nonneg (p' * x.a + q' * x.c - r' * x.d),
          sq_nonneg (p' * x.b + q' * x.d + r' * x.c)]
      have hcs : ∀ x y : Doublet,
          hermRe p' q' r' s' x x = 0 → hermRe p' q' r' s' y y = 0 →
          (re x y) ^ 2 + (im x y) ^ 2 = re x x * re y y := by
        intro x y hx hy
        obtain ⟨hx1, hx2⟩ := hker x hx
        obtain ⟨hy1, hy2⟩ := hker y hy
        have hdetr : p' * detRe x y = 0 := by
          unfold detRe
          linear_combination y.c * hx1 - y.d * hx2 - x.c * hy1 + x.d * hy2
        have hdeti : p' * detIm x y = 0 := by
          unfold detIm
          linear_combination y.d * hx1 + y.c * hx2 - x.d * hy1 - x.c * hy2
        have hr0 : detRe x y = 0 := (mul_eq_zero.mp hdetr).resolve_left hp0
        have hi0 : detIm x y = 0 := (mul_eq_zero.mp hdeti).resolve_left hp0
        have hid := cauchy_schwarz_identity x y
        change re x x * re y y - ((re x y) ^ 2 + (im x y) ^ 2) =
          (detRe x y) ^ 2 + (detIm x y) ^ 2 at hid
        rw [hr0, hi0] at hid
        linarith
      exact ⟨hcs u v h1 h2, hcs v w h2 h3, hcs w u h3 h1⟩
  rcases lt_or_gt_of_ne hsum_ne with hneg | hpos
  · exact hlin (-p) (-q) (-r) (-s) (by linarith) (by linarith)
      (by unfold hermRe at hu ⊢; linarith)
      (by unfold hermRe at hv ⊢; linarith)
      (by unfold hermRe at hw ⊢; linarith)
  · exact hlin p q r s hpos hdet hu hv hw

/-- Helper combining `edge_concave_endpoint` across all three cyclic pairs with preserved diagonals. -/
private lemma potential_concave_combine (l : Couplings) (hS3 : S3 l)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u v w um vm wm up vp wp : Doublet)
    (dr12 di12 dr23 di23 dr31 di31 : ℝ)
    (hmu : re um um = re u u) (hmv : re vm vm = re v v) (hmw : re wm wm = re w w)
    (hpu : re up up = re u u) (hpv : re vp vp = re v v) (hpw : re wp wp = re w w)
    (hm12r : re um vm = re u v - b * dr12) (hm12i : im um vm = im u v - b * di12)
    (hm23r : re vm wm = re v w - b * dr23) (hm23i : im vm wm = im v w - b * di23)
    (hm31r : re wm um = re w u - b * dr31) (hm31i : im wm um = im w u - b * di31)
    (hp12r : re up vp = re u v + a * dr12) (hp12i : im up vp = im u v + a * di12)
    (hp23r : re vp wp = re v w + a * dr23) (hp23i : im vp wp = im v w + a * di23)
    (hp31r : re wp up = re w u + a * dr31) (hp31i : im wp up = im w u + a * di31) :
    a * potential l um vm wm + b * potential l up vp wp ≤
      (a + b) * potential l u v w := by
  have he12 := edge_concave_endpoint hS3 ha hb (re u v) (im u v) dr12 di12
  have he23 := edge_concave_endpoint hS3 ha hb (re v w) (im v w) dr23 di23
  have he31 := edge_concave_endpoint hS3 ha hb (re w u) (im w u) dr31 di31
  unfold potential
  rw [hmu, hmv, hmw, hpu, hpv, hpw,
    hm12r, hm12i, hm23r, hm23i, hm31r, hm31i,
    hp12r, hp12i, hp23r, hp23i, hp31r, hp31i]
  linarith

/-- Main concave reduction theorem for sector `S3` (`high l ≤ 0`):
every doublet triple `(u, v, w)` is bounded below in quartic potential by a neutral
configuration `(u', v', w')` with the exact same diagonal norms `(re u u, re v v, re w w)`. -/
theorem concave_reduction_to_neutral (l : Couplings) (hS3 : S3 l) (u v w : Doublet) :
    ∃ u' v' w' : Doublet,
      IsNeutral u' v' w' ∧
      re u' u' = re u u ∧ re v' v' = re v v ∧ re w' w' = re w w ∧
      potential l u' v' w' ≤ potential l u v w := by
  obtain ⟨p, q, r, s, hne, hu0, hv0, hw0⟩ := exists_nontrivial_3x4
    (u.a ^ 2 + u.b ^ 2) (2 * (u.a * u.c + u.b * u.d)) (2 * (u.b * u.c - u.a * u.d)) (u.c ^ 2 + u.d ^ 2)
    (v.a ^ 2 + v.b ^ 2) (2 * (v.a * v.c + v.b * v.d)) (2 * (v.b * v.c - v.a * v.d)) (v.c ^ 2 + v.d ^ 2)
    (w.a ^ 2 + w.b ^ 2) (2 * (w.a * w.c + w.b * w.d)) (2 * (w.b * w.c - w.a * w.d)) (w.c ^ 2 + w.d ^ 2)
  have hu : hermRe p q r s u u = 0 := by unfold hermRe; linear_combination hu0
  have hv : hermRe p q r s v v = 0 := by unfold hermRe; linear_combination hv0
  have hw : hermRe p q r s w w = 0 := by unfold hermRe; linear_combination hw0
  by_cases hdet : 0 ≤ p * s - q ^ 2 - r ^ 2
  · have hrank := neutral_of_semidef_annihilator hne hdet hu hv hw
    obtain ⟨u', v', w', hneut, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_isNeutral_of_rank_le_one hrank
    have hpot : potential l u' v' w' = potential l u v w := by
      unfold potential; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    exact ⟨u', v', w', hneut, h1, h2, h3, le_of_eq hpot⟩
  · push Not at hdet
    let disc : ℝ := (p - s) ^ 2 + 4 * (q ^ 2 + r ^ 2)
    have hdisc_gt : (p + s) ^ 2 < disc := by dsimp [disc]; linarith
    have hdisc_nonneg : 0 ≤ disc := by linarith [sq_nonneg (p + s)]
    let D : ℝ := Real.sqrt disc
    have hD_sq : D ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg disc
    have hD_gt_pos : p + s < D := by nlinarith
    have hD_gt_neg : -(p + s) < D := by nlinarith
    let lam1 : ℝ := (p + s - D) / 2
    let lam2 : ℝ := (p + s + D) / 2
    have hlam1_neg : lam1 < 0 := by dsimp [lam1]; linarith
    have hlam2_pos : 0 < lam2 := by dsimp [lam2]; linarith
    have hlam_sum : lam1 + lam2 = p + s := by dsimp [lam1, lam2]; ring
    have hlam_prod : lam1 * lam2 = p * s - q ^ 2 - r ^ 2 := by
      dsimp [lam1, lam2]
      have : ((p + s - D) / 2) * ((p + s + D) / 2) = ((p + s) ^ 2 - D ^ 2) / 4 := by ring
      rw [this, hD_sq]; dsimp [disc]; ring
    let a : ℝ := -1 / lam1
    let b : ℝ := 1 / lam2
    have ha : 0 < a := by dsimp [a]; exact div_pos_of_neg_of_neg (by norm_num) hlam1_neg
    have hb : 0 < b := by dsimp [b]; exact div_pos (by norm_num) hlam2_pos
    have ha_root : 1 + a * lam1 = 0 := by
      dsimp [a]; have hne1 : lam1 ≠ 0 := ne_of_lt hlam1_neg; field_simp [hne1]; ring
    have hb_root : 1 - b * lam2 = 0 := by
      dsimp [b]; have hne2 : lam2 ≠ 0 := ne_of_gt hlam2_pos; field_simp [hne2]; ring
    have hrank1_at : ∀ t : ℝ, (1 + t * lam1) * (1 + t * lam2) = 0 →
        0 < 2 + t * (p + s) →
        0 ≤ 1 + t * p ∧ 0 ≤ 1 + t * s ∧
        (1 + t * p) * (1 + t * s) = (t * q) ^ 2 + (t * r) ^ 2 := by
      intro t hzero htr
      have hdet_t : (1 + t * p) * (1 + t * s) - ((t * q) ^ 2 + (t * r) ^ 2) = 0 := by
        linear_combination hzero - t * hlam_sum - t ^ 2 * hlam_prod
      have hprod_eq : (1 + t * p) * (1 + t * s) = (t * q) ^ 2 + (t * r) ^ 2 := by linarith
      have hprod_nn : 0 ≤ (1 + t * p) * (1 + t * s) := by rw [hprod_eq]; positivity
      refine ⟨by nlinarith, by nlinarith, hprod_eq⟩
    have htr_pos : 0 < 2 + a * (p + s) := by
      have : 2 + a * (p + s) = (1 + a * lam1) + (1 + a * lam2) := by linear_combination a * hlam_sum
      nlinarith
    have htr_neg : 0 < 2 + (-b) * (p + s) := by
      have : 2 + (-b) * (p + s) = (1 + (-b) * lam1) + (1 + (-b) * lam2) := by
        linear_combination (-b) * hlam_sum
      nlinarith
    obtain ⟨hαp, hδp, hdetp⟩ := hrank1_at a (by rw [ha_root, zero_mul]) htr_pos
    obtain ⟨hαm, hδm, hdetm⟩ := hrank1_at (-b) (by rw [show 1 + -b * lam2 = 1 - b * lam2 by ring, hb_root, mul_zero]) htr_neg
    let fp := herm1NeutralMap (1 + a * p) (a * q) (a * r) (1 + a * s)
    let fm := herm1NeutralMap (1 + (-b) * p) ((-b) * q) ((-b) * r) (1 + (-b) * s)
    have hfp_re : ∀ x y, re (fp x) (fp y) = re x y + a * hermRe p q r s x y := fun x y => by
      dsimp [fp]; rw [herm1NeutralMap_re hαp hδp hdetp, hermRe_perturb]
    have hfp_im : ∀ x y, im (fp x) (fp y) = im x y + a * hermIm p q r s x y := fun x y => by
      dsimp [fp]; rw [herm1NeutralMap_im hαp hδp hdetp, hermIm_perturb]
    have hfm_re : ∀ x y, re (fm x) (fm y) = re x y - b * hermRe p q r s x y := fun x y => by
      dsimp [fm]; rw [herm1NeutralMap_re hαm hδm hdetm, hermRe_perturb]; ring
    have hfm_im : ∀ x y, im (fm x) (fm y) = im x y - b * hermIm p q r s x y := fun x y => by
      dsimp [fm]; rw [herm1NeutralMap_im hαm hδm hdetm, hermIm_perturb]; ring
    have hfp_u : re (fp u) (fp u) = re u u := by rw [hfp_re, hu]; ring
    have hfp_v : re (fp v) (fp v) = re v v := by rw [hfp_re, hv]; ring
    have hfp_w : re (fp w) (fp w) = re w w := by rw [hfp_re, hw]; ring
    have hfm_u : re (fm u) (fm u) = re u u := by rw [hfm_re, hu]; ring
    have hfm_v : re (fm v) (fm v) = re v v := by rw [hfm_re, hv]; ring
    have hfm_w : re (fm w) (fm w) = re w w := by rw [hfm_re, hw]; ring
    have hcomb := potential_concave_combine l hS3 ha hb u v w
      (fm u) (fm v) (fm w) (fp u) (fp v) (fp w)
      (hermRe p q r s u v) (hermIm p q r s u v)
      (hermRe p q r s v w) (hermIm p q r s v w)
      (hermRe p q r s w u) (hermIm p q r s w u)
      hfm_u hfm_v hfm_w hfp_u hfp_v hfp_w
      (hfm_re u v) (hfm_im u v) (hfm_re v w) (hfm_im v w) (hfm_re w u) (hfm_im w u)
      (hfp_re u v) (hfp_im u v) (hfp_re v w) (hfp_im v w) (hfp_re w u) (hfp_im w u)
    by_cases hle : potential l (fm u) (fm v) (fm w) ≤ potential l u v w
    · exact ⟨fm u, fm v, fm w, herm1NeutralMap_isNeutral _ _ _ _ u v w, hfm_u, hfm_v, hfm_w, hle⟩
    · have hle_p : potential l (fp u) (fp v) (fp w) ≤ potential l u v w := by
        have hgt : potential l u v w < potential l (fm u) (fm v) (fm w) := not_le.mp hle
        nlinarith only [ha, hb, hgt, hcomb]
      exact ⟨fp u, fp v, fp w, herm1NeutralMap_isNeutral _ _ _ _ u v w, hfp_u, hfp_v, hfp_w, hle_p⟩

/-- Direct `S3` sufficiency from neutral nonnegativity (does not even invoke `C l`). -/
theorem potential_nonneg_of_S3_neutral (l : Couplings) (hS3 : S3 l)
    (hNeut : NeutralSufficient l) (u v w : Doublet) :
    0 ≤ potential l u v w := by
  obtain ⟨u', v', w', hneut, _, _, _, hle⟩ := concave_reduction_to_neutral l hS3 u v w
  exact le_trans (hNeut u' v' w' hneut) hle

/-- Main sector `S3` sufficiency theorem aligned with `MainGoal.S3`, with the external
Buskin–Ivanov neutral sufficiency hypothesis exposed explicitly as `NeutralSufficient l`. -/
theorem sector_S3_of_neutral (l : Couplings) (_hC : C l) (hS3 : S3 l)
    (hNeut : NeutralSufficient l) (u v w : Doublet) :
    0 ≤ potential l u v w :=
  potential_nonneg_of_S3_neutral l hS3 hNeut u v w

/-- Sufficiency in S3 assuming neutral sufficiency on `C`. -/
theorem sectorGoal_S3_of_neutral
    (hNeut : ∀ l : Couplings, C l → NeutralSufficient l) : SectorGoal S3 := by
  intro l hC hS3 u v w
  exact sector_S3_of_neutral l hC hS3 (hNeut l hC) u v w

/-! ## 5. Non-emptiness witness for sector `S3` (strictly outside `S0`, `S1`, `S2`, `S4`, `U`) -/

/-- Concrete integer witness `⟨9, -2, -10, 8, 0⟩` inside `C ∩ S3` with `high = -2 < 0`
and `low = -10 < -9 = -Λ₀` (strictly disjoint from all other five sectors). -/
def witnessS3 : Couplings := ⟨9, -2, -10, 8, 0⟩

theorem C_and_S3_witnessS3 :
    C witnessS3 ∧ S3 witnessS3 ∧ high witnessS3 < 0 ∧
    ¬ S0 witnessS3 ∧ ¬ S1 witnessS3 ∧ ¬ S2 witnessS3 ∧ ¬ S4 witnessS3 ∧ ¬ U witnessS3 := by
  have hrad : radius witnessS3 = 8 := by
    unfold radius witnessS3
    rw [show ((-2 : ℝ) - (-10)) ^ 2 + 0 ^ 2 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlow : low witnessS3 = -10 := by
    unfold low; rw [hrad]; unfold witnessS3; norm_num
  have hhigh : high witnessS3 = -2 := by
    unfold high; rw [hrad]; unfold witnessS3; norm_num
  have hTm : Tminus witnessS3 = -16 := by
    unfold Tminus witnessS3; norm_num
  have hTp : Tplus witnessS3 = -16 := by
    unfold Tplus witnessS3; norm_num
  have hC : C witnessS3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold cond43a witnessS3; norm_num
    · unfold cond43b witnessS3; norm_num
    · unfold cond43c witnessS3; norm_num
    · unfold cond43d; rw [hrad]; unfold witnessS3; norm_num
    · unfold cond43e witnessS3; norm_num
    · intro hact
      exfalso
      have h0 : (0 : ℝ) ≤ |witnessS3.l4| := abs_nonneg _
      have hsq : 0 < Real.sqrt 3 := by positivity
      unfold witnessS3 at hact h0
      nlinarith
    · intro hact
      exfalso
      rw [hTm] at hact
      have h0 : (0 : ℝ) ≤ |3 * (witnessS3.l2 - witnessS3.l1) - Real.sqrt 3 * witnessS3.l4| :=
        abs_nonneg _
      linarith
    · intro hact
      exfalso
      rw [hTp] at hact
      have h0 : (0 : ℝ) ≤ |3 * (witnessS3.l2 - witnessS3.l1) + Real.sqrt 3 * witnessS3.l4| :=
        abs_nonneg _
      linarith
    · intro hact
      exfalso
      unfold witnessS3 at hact
      have h18 : (18 : ℝ) ≤ max 0 (2 * 9) := by norm_num
      linarith
  refine ⟨hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold S3; rw [hhigh]; norm_num
  · rw [hhigh]; norm_num
  · unfold S0 witnessS3; norm_num
  · unfold S1; rw [hlow]; norm_num
  · unfold S2 witnessS3; norm_num
  · unfold S4; rw [hlow]; unfold witnessS3; norm_num
  · unfold U; rw [hhigh]; norm_num

/-- Sector `S3` inside `C` is nonempty (rules out vacuous truth of `sector_S3_of_neutral`). -/
theorem S3_nonempty : ∃ l : Couplings, C l ∧ S3 l :=
  ⟨witnessS3, C_and_S3_witnessS3.1, C_and_S3_witnessS3.2.1⟩

#print axioms A4Proof.isNeutral_isRankLeOne
#print axioms A4Proof.exists_isNeutral_of_rank_le_one
#print axioms A4Proof.neutralSufficient_iff_rankLeOneSufficient
#print axioms A4Proof.edge_nonpos_of_S3
#print axioms A4Proof.edge_concave_endpoint
#print axioms A4Proof.concave_reduction_to_neutral
#print axioms A4Proof.potential_nonneg_of_S3_neutral
#print axioms A4Proof.sector_S3_of_neutral
#print axioms A4Proof.sectorGoal_S3_of_neutral
#print axioms A4Proof.C_and_S3_witnessS3
#print axioms A4Proof.S3_nonempty

end A4Proof
