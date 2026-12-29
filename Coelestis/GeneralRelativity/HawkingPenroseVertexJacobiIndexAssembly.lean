import Coelestis.GeneralRelativity.HawkingPenroseIndexObstruction
import Coelestis.GeneralRelativity.HawkingPenroseTransverse
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Matrix.Normed

/-!
# GR-14 · Index comparison for vertex screen Jacobi fields

The polarized Green identity gives the terminal boundary pairing.
A linear taper bounds the index in the regular case. At a Jacobi
zero, a terminal-slope perturbation gives the negative index.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory Filter Matrix Manifold
open scoped Interval Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {d : ℕ}

/-- The screen Jacobi equation in the parallel-frame convention of
    `vecIndexForm`. The endpoint derivatives are within the closed interval. -/
def PointScreenJacobiEquation (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ)
    (y v : ℝ → Fin d → ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ i,
    HasDerivWithinAt (fun s ↦ y s i) (v t i) (Icc a b) t ∧
    HasDerivWithinAt (fun s ↦ v s i) (-(K t *ᵥ y t) i) (Icc a b) t

private theorem continuousOn_screen_density
    {a b : ℝ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc a b))
    {y v z w : ℝ → Fin d → ℝ}
    (hy : ∀ i, ContinuousOn (fun t ↦ y t i) (Icc a b))
    (hv : ∀ i, ContinuousOn (fun t ↦ v t i) (Icc a b))
    (hz : ∀ i, ContinuousOn (fun t ↦ z t i) (Icc a b))
    (hw : ∀ i, ContinuousOn (fun t ↦ w t i) (Icc a b)) :
    ContinuousOn (fun t ↦ v t ⬝ᵥ w t - (K t *ᵥ y t) ⬝ᵥ z t) (Icc a b) := by
  have hVW : ContinuousOn (fun t ↦ ∑ i, v t i * w t i) (Icc a b) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ (hv i).mul (hw i)
  have hKz : ContinuousOn
      (fun t ↦ ∑ i, (∑ j, K t i j * y t j) * z t i) (Icc a b) := by
    apply continuousOn_finsetSum Finset.univ
    intro i _
    apply ContinuousOn.mul _ (hz i)
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hK)).mul (hy j)
  exact hVW.sub hKz

/-- A pointwise screen Jacobi solution integrates the polarized index density
    to its boundary pairing. This uses only first derivatives of the coordinate
    fields and continuity of the tidal coefficients. -/
theorem hawking_penrose_screen_jacobi_green
    {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc a b))
    {y v z w : ℝ → Fin d → ℝ} (hJacobi : PointScreenJacobiEquation K a b y v)
    (hTest : ∀ t ∈ Icc a b, ∀ i, HasDerivWithinAt (fun s ↦ z s i) (w t i) (Icc a b) t)
    (hTestVelocity : ∀ i, ContinuousOn (fun s ↦ w s i) (Icc a b)) :
    (∫ t in a..b, (v t ⬝ᵥ w t - (K t *ᵥ y t) ⬝ᵥ z t)) =
      v b ⬝ᵥ z b - v a ⬝ᵥ z a := by
  have hY (i : Fin d) : ContinuousOn (fun t ↦ y t i) (Icc a b) :=
    fun t ht ↦ (hJacobi t ht i).1.continuousWithinAt
  have hV (i : Fin d) : ContinuousOn (fun t ↦ v t i) (Icc a b) :=
    fun t ht ↦ (hJacobi t ht i).2.continuousWithinAt
  have hZ (i : Fin d) : ContinuousOn (fun t ↦ z t i) (Icc a b) :=
    fun t ht ↦ (hTest t ht i).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · exact continuousOn_finsetSum _ fun i _ ↦ (hV i).mul (hZ i)
  · intro t ht
    have hDeriv (i : Fin d) :
        HasDerivAt (fun s ↦ v s i * z s i)
          (-(K t *ᵥ y t) i * z t i + v t i * w t i) t :=
      (((hJacobi t (Ioo_subset_Icc_self ht) i).2).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).mul
        ((hTest t (Ioo_subset_Icc_self ht) i).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hSum : HasDerivAt (fun s ↦ ∑ i, v s i * z s i)
        (∑ i, (-(K t *ᵥ y t) i * z t i + v t i * w t i)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hDeriv i)
    have hDensity : (v t ⬝ᵥ w t - (K t *ᵥ y t) ⬝ᵥ z t) =
        ∑ i, (-(K t *ᵥ y t) i * z t i + v t i * w t i) := by
      change (∑ i, v t i * w t i) - (∑ i, (K t *ᵥ y t) i * z t i) = _
      rw [Finset.sum_add_distrib]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    rw [hDensity]
    exact hSum
  · exact (continuousOn_screen_density hK hY hV hZ hTestVelocity).intervalIntegrable_of_Icc hab

private theorem jacobi_closed_piece
    {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hDeriv : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hG : ContinuousOn g (Icc a b)) : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 f (Icc a b) := by
  apply contMDiffOn_iff_contDiffOn.2
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2 ⟨?_, ?_⟩
  · exact fun t ht ↦ (hDeriv t ht).differentiableWithinAt
  · exact hG.congr fun t ht ↦ (hDeriv t ht).derivWithin (uniqueDiffOn_Icc hab t ht)

private theorem jacobi_splice_admissible
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {f g f' g' : ℝ → ℝ}
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hG : ∀ t ∈ Icc b c, HasDerivWithinAt g (g' t) (Icc b c) t)
    (hF' : ContinuousOn f' (Icc a b)) (hG' : ContinuousOn g' (Icc b c))
    (hStart : f a = 0) (hJoin : f b = g b) (hEnd : g c = 0) :
    JacobiAdmissibleVariation a c (fun t ↦ if t ≤ b then f t else g t)
      (fun t ↦ if t ≤ b then f' t else g' t) ∧
    IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ if t ≤ b then f t else g t) a c := by
  classical
  have hfCont := fun t ht ↦ (hF t ht).continuousWithinAt
  have hgCont := fun t ht ↦ (hG t ht).continuousWithinAt
  constructor
  · refine ⟨jacobi_continuousOn_ite_le hab.le hbc.le hfCont hgCont hJoin,
      (if_pos hab.le).trans hStart, (if_neg (not_le.2 hbc)).trans hEnd, ⟨{b}, ?_⟩, ?_⟩
    · intro t ht hBreak
      have htb : t ≠ b := by simpa using hBreak
      rcases lt_or_gt_of_ne htb with hlt | hgt
      · have hI := Icc_mem_nhds ht.1 hlt
        have hD := (hF t ⟨ht.1.le, hlt.le⟩).hasDerivAt hI
        have hC := (hF' t ⟨ht.1.le, hlt.le⟩).continuousAt hI
        refine ⟨?_, hC.congr ?_⟩
        · simpa only [if_pos hlt.le] using jacobi_hasDerivAt_ite_of_lt (g := g) hlt hD
        · filter_upwards [Iio_mem_nhds hlt] with s hs
          exact (if_pos (le_of_lt (mem_Iio.1 hs))).symm
      · have hI := Icc_mem_nhds hgt ht.2
        have hD := (hG t ⟨hgt.le, ht.2.le⟩).hasDerivAt hI
        have hC := (hG' t ⟨hgt.le, ht.2.le⟩).continuousAt hI
        refine ⟨?_, hC.congr ?_⟩
        · simpa only [if_neg (not_le.2 hgt)] using jacobi_hasDerivAt_ite_of_gt (f := f) hgt hD
        · filter_upwards [Ioi_mem_nhds hgt] with s hs
          exact (if_neg (not_le.2 (mem_Ioi.1 hs))).symm
    · obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'
      obtain ⟨n, hn⟩ := isCompact_Icc.exists_bound_of_continuousOn hG'
      refine ⟨max m n, fun t ht ↦ ?_⟩
      change |if t ≤ b then f' t else g' t| ≤ max m n
      by_cases ht' : t ≤ b
      · rw [if_pos ht', ← Real.norm_eq_abs]
        exact (hm t ⟨ht.1, ht'⟩).trans (le_max_left _ _)
      · rw [if_neg ht', ← Real.norm_eq_abs]
        exact (hn t ⟨le_of_not_ge ht', ht.2⟩).trans (le_max_right _ _)
  · have hLeft := (jacobi_closed_piece hab hF hF').isPiecewiseContMDiffOn
    have hRight := (jacobi_closed_piece hbc hG hG').isPiecewiseContMDiffOn
    refine (hLeft.congr (fun t ht ↦ (if_pos ht.2).symm)).union
      (hRight.congr (fun t ht ↦ ?_))
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      simp only [le_rfl, if_true]
      exact hJoin.symm
    · exact (if_neg (not_le.2 hlt)).symm

/-- The trace of the endpoint derivative of normalized vertex Jacobi columns
    bounds the sum of the fixed-endpoint indices after linear tapering.
    A negative trace therefore gives a negative test on each sufficiently
    long continuation with nonnegative screen Ricci trace. -/
theorem hawking_penrose_negative_screen_index_of_jacobi_trace
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc 0 b))
    {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation K 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (hNormalized : ∀ i, Y i a = Pi.single i 1)
    (hRicci : ∀ t ∈ Icc a b, 0 ≤ trace (K t))
    (hTime : (∑ i, U i a i) + (d : ℝ) / (b - a) < 0) :
    ∃ η η' : ℝ → Fin d → ℝ, VecAdmissibleVariation 0 b η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b) ∧
      vecIndexForm K 0 b η η' < 0 := by
  classical
  let f (t : ℝ) := (b - t) / (b - a)
  let r := -(1 : ℝ) / (b - a)
  let E (i : Fin d) (t : ℝ) : Fin d → ℝ := Pi.single i (f t)
  let E' (i : Fin d) (_ : ℝ) : Fin d → ℝ := Pi.single i r
  let η (i : Fin d) (t : ℝ) := if t ≤ a then Y i t else E i t
  let η' (i : Fin d) (t : ℝ) := if t ≤ a then U i t else E' i t
  have hL : 0 < b - a := sub_pos.2 hab
  have hFa : f a = 1 := div_self hL.ne'
  have hFb : f b = 0 := by simp [f]
  have hF (t : ℝ) : HasDerivAt f r t := by
    have hSub : HasDerivAt (fun u : ℝ ↦ b - u) (-1 : ℝ) t := (hasDerivAt_id t).const_sub b
    exact hSub.div_const (b - a)
  have hE (i j : Fin d) (t : ℝ) : HasDerivAt (fun s ↦ E i s j) (E' i t j) t := by
    by_cases h : j = i
    · subst j
      simpa only [E, E', Pi.single_eq_same] using hF t
    · simpa only [E, E', Pi.single_eq_of_ne h] using hasDerivAt_const t (0 : ℝ)
  have hY (i j : Fin d) : ContinuousOn (fun t ↦ Y i t j) (Icc 0 a) :=
    fun t ht ↦ (hJacobi i t ht j).1.continuousWithinAt
  have hU (i j : Fin d) : ContinuousOn (fun t ↦ U i t j) (Icc 0 a) :=
    fun t ht ↦ (hJacobi i t ht j).2.continuousWithinAt
  have hTests (i j : Fin d) :
      JacobiAdmissibleVariation 0 b (fun t ↦ η i t j) (fun t ↦ η' i t j) ∧
      IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η i t j) 0 b := by
    have h := jacobi_splice_admissible ha hab
      (fun t ht ↦ (hJacobi i t ht j).1)
      (fun t _ ↦ (hE i j t).hasDerivWithinAt)
      (hU i j) (by exact continuousOn_const)
      (by rw [hVertex i]; rfl)
      (by rw [hNormalized i]; simp only [E, hFa])
      (by simp [E, hFb])
    have hη : (fun t ↦ η i t j) = (fun t ↦ if t ≤ a then Y i t j else E i t j) := by
      funext t
      by_cases ht : t ≤ a <;> simp [η, ht]
    have hη' : (fun t ↦ η' i t j) = (fun t ↦ if t ≤ a then U i t j else E' i t j) := by
      funext t
      by_cases ht : t ≤ a <;> simp [η', ht]
    rw [hη, hη']
    exact h
  let F (i : Fin d) (t : ℝ) := U i t ⬝ᵥ U i t - (K t *ᵥ Y i t) ⬝ᵥ Y i t
  let G (i : Fin d) (t : ℝ) := E' i t ⬝ᵥ E' i t - (K t *ᵥ E i t) ⬝ᵥ E i t
  have hKLeft := hK.mono (Icc_subset_Icc_right hab.le)
  have hKRight := hK.mono (Icc_subset_Icc_left ha.le)
  have hFcont (i : Fin d) : ContinuousOn (F i) (Icc 0 a) :=
    continuousOn_screen_density hKLeft (hY i) (hU i) (hY i) (hU i)
  have hGcont (i : Fin d) : ContinuousOn (G i) (Icc a b) := by
    have hEC (j : Fin d) : ContinuousOn (fun t ↦ E i t j) (Icc a b) :=
      fun t _ ↦ (hE i j t).continuousAt.continuousWithinAt
    exact continuousOn_screen_density hKRight hEC (fun _ ↦ continuousOn_const) hEC
      (fun _ ↦ continuousOn_const)
  have hPrefix (i : Fin d) : (∫ t in (0 : ℝ)..a, F i t) = U i a i := by
    change (∫ t in (0 : ℝ)..a, (U i t ⬝ᵥ U i t - (K t *ᵥ Y i t) ⬝ᵥ Y i t)) = _
    rw [hawking_penrose_screen_jacobi_green ha.le hKLeft
      (hJacobi i) (fun t ht j ↦ (hJacobi i t ht j).1) (hU i)]
    rw [hVertex i, hNormalized i, dotProduct_zero, sub_zero, dotProduct_single_one]
  have hIntegral (i : Fin d) : vecIndexForm K 0 b (η i) (η' i) =
      U i a i + ∫ t in a..b, G i t := by
    let D (t : ℝ) := if t ≤ a then F i t else G i t
    change (∫ t in (0 : ℝ)..b, (η' i t ⬝ᵥ η' i t - (K t *ᵥ η i t) ⬝ᵥ η i t)) = _
    have hD : (fun t ↦ η' i t ⬝ᵥ η' i t - (K t *ᵥ η i t) ⬝ᵥ η i t) = D := by
      funext t
      by_cases h : t ≤ a <;> simp [η', η, D, F, G, h]
    rw [hD]
    have hDLeft : IntervalIntegrable D volume 0 a :=
      ((hFcont i).congr (show EqOn D (F i) (Icc 0 a) from fun t ht ↦ if_pos ht.2)).intervalIntegrable_of_Icc ha.le
    have hDRight : IntervalIntegrable D volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      exact ((hGcont i).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun t ht ↦ (if_neg (not_le.2 ht.1)).symm) measurableSet_Ioc
    have hLeft : (∫ t in (0 : ℝ)..a, D t) = ∫ t in (0 : ℝ)..a, F i t := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le ha.le]
      exact fun t ht ↦ if_pos ht.2
    have hRight : (∫ t in a..b, D t) = ∫ t in a..b, G i t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab.le
      exact fun t ht ↦ if_neg (not_le.2 ht.1)
    calc
      (∫ t in (0 : ℝ)..b, D t) =
          (∫ t in (0 : ℝ)..a, D t) + ∫ t in a..b, D t :=
        (intervalIntegral.integral_add_adjacent_intervals hDLeft hDRight).symm
      _ = _ := by rw [hLeft, hRight, hPrefix]
  have hTailDensity (i : Fin d) (t : ℝ) :
      G i t = r ^ 2 - (f t) ^ 2 * K t i i := by
    simp only [G, E, E', dotProduct_single, Pi.single_eq_same, Matrix.mulVec_single,
      Pi.smul_apply, Matrix.col_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring
  have hTailSum (t : ℝ) (ht : t ∈ Icc a b) :
      ∑ i, G i t ≤ (d : ℝ) * r ^ 2 := by
    have hExact : ∑ i, G i t = (d : ℝ) * r ^ 2 - (f t) ^ 2 * trace (K t) := by
      simp only [hTailDensity, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
    rw [hExact]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) (hRicci t ht))
  have hGint (i : Fin d) : IntervalIntegrable (G i) volume a b :=
    (hGcont i).intervalIntegrable_of_Icc hab.le
  have hBound : (∑ i, ∫ t in a..b, G i t) ≤ (d : ℝ) / (b - a) := by
    rw [← intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ ↦ hGint i)]
    calc
      _ ≤ ∫ _ in a..b, (d : ℝ) * r ^ 2 :=
        intervalIntegral.integral_mono_on hab.le
          ((continuousOn_finsetSum _ fun i _ ↦ hGcont i).intervalIntegrable_of_Icc hab.le)
          (intervalIntegrable_const) hTailSum
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp [r]
        field_simp [hL.ne']
        <;> ring
  have hSumIndex : ∑ i, vecIndexForm K 0 b (η i) (η' i) < 0 := by
    simp only [hIntegral, Finset.sum_add_distrib]
    exact (add_le_add_right hBound _).trans_lt hTime
  have hNeg : ∃ i, vecIndexForm K 0 b (η i) (η' i) < 0 := by
    by_contra! hNonnegative
    exact hSumIndex.not_ge (Finset.sum_nonneg fun i _ ↦ hNonnegative i)
  obtain ⟨i, hi⟩ := hNeg
  exact ⟨η i, η' i, fun j ↦ (hTests i j).1, fun j ↦ (hTests i j).2, hi⟩

/-- A negative normalized vertex trace gives an explicit finite comparison
    time, without an immersion of a cut at the matching parameter. -/
theorem hawking_penrose_exists_negative_screen_index_of_jacobi_trace
    {a : ℝ} (ha : 0 < a)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : Continuous K)
    {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation K 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (hNormalized : ∀ i, Y i a = Pi.single i 1)
    (hRicci : ∀ t, a ≤ t → 0 ≤ trace (K t))
    (hNegative : (∑ i, U i a i) < 0) :
    ∃ b > a, ∃ η η' : ℝ → Fin d → ℝ, VecAdmissibleVariation 0 b η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b) ∧
      vecIndexForm K 0 b η η' < 0 := by
  let θ := ∑ i, U i a i
  have hθ : 0 < -θ := neg_pos.2 hNegative
  let b := a + ((d : ℝ) / (-θ) + 1)
  have hPos : 0 < (d : ℝ) / (-θ) + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hθ.le) zero_lt_one
  have hab : a < b := lt_add_of_pos_right a hPos
  have hLen : b - a = (d : ℝ) / (-θ) + 1 := by dsimp [b]; ring
  have hBound : (d : ℝ) / (b - a) < -θ := by
    apply (div_lt_iff₀ (sub_pos.2 hab)).2
    rw [hLen, mul_add, mul_div_cancel₀ _ hθ.ne', mul_one]
    exact lt_add_of_pos_right _ hθ
  exact ⟨b, hab, hawking_penrose_negative_screen_index_of_jacobi_trace ha hab hK.continuousOn
    hJacobi hVertex hNormalized (fun t ht ↦ hRicci t ht.1) (by dsimp [θ] at hBound; linarith)⟩

private theorem integral_screen_splice_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 a)) :
    (∫ t in (0 : ℝ)..b, if t ≤ a then f t else 0) = ∫ t in (0 : ℝ)..a, f t := by
  let D (t : ℝ) := if t ≤ a then f t else 0
  have hLeft : IntervalIntegrable D volume 0 a :=
    (hf.congr (show EqOn D f (Icc 0 a) from fun t ht ↦ if_pos ht.2)).intervalIntegrable_of_Icc ha
  have hRight : IntervalIntegrable D volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hZero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioc a b) volume :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact hZero.congr_fun (fun t ht ↦ (if_neg (not_le.2 ht.1)).symm) measurableSet_Ioc
  have hL : (∫ t in (0 : ℝ)..a, D t) = ∫ t in (0 : ℝ)..a, f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    exact fun t ht ↦ if_pos ht.2
  have hR : (∫ t in a..b, D t) = 0 := by
    calc
      _ = ∫ _ in a..b, (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le hab (fun t ht ↦ if_neg (not_le.2 ht.1))
      _ = 0 := intervalIntegral.integral_zero
  change (∫ t in (0 : ℝ)..b, D t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hLeft hRight, hL, hR, add_zero]

private theorem screen_polarized_symm {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = A) (u w : Fin d → ℝ) :
    (A *ᵥ u) ⬝ᵥ w = (A *ᵥ w) ⬝ᵥ u := by
  calc
    _ = w ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
    _ = (w ᵥ* A) ⬝ᵥ u := dotProduct_mulVec _ _ _
    _ = _ := by rw [← mulVec_transpose, hA]

private theorem screen_quadratic_sub (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ = A) (u v z w : Fin d → ℝ) (ε : ℝ) :
    ((v - ε • w) ⬝ᵥ (v - ε • w) -
      (A *ᵥ (u - ε • z)) ⬝ᵥ (u - ε • z)) =
      (v ⬝ᵥ v - (A *ᵥ u) ⬝ᵥ u) - 2 * ε * (v ⬝ᵥ w - (A *ᵥ u) ⬝ᵥ z) +
        ε ^ 2 * (w ⬝ᵥ w - (A *ᵥ z) ⬝ᵥ z) := by
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm w v, screen_polarized_symm hA z u]
  ring

/-- A vertex screen Jacobi field with a transverse zero produces a negative
    fixed-endpoint index on every longer window. The derivative at the hit is
    required to be nonzero. No scalar decoupling of the tidal matrix is assumed. -/
theorem hawking_penrose_negative_screen_index_beyond_jacobi_zero
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc 0 b))
    (hSymm : ∀ t, (K t)ᵀ = K t)
    {y v : ℝ → Fin d → ℝ} (hJacobi : PointScreenJacobiEquation K 0 a y v)
    (hVertex : y 0 = 0) (hZero : y a = 0) (hSlope : v a ≠ 0) :
    ∃ η η' : ℝ → Fin d → ℝ, VecAdmissibleVariation 0 b η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b) ∧
      vecIndexForm K 0 b η η' < 0 := by
  classical
  let φ (t : ℝ) := t * (b - t)
  let φ' (t : ℝ) := b - 2 * t
  let z (t : ℝ) : Fin d → ℝ := φ t • v a
  let w (t : ℝ) : Fin d → ℝ := φ' t • v a
  let Y (t : ℝ) := if t ≤ a then y t else 0
  let U (t : ℝ) := if t ≤ a then v t else 0
  have hφ (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have hsub : HasDerivAt (fun u : ℝ ↦ b - u) (-1) t := hid.const_sub b
    convert hid.mul hsub using 1
    dsimp [φ']
    ring
  have hZW (t : ℝ) (i : Fin d) : HasDerivAt (fun s ↦ z s i) (w t i) t := by
    simpa only [z, w, Pi.smul_apply, smul_eq_mul] using (hφ t).mul_const (v a i)
  have hW (i : Fin d) : Continuous (fun t ↦ w t i) := by
    change Continuous (fun t : ℝ ↦ (b - 2 * t) * v a i)
    fun_prop
  have hZ (i : Fin d) : Continuous (fun t ↦ z t i) :=
    continuous_iff_continuousAt.2 fun t ↦ (hZW t i).continuousAt
  have hY (i : Fin d) : ContinuousOn (fun t ↦ y t i) (Icc 0 a) :=
    fun t ht ↦ (hJacobi t ht i).1.continuousWithinAt
  have hV (i : Fin d) : ContinuousOn (fun t ↦ v t i) (Icc 0 a) :=
    fun t ht ↦ (hJacobi t ht i).2.continuousWithinAt
  have hKLeft := hK.mono (Icc_subset_Icc_right hab.le)
  let P (t : ℝ) := U t ⬝ᵥ U t - (K t *ᵥ Y t) ⬝ᵥ Y t
  let Q (t : ℝ) := U t ⬝ᵥ w t - (K t *ᵥ Y t) ⬝ᵥ z t
  let R (t : ℝ) := w t ⬝ᵥ w t - (K t *ᵥ z t) ⬝ᵥ z t
  have hP : P = fun t ↦ if t ≤ a then v t ⬝ᵥ v t - (K t *ᵥ y t) ⬝ᵥ y t else 0 := by
    funext t
    by_cases ht : t ≤ a <;> simp [P, U, Y, ht]
  have hQ : Q = fun t ↦ if t ≤ a then v t ⬝ᵥ w t - (K t *ᵥ y t) ⬝ᵥ z t else 0 := by
    funext t
    by_cases ht : t ≤ a <;> simp [Q, U, Y, ht]
  have hPcont := continuousOn_screen_density hKLeft hY hV hY hV
  have hQcont := continuousOn_screen_density hKLeft hY hV
    (fun i ↦ (hZ i).continuousOn) (fun i ↦ (hW i).continuousOn)
  have hRcont : ContinuousOn R (Icc 0 b) := continuousOn_screen_density hK
    (fun i ↦ (hZ i).continuousOn) (fun i ↦ (hW i).continuousOn)
    (fun i ↦ (hZ i).continuousOn) (fun i ↦ (hW i).continuousOn)
  have hPint : IntervalIntegrable P volume 0 b := by
    rw [hP]
    exact jacobi_intervalIntegrable_ite_le ha.le hab.le hPcont continuousOn_const
  have hQint : IntervalIntegrable Q volume 0 b := by
    rw [hQ]
    exact jacobi_intervalIntegrable_ite_le ha.le hab.le hQcont continuousOn_const
  have hRint : IntervalIntegrable R volume 0 b :=
    hRcont.intervalIntegrable_of_Icc (ha.le.trans hab.le)
  have hPzero : (∫ t in (0 : ℝ)..b, P t) = 0 := by
    rw [hP, integral_screen_splice_zero ha.le hab.le hPcont,
      hawking_penrose_screen_jacobi_green ha.le hKLeft hJacobi
        (fun t ht i ↦ (hJacobi t ht i).1) hV]
    simp only [hZero, hVertex, dotProduct_zero, sub_zero]
  have hQpos : 0 < ∫ t in (0 : ℝ)..b, Q t := by
    rw [hQ, integral_screen_splice_zero ha.le hab.le hQcont,
      hawking_penrose_screen_jacobi_green ha.le hKLeft hJacobi
        (fun t _ i ↦ (hZW t i).hasDerivWithinAt) (fun i ↦ (hW i).continuousOn)]
    have hz0 : z 0 = 0 := by simp [z, φ]
    rw [hz0, dotProduct_zero, sub_zero]
    change 0 < v a ⬝ᵥ (φ a • v a)
    rw [dotProduct_smul, smul_eq_mul]
    refine mul_pos (mul_pos ha (sub_pos.2 hab)) ?_
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v a i))
      (Ne.symm fun h ↦ hSlope (dotProduct_self_eq_zero.1 h))
  let ε := (∫ t in (0 : ℝ)..b, Q t) / (|∫ t in (0 : ℝ)..b, R t| + 1)
  have hε : 0 < ε := div_pos hQpos (by positivity)
  have hεBound : ε * (∫ t in (0 : ℝ)..b, R t) < ∫ t in (0 : ℝ)..b, Q t := by
    calc
      _ ≤ ε * |∫ t in (0 : ℝ)..b, R t| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
      _ < ε * (|∫ t in (0 : ℝ)..b, R t| + 1) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hε
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let η (t : ℝ) := Y t - ε • z t
  let η' (t : ℝ) := U t - ε • w t
  have hTest (i : Fin d) :
      JacobiAdmissibleVariation 0 b (fun t ↦ η t i) (fun t ↦ η' t i) ∧
      IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b := by
    have he0 : z 0 = 0 := by simp [z, φ]
    have heb : z b = 0 := by simp [z, φ]
    have hp := jacobi_splice_admissible ha hab
      (f := fun t ↦ y t i - ε * z t i) (g := fun t ↦ 0 - ε * z t i)
      (f' := fun t ↦ v t i - ε * w t i) (g' := fun t ↦ 0 - ε * w t i)
      (fun t ht ↦ (hJacobi t ht i).1.sub (((hZW t i).const_mul ε).hasDerivWithinAt))
      (fun t _ ↦ ((hasDerivAt_const t (0 : ℝ)).sub ((hZW t i).const_mul ε)).hasDerivWithinAt)
      ((hV i).sub (continuous_const.mul (hW i)).continuousOn)
      ((continuous_const.sub (continuous_const.mul (hW i))).continuousOn)
      (by simp [hVertex, he0]) (by simp [hZero]) (by simp [heb])
    have hJoin (f : ℝ → Fin d → ℝ) (g : ℝ → Fin d → ℝ) :
        (fun t ↦ ((if t ≤ a then f t else 0) - ε • g t) i) =
          (fun t ↦ if t ≤ a then f t i - ε * g t i else 0 - ε * g t i) := by
      funext t
      by_cases ht : t ≤ a <;> simp [ht]
    simpa only [η, η', Y, U, hJoin] using hp
  refine ⟨η, η', fun i ↦ (hTest i).1, fun i ↦ (hTest i).2, ?_⟩
  have hDensity (t : ℝ) :
      η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t =
        P t - (2 * ε) * Q t + ε ^ 2 * R t := screen_quadratic_sub (K t) (hSymm t)
          (Y t) (U t) (z t) (w t) ε
  unfold vecIndexForm
  simp_rw [hDensity]
  rw [intervalIntegral.integral_add (hPint.sub (hQint.const_mul _)) (hRint.const_mul _),
    intervalIntegral.integral_sub hPint (hQint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hPzero]
  have hn := mul_neg_of_pos_of_neg hε (show
    ε * (∫ t in (0 : ℝ)..b, R t) - 2 * (∫ t in (0 : ℝ)..b, Q t) < 0 by linarith)
  nlinarith

open scoped Matrix.Norms.Operator in
/-- A screen Jacobi solution with zero terminal value and slope vanishes.
    The proof reverses time and applies a Grönwall bound to the coupled
    first-order system; continuity of the matrix suffices. -/
theorem hawking_penrose_screen_jacobi_zero_of_terminal_data
    {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc a b))
    {y v : ℝ → Fin d → ℝ} (hJacobi : PointScreenJacobiEquation K a b y v)
    (hy : y b = 0) (hv : v b = 0) :
    ∀ t ∈ Icc a b, y t = 0 ∧ v t = 0 := by
  let L := b - a
  let τ (s : ℝ) := b - s
  let f (s : ℝ) := (y (τ s), v (τ s))
  let f' (s : ℝ) := (-v (τ s), K (τ s) *ᵥ y (τ s))
  have hMap : MapsTo τ (Icc 0 L) (Icc a b) := by
    intro s hs
    exact ⟨by dsimp [τ]; linarith [hs.2, show L = b - a from rfl],
      by dsimp [τ]; linarith [hs.1]⟩
  have hY (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt y (v t) (Icc a b) t :=
    hasDerivWithinAt_pi.2 fun i ↦ (hJacobi t ht i).1
  have hV (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt v (-(K t *ᵥ y t)) (Icc a b) t :=
    hasDerivWithinAt_pi.2 fun i ↦ (hJacobi t ht i).2
  have hFD (s : ℝ) (hs : s ∈ Icc 0 L) : HasDerivWithinAt f (f' s) (Icc 0 L) s := by
    have hτ : HasDerivWithinAt τ (-1 : ℝ) (Icc 0 L) s :=
      ((hasDerivAt_id s).const_sub b).hasDerivWithinAt
    have hyτ := (hY (τ s) (hMap hs)).scomp s hτ hMap
    have hvτ := (hV (τ s) (hMap hs)).scomp s hτ hMap
    simpa only [f, f', Function.comp_def, neg_one_smul, neg_neg] using hyτ.prodMk hvτ
  have hFC : ContinuousOn f (Icc 0 L) := fun s hs ↦ (hFD s hs).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  let B := max 1 C
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hFDRight (s : ℝ) (hs : s ∈ Ico 0 L) : HasDerivWithinAt f (f' s) (Ici s) s := by
    apply (hFD s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hs.2))) fun t ht ↦
      ⟨hs.1.trans ht.1, ht.2⟩
  have hBound (s : ℝ) (hs : s ∈ Ico 0 L) : ‖f' s‖ ≤ B * ‖f s‖ := by
    apply norm_prod_le_iff.2
    constructor
    · change ‖-v (τ s)‖ ≤ B * ‖f s‖
      rw [norm_neg]
      exact (norm_snd_le (f s)).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · change ‖K (τ s) *ᵥ y (τ s)‖ ≤ B * ‖f s‖
      apply (Matrix.linfty_opNorm_mulVec _ _).trans
      exact mul_le_mul ((hC _ (hMap ⟨hs.1, hs.2.le⟩)).trans (le_max_right _ _))
        (norm_fst_le (f s)) (norm_nonneg _) hB
  have hInitial : f 0 = 0 := by simp [f, τ, hy, hv]
  have hVanishing := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hFC hFDRight hInitial hBound
  intro t ht
  have hs : b - t ∈ Icc (0 : ℝ) L := ⟨sub_nonneg.2 ht.2, sub_le_sub_left ht.1 _⟩
  have hValue := hVanishing (b - t) hs
  change (y (b - (b - t)), v (b - (b - t))) = (0, 0) at hValue
  rw [show b - (b - t) = t by ring] at hValue
  exact Prod.mk.inj hValue

/-- A nontrivial initial angular derivative cannot vanish again at a
    zero of the corresponding screen Jacobi field. -/
theorem hawking_penrose_screen_jacobi_slope_ne_zero_at_hit
    {a : ℝ} (ha : 0 ≤ a)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc 0 a))
    {y v : ℝ → Fin d → ℝ} (hJacobi : PointScreenJacobiEquation K 0 a y v)
    (hAngular : v 0 ≠ 0) (hHit : y a = 0) : v a ≠ 0 := by
  intro hSlope
  exact hAngular ((hawking_penrose_screen_jacobi_zero_of_terminal_data
    ha hK hJacobi hHit hSlope) 0 (left_mem_Icc.2 ha)).2

/-- A nonzero kernel vector of the vertex Jacobi matrix gives a negative
    index beyond the hit. Its slope at the hit is forced to be nonzero
    by uniqueness, using the initial angular derivatives of the columns. -/
theorem hawking_penrose_negative_screen_index_of_vertex_jacobi_kernel
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc 0 b))
    (hSymm : ∀ t, (K t)ᵀ = K t)
    {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation K 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (hAngular : ∀ i, U i 0 = Pi.single i 1)
    (hKernel : ∃ c : Fin d → ℝ, c ≠ 0 ∧
      ((Matrix.of (fun j i ↦ Y i a j)) *ᵥ c) = 0) :
    ∃ η η' : ℝ → Fin d → ℝ, VecAdmissibleVariation 0 b η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b) ∧
      vecIndexForm K 0 b η η' < 0 := by
  classical
  obtain ⟨c, hc, hKernel⟩ := hKernel
  let y (t : ℝ) := ∑ i, c i • Y i t
  let v (t : ℝ) := ∑ i, c i • U i t
  have hEquation : PointScreenJacobiEquation K 0 a y v := by
    intro t ht j
    have hLinear : K t *ᵥ y t = ∑ i, c i • (K t *ᵥ Y i t) := by
      simpa only [y, Matrix.mulVecLin_apply, map_smul] using
        map_sum (K t).mulVecLin (fun i ↦ c i • Y i t) Finset.univ
    constructor
    · simpa only [y, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        HasDerivWithinAt.fun_sum (u := Finset.univ)
          (fun i _ ↦ ((hJacobi i t ht j).1).const_mul (c i))
    · have hD := HasDerivWithinAt.fun_sum (u := Finset.univ)
        (fun i _ ↦ ((hJacobi i t ht j).2).const_mul (c i))
      simpa only [v, hLinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] using hD
  have hStart : y 0 = 0 := by simp [y, hVertex]
  have hVelStart : v 0 = c := by
    ext j
    simp only [v, hAngular, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hHit : y a = 0 := by
    have hApply : y a = (Matrix.of (fun j i ↦ Y i a j)) *ᵥ c := by
      ext j
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact hApply.trans hKernel
  have hSlope := hawking_penrose_screen_jacobi_slope_ne_zero_at_hit ha.le
    (hK.mono (Icc_subset_Icc_right hab.le)) hEquation (hVelStart.symm ▸ hc) hHit
  exact hawking_penrose_negative_screen_index_beyond_jacobi_zero
    ha hab hK hSymm hEquation hStart hHit hSlope

/-- Normalize genuine vertex columns by right multiplication with the
    inverse of their value at the observation time. The normalized slope
    trace is the trace of the slope matrix multiplied by that same inverse. -/
theorem hawking_penrose_normalize_vertex_screen_jacobi
    {a : ℝ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ} {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation K 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hInv : (Matrix.of (fun j i ↦ Y i a j)) * R = 1) :
    ∃ A B : Fin d → ℝ → Fin d → ℝ,
      (∀ i, PointScreenJacobiEquation K 0 a (A i) (B i)) ∧
      (∀ i, A i 0 = 0) ∧ (∀ i, A i a = Pi.single i 1) ∧
      (∑ i, B i a i) = Matrix.trace ((Matrix.of (fun j i ↦ U i a j)) * R) := by
  classical
  let A (i : Fin d) (t : ℝ) := ∑ j, R j i • Y j t
  let B (i : Fin d) (t : ℝ) := ∑ j, R j i • U j t
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro i t ht j
    have hLinear : K t *ᵥ A i t = ∑ m, R m i • (K t *ᵥ Y m t) := by
      simpa only [A, Matrix.mulVecLin_apply, map_smul] using
        map_sum (K t).mulVecLin (fun m ↦ R m i • Y m t) Finset.univ
    constructor
    · simpa only [A, B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        HasDerivWithinAt.fun_sum (u := Finset.univ)
          (fun m _ ↦ ((hJacobi m t ht j).1).const_mul (R m i))
    · have hD := HasDerivWithinAt.fun_sum (u := Finset.univ)
        (fun m _ ↦ ((hJacobi m t ht j).2).const_mul (R m i))
      simpa only [B, hLinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] using hD
  · intro i
    simp [A, hVertex]
  · intro i
    funext j
    have hEntry := congrFun (congrFun hInv j) i
    simp only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (∑ m, R m i * Y m a j) = ((Matrix.of (fun j i ↦ Y i a j)) * R) j i by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    rw [hEntry, Matrix.one_apply]
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj, hj]
  · simp only [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end Coelestis.GeneralRelativity
