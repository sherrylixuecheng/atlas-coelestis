import Mathlib

/-!
# Velocity cutoff exhaustion with a polynomial weight (PL-16)

A fixed smooth bump is dilated with increasing velocity radius. Multiplying it
by the squared velocity weight gives compactly supported weights that converge
pointwise and have a uniform gradient bound relative to the full weight.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter
open scoped Topology

/-- The velocity weight in the unit-period coordinates, with physical velocity `r v`. -/
noncomputable def landauUnitVelocityWeight {d : ℕ} (r : ℝ) (L : ℕ) (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ i, (r * v i) ^ 2) ^ L

/-- A compactly supported cutoff sequence for the full velocity weight, with one
uniform relative derivative bound for the entire sequence. -/
theorem landauVelocityCutoffs_exists {d : ℕ} (r : ℝ) (L : ℕ) :
    ∃ (M : ℝ) (w : ℕ → (Fin d → ℝ) → ℝ), 0 ≤ M ∧
      (∀ n, ContDiff ℝ 1 (w n)) ∧
      (∀ n, ∃ R : ℝ, ∀ v, R < ‖v‖ → w n v = 0) ∧
      (∀ n v, 0 ≤ w n v ∧ w n v ≤ landauUnitVelocityWeight r L v ^ 2) ∧
      (∀ v, Tendsto (fun n => w n v) atTop (𝓝 (landauUnitVelocityWeight r L v ^ 2))) ∧
      ∀ n v a, ‖fderiv ℝ (w n) v a‖ ≤ M * landauUnitVelocityWeight r L v ^ 2 * ‖a‖ := by
  classical
  let bump : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let chi (n : ℕ) (v : Fin d → ℝ) := bump (c n • v)
  let A (v : Fin d → ℝ) := 1 + ∑ i, (r * v i) ^ 2
  let W (v : Fin d → ℝ) := A v ^ L
  have hApos (v : Fin d → ℝ) : 0 < A v := by dsimp [A]; positivity
  have hW (v : Fin d → ℝ) : W v = landauUnitVelocityWeight r L v ^ 2 := by
    rw [landauUnitVelocityWeight, ← pow_mul, mul_comm L 2, pow_mul, Real.sq_sqrt (hApos v).le]
  have hAnn (v : Fin d → ℝ) : 0 ≤ W v := pow_nonneg (hApos v).le L
  have hAcd : ContDiff ℝ 1 A := by dsimp [A]; fun_prop
  have hWcd : ContDiff ℝ 1 W := hAcd.pow L
  have hcpos (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hcle (n : ℕ) : c n ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hchicd (n : ℕ) : ContDiff ℝ 1 (chi n) :=
    bump.contDiff.comp (contDiff_id.const_smul (c n))
  obtain ⟨P, hP⟩ :=
    (bump.contDiff.continuous_fderiv (n := 1) one_ne_zero).bounded_above_of_compact_support
      (bump.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hPnn : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hchiBound (n : ℕ) (v a : Fin d → ℝ) : ‖fderiv ℝ (chi n) v a‖ ≤ P * ‖a‖ := by
    have hscale : HasFDerivAt (fun v : Fin d → ℝ => c n • v)
        (c n • ContinuousLinearMap.id ℝ (Fin d → ℝ)) v :=
      (hasFDerivAt_id v).const_smul (c n)
    have hb := ((bump.contDiff.differentiable (n := 1) one_ne_zero) (c n • v)).hasFDerivAt
    have hD := (hb.comp v hscale).fderiv
    change ‖fderiv ℝ (bump ∘ fun v : Fin d → ℝ => c n • v) v a‖ ≤ _
    rw [hD, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    refine ((fderiv ℝ bump (c n • v)).le_opNorm (c n • a)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hcpos n).le]
    exact mul_le_mul (hP (c n • v))
      (mul_le_of_le_one_left (norm_nonneg a) (hcle n))
      (mul_nonneg (hcpos n).le (norm_nonneg a)) hPnn
  have hAderiv (v a : Fin d → ℝ) : ‖fderiv ℝ A v a‖ ≤ 2 * |r| * d * A v * ‖a‖ := by
    let g (i : Fin d) (v : Fin d → ℝ) := (r * v i) ^ 2
    let coord (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hOne (i : Fin d) :
        HasFDerivAt (g i) ((2 * (r * v i) * r) • coord i) v := by
      have hI : HasFDerivAt (fun v : Fin d → ℝ => r * v i)
          (r • coord i) v := (coord i).hasFDerivAt.const_mul r
      convert hI.pow 2 using 1
      ext a
      simp only [coord, smul_apply, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul]
      ring
    have hAll := (HasFDerivAt.sum (u := Finset.univ) fun i _ => hOne i).const_add 1
    have hD : fderiv ℝ A v = ∑ i : Fin d, (2 * (r * v i) * r) • coord i := by
      have hEq : A = fun x => 1 + (∑ i, g i) x := by
        funext x
        simp only [A, g, Finset.sum_apply]
      rw [hEq]
      exact hAll.fderiv
    rw [hD, sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, 2 * |r| * A v * ‖a‖ := by
        apply Finset.sum_le_sum
        intro i _
        have hcoord : ‖a i‖ ≤ ‖a‖ := norm_le_pi_norm a i
        have hiSq : (r * v i) ^ 2 ≤ ∑ j : Fin d, (r * v j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin d => (r * v j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hcoordV : |r * v i| ≤ A v := by
          have hsq := sq_nonneg (|r * v i| - 1 / 2)
          dsimp [A]
          nlinarith only [hsq, sq_abs (r * v i), hiSq]
        simp only [coord, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, norm_mul,
          Real.norm_eq_abs, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
        calc
          _ = 2 * |r| * |r * v i| * |a i| := by
            rw [abs_mul r (v i)]
            ring
          _ ≤ _ := by
            gcongr <;> first | exact hcoordV | exact hcoord
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hWderiv (v a : Fin d → ℝ) : ‖fderiv ℝ W v a‖ ≤ (2 * |r| * d * L) * W v * ‖a‖ := by
    cases L with
    | zero => simp [W]
    | succ L =>
      have hD := (((hAcd.differentiable one_ne_zero) v).hasFDerivAt.pow (L + 1)).fderiv
      change ‖fderiv ℝ (fun v => A v ^ (L + 1)) v a‖ ≤ _
      rw [hD, smul_apply, smul_eq_mul, norm_mul, nsmul_eq_mul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (hAderiv v a) (by positivity)).trans_eq ?_
      dsimp only [W]
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  refine ⟨P + 2 * |r| * d * L, fun n v => chi n v * W v,
    add_nonneg hPnn (by positivity), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => (hchicd n).mul hWcd
  · intro n
    refine ⟨2 / c n, fun v hv => ?_⟩
    have hDist : bump.rOut ≤ dist (c n • v) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hcpos n).le]
      exact le_of_lt (by
        have hmul := (div_lt_iff₀ (hcpos n)).1 hv
        simpa only [bump, mul_comm] using hmul)
    simp [chi, bump.zero_of_le_dist hDist]
  · intro n v
    rw [← hW]
    exact ⟨mul_nonneg bump.nonneg (hAnn v), mul_le_of_le_one_left (hAnn v) bump.le_one⟩
  · intro v
    have hc : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hpt : Tendsto (fun n => c n • v) atTop (𝓝 (0 : Fin d → ℝ)) := by
      simpa only [zero_smul] using hc.smul (tendsto_const_nhds (x := v))
    have hchi := ((bump.contDiff (n := 1)).continuous.continuousAt.tendsto).comp hpt
    have hzero : bump (0 : Fin d → ℝ) = 1 :=
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [bump]))
    simpa only [chi, Function.comp_apply, hzero, one_mul, hW] using
      hchi.mul (tendsto_const_nhds (x := W v))
  · intro n v a
    have hd := (((hchicd n).differentiable one_ne_zero v).hasFDerivAt.mul
      ((hWcd.differentiable one_ne_zero v).hasFDerivAt)).fderiv
    change ‖fderiv ℝ (chi n * W) v a‖ ≤ _
    rw [← hW, hd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hAnn v), Real.norm_of_nonneg
      (bump.nonneg (x := c n • v))]
    calc
      _ ≤ 1 * ((2 * |r| * d * L) * W v * ‖a‖) + W v * (P * ‖a‖) := by
        gcongr
        exact bump.le_one
        exact hWderiv v a
        exact hchiBound n v a
      _ = _ := by ring

end Coelestis.Plasma
