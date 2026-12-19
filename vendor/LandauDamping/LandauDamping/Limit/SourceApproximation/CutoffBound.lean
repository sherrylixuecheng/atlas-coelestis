import LandauDamping.Limit.RegularizerBounded

/-!
# Uniform source-radius bound for the repaired cutoff

This is the coefficient-side estimate used by Packet D before the coherent physical
approximation is assembled.  At every radius `0 ≤ μ ≤ λ₁`, the repaired regularizer
`J^♭_ε` is bounded on the order-zero Sobolev--Gevrey carrier by one constant depending only on
the dimension and the fixed parameter package.  The constant is chosen before `ε` and before
the coefficient field.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-- The epsilon-independent Young constant at the largest source radius. -/
noncomputable def sourceCutoffConst (d : ℕ) (P : LDParameters d) : ℝ :=
  max 1 (GammaStar d 0 P.lam1 P.s)

theorem one_le_sourceCutoffConst (d : ℕ) (P : LDParameters d) :
    1 ≤ sourceCutoffConst d P := le_max_left _ _

theorem sourceCutoffConst_pos (d : ℕ) (P : LDParameters d) :
    0 < sourceCutoffConst d P :=
  lt_of_lt_of_le zero_lt_one (one_le_sourceCutoffConst d P)

theorem sourceCutoffConst_nonneg (d : ℕ) (P : LDParameters d) :
    0 ≤ sourceCutoffConst d P := (sourceCutoffConst_pos d P).le

/-- The heat kernel carrying the largest admissible source Gevrey radius. -/
noncomputable def sourceHeatKernel (P : LDParameters d) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  thetaepsHeat ε w * Real.exp (P.lam1 * jbr w ^ P.s)

theorem sourceHeatKernel_nonneg (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ sourceHeatKernel P ε w := by
  rw [sourceHeatKernel]
  exact mul_nonneg (thetaepsHeat_nonneg hε w) (Real.exp_pos _).le

theorem continuous_sourceHeatKernel (P : LDParameters d) (ε : ℝ) :
    Continuous (sourceHeatKernel P ε) := by
  change Continuous (fun w : EuclideanSpace ℝ (Fin d) =>
    thetaepsHeat ε w * Real.exp (P.lam1 * jbr w ^ P.s))
  have htheta : Continuous (fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w) := by
    unfold thetaepsHeat
    exact continuous_const.mul
      (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const (4 * ε ^ 2)))
  exact htheta.mul
    (Real.continuous_exp.comp ((continuous_jbr_rpow P.s).const_mul P.lam1))

theorem integrable_sourceHeatKernel (P : LDParameters d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : Integrable (sourceHeatKernel P ε) volume := by
  change Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
    thetaepsHeat ε w * Real.exp (P.lam1 * jbr w ^ P.s)) volume
  simpa only [Real.rpow_zero, mul_one] using
    (integrable_thetaepsHeat_mul_gevrey (n := d) hε0 hε1
      (r := 0) (mu := P.lam1) (p := P.s) (by norm_num)
      (lt_trans P.hlam2 P.hlam2inf |>.trans P.hlaminf1).le (s_pos P)
      (lt_of_le_of_lt (s_le_one P) (by norm_num)))

theorem integral_sourceHeatKernel_le (P : LDParameters d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ w : EuclideanSpace ℝ (Fin d), sourceHeatKernel P ε w ≤ sourceCutoffConst d P := by
  apply le_trans ?_ (le_max_right _ _)
  simpa only [sourceHeatKernel, Real.rpow_zero, mul_one] using
    (integral_thetaepsHeat_mul_gevrey_le (n := d) hε0 hε1
      (r := 0) (mu := P.lam1) (p := P.s) (by norm_num)
      (lt_trans P.hlam2 P.hlam2inf |>.trans P.hlaminf1).le (s_pos P)
      (lt_of_le_of_lt (s_le_one P) (by norm_num)))

/-- Move any source radius `μ ≤ λ₁` across the heat convolution. -/
theorem source_weight_mul_thetaeps_le (P : LDParameters d) {μ ε : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ P.lam1) (hε : 0 < ε) (k : LatticeVec d)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight 0 μ P.s k η * thetaepsHeat ε (η - ξ)
      ≤ sourceHeatKernel P ε (η - ξ) * sobolevGevreyWeight 0 μ P.s k ξ := by
  have hpeetre := sobolevGevreyWeight_prod_le_of_bare
    (r := 0) (s := P.s) (lam := μ) (by norm_num) (s_pos P).le (s_le_one P) hμ0
    k 0 η (η - ξ)
  rw [sub_zero, sub_sub_cancel, mixedBracket_zero] at hpeetre
  have hexp : Real.exp (μ * jbr (η - ξ) ^ P.s)
      ≤ Real.exp (P.lam1 * jbr (η - ξ) ^ P.s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ1
      (Real.rpow_nonneg (jbr_pos _).le _))
  have hth := thetaepsHeat_nonneg hε (η - ξ)
  have hbase : sobolevGevreyWeight 0 μ P.s k η
      ≤ sobolevGevreyWeight 0 μ P.s k ξ * Real.exp (μ * jbr (η - ξ) ^ P.s) := by
    simpa only [zero_div, Real.rpow_zero, one_mul, mul_one] using hpeetre
  have hbase' : sobolevGevreyWeight 0 μ P.s k η
      ≤ sobolevGevreyWeight 0 μ P.s k ξ * Real.exp (P.lam1 * jbr (η - ξ) ^ P.s) :=
    hbase.trans (mul_le_mul_of_nonneg_left hexp
      (sobolevGevreyWeight_pos 0 μ P.s k ξ).le)
  rw [sourceHeatKernel]
  convert mul_le_mul_of_nonneg_right hbase' hth using 1
  all_goals ring

/-- Young's inequality on one lattice fibre at a free source radius. -/
theorem lintegral_source_Jeps_le (P : LDParameters d) {μ ε : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ P.lam1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (c : MixedCoeffField d d) (hc : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume)
    (k : LatticeVec d) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevGevreyWeight 0 μ P.s k η) ^ 2
          * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2)
      ≤ ENNReal.ofReal (sourceCutoffConst d P) ^ 2
          * ∫⁻ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (sobolevGevreyWeight 0 μ P.s k η) ^ 2
                * ‖mixedCoeffUncurry c (k, η)‖ₑ ^ 2 := by
  set B := fun η : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight 0 μ P.s k η with hBdef
  set κ := fun w : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (sourceHeatKernel P ε w) with hκdef
  set G := fun ξ : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (B ξ) * ‖c k ξ‖ₑ with hGdef
  have hκmeas : Measurable κ := (continuous_sourceHeatKernel P ε).measurable.ennreal_ofReal
  have hGmeas : AEMeasurable G volume :=
    (((measurable_sobolevGevreyWeight 0 μ P.s k).ennreal_ofReal).aemeasurable).mul (hc k).enorm
  have hmass : (∫⁻ w, κ w) = ENNReal.ofReal (∫ w, sourceHeatKernel P ε w) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_sourceHeatKernel P hε0 hε1)
      (Filter.Eventually.of_forall (sourceHeatKernel_nonneg P hε0))).symm
  have hMne : (∫⁻ w, κ w) ≠ ⊤ := by rw [hmass]; exact ENNReal.ofReal_ne_top
  have hMle : (∫⁻ w, κ w) ≤ ENNReal.ofReal (sourceCutoffConst d P) := by
    rw [hmass]; exact ENNReal.ofReal_le_ofReal (integral_sourceHeatKernel_le P hε0 hε1)
  have hpt : ∀ η, ENNReal.ofReal (B η) * ‖Jeps ε c k η‖ₑ ≤ ∫⁻ ξ, κ (η - ξ) * G ξ := by
    intro η
    calc
      ENNReal.ofReal (B η) * ‖Jeps ε c k η‖ₑ
          ≤ ENNReal.ofReal (B η) * ∫⁻ ξ,
              ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ := by
            gcongr; exact enorm_Jeps_le_lintegral hε0 c k η
      _ = ∫⁻ ξ, ENNReal.ofReal (B η) *
              (ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ξ, κ (η - ξ) * G ξ := by
            refine lintegral_mono fun ξ => ?_
            have hreal := source_weight_mul_thetaeps_le P hμ0 hμ1 hε0 k η ξ
            have hB0 : 0 ≤ B η := (sobolevGevreyWeight_pos _ _ _ k η).le
            have hK0 : 0 ≤ sourceHeatKernel P ε (η - ξ) :=
              sourceHeatKernel_nonneg P hε0 _
            calc
              ENNReal.ofReal (B η) *
                    (ENNReal.ofReal (thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ)
                  = ENNReal.ofReal (B η * thetaepsHeat ε (η - ξ)) * ‖c k ξ‖ₑ := by
                      rw [ENNReal.ofReal_mul hB0, mul_assoc]
              _ ≤ ENNReal.ofReal (sourceHeatKernel P ε (η - ξ) * B ξ) * ‖c k ξ‖ₑ := by
                      gcongr
              _ = κ (η - ξ) * G ξ := by
                      rw [hκdef, hGdef, ENNReal.ofReal_mul hK0, mul_assoc]
  have hsq : ∀ η, ENNReal.ofReal (B η) ^ 2
      * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2 ≤ (∫⁻ ξ, κ (η - ξ) * G ξ) ^ 2 := by
    intro η
    rw [mixedCoeffUncurry_apply, ← mul_pow]
    exact pow_le_pow_left' (hpt η) 2
  calc
    (∫⁻ η, ENNReal.ofReal (B η) ^ 2 * ‖mixedCoeffUncurry (Jeps ε c) (k, η)‖ₑ ^ 2)
        ≤ ∫⁻ η, (∫⁻ ξ, κ (η - ξ) * G ξ) ^ 2 := lintegral_mono hsq
    _ ≤ (∫⁻ w, κ w) ^ 2 * ∫⁻ ξ, G ξ ^ 2 := lintegral_conv_sq_le hκmeas hGmeas hMne
    _ ≤ ENNReal.ofReal (sourceCutoffConst d P) ^ 2 * ∫⁻ ξ, G ξ ^ 2 := by gcongr
    _ = ENNReal.ofReal (sourceCutoffConst d P) ^ 2 * ∫⁻ η,
          ENNReal.ofReal (sobolevGevreyWeight 0 μ P.s k η) ^ 2
            * ‖mixedCoeffUncurry c (k, η)‖ₑ ^ 2 := by
          congr 1
          refine lintegral_congr fun ξ => ?_
          rw [hGdef, hBdef, mixedCoeffUncurry_apply, mul_pow]

/-- The summed coefficient-square bound, uniform in the cutoff scale and source radius. -/
theorem weightedCoeffSq_source_Jeps_le (P : LDParameters d) {μ ε : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ P.lam1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (c : MixedCoeffField d d) (hc : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume) :
    weightedCoeffSq (sobolevGevreyWeight 0 μ P.s) (mixedCoeffUncurry (Jeps ε c))
      ≤ ENNReal.ofReal (sourceCutoffConst d P) ^ 2
          * weightedCoeffSq (sobolevGevreyWeight 0 μ P.s) (mixedCoeffUncurry c) := by
  rw [weightedCoeffSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun k =>
    lintegral_source_Jeps_le P hμ0 hμ1 hε0 hε1 c hc k

/-- Real square-root form of the uniform source cutoff bound. -/
theorem sqrt_weightedCoeffSq_source_Jeps_le (P : LDParameters d) {μ ε : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ P.lam1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (c : MixedCoeffField d d) (hc : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume)
    (hfin : weightedCoeffSq (sobolevGevreyWeight 0 μ P.s) (mixedCoeffUncurry c) ≠ ⊤) :
    Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 μ P.s)
        (mixedCoeffUncurry (Jeps ε c))).toReal
      ≤ sourceCutoffConst d P * Real.sqrt
          (weightedCoeffSq (sobolevGevreyWeight 0 μ P.s) (mixedCoeffUncurry c)).toReal := by
  have hkey := weightedCoeffSq_source_Jeps_le P hμ0 hμ1 hε0 hε1 c hc
  have hne : ENNReal.ofReal (sourceCutoffConst d P) ^ 2
      * weightedCoeffSq (sobolevGevreyWeight 0 μ P.s) (mixedCoeffUncurry c) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  calc
    Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 μ P.s)
        (mixedCoeffUncurry (Jeps ε c))).toReal
      ≤ Real.sqrt (ENNReal.ofReal (sourceCutoffConst d P) ^ 2
          * weightedCoeffSq (sobolevGevreyWeight 0 μ P.s) (mixedCoeffUncurry c)).toReal :=
        Real.sqrt_le_sqrt (ENNReal.toReal_mono hne hkey)
    _ = sourceCutoffConst d P * Real.sqrt
          (weightedCoeffSq (sobolevGevreyWeight 0 μ P.s) (mixedCoeffUncurry c)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (sourceCutoffConst_nonneg d P),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sourceCutoffConst_nonneg d P)]

end Limit

end LandauDamping
