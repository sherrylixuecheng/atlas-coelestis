import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonLicense
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentCompletion
import LandauDamping.Limit.CauchyRepair.Uniqueness

/-!
# Horizon pairing inequality at a completed algebraic family

The full naming/measurability arguments are supplied by canonical moment completion, which
preserves every retained coefficient and all class data. The estimate itself uses no equation
and adds no regularity budget. Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}

/-- Existing four-group pairing estimate on the horizon carrier. Full algebraic data are
explicit internal arguments, derived by canonical completion rather than public hypotheses. -/
theorem unregOn_lin_pairing_le_of_full_data (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} (U U' : UnregProfileSolutionOn P W T)
    (CU : UnregClassOn P W q0 T M C_W gamma N U) (CU' : UnregClassOn P W q0 T M C_W gamma N U')
    (L : UnregDiffLicenseOn P W q0 T U U')
    (hvelU' : ∀ s ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (U'.a s))
    (hmeasU : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (U.a s alpha)) (coeffMeasure d d))
    (hmeasU' : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (U'.a s alpha)) (coeffMeasure d d))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
              (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 α))).re
      ≤ 2 * xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α))
          * (uniqConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2)
              * xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α))) := by
  classical
  obtain ⟨ht0, htT⟩ := ht
  have htmem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht0, htT⟩
  have hT0 : (0 : ℝ) ≤ T := le_trans ht0 htT
  have hM0 : (0 : ℝ) ≤ M := CU.M_nonneg hT0
  have hq0 := CU.hq0
  have hq00 : (0 : ℝ) ≤ q0 := hq0.pos.le
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdq0 : (d : ℝ) < q0 := hq0.lt_of_dim
  have hmU := hmeasU t htmem
  have hmU' := hmeasU' t htmem
  have hmfU := fun alpha k => aestronglyMeasurable_slice_of_coeffMeasure (hmU alpha) k
  -- the difference family's data
  have hdmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry ((U.a t - U'.a t) α)) (coeffMeasure d d) :=
    fun α => (hmU α).sub (hmU' α)
  have hdfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable ((U.a t - U'.a t) α k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α k => aestronglyMeasurable_slice_of_coeffMeasure (hdmeas α) k
  have hdfin0 := CU.diff_fin0 CU' t htmem
  have hdfin1 := CU.diff_fin1 CU' t htmem
  have hdvel := CU.diff_isVelocityMomentFamilyOn CU' t htmem
  have hdS3 := CU.diff_S3RegX CU' t htmem
  have hdL2 := CU.diff_integrable CU' t htmem
  have hX0 : (0 : ℝ) ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)) :=
    xlowNorm_nonneg P q0 _
  have huMC0 : (0 : ℝ) ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
  -- the two field mode-sum bundles
  have hmodeD := fun (j : Fin d) => bareField_modeSums P CU.hq hq0 CU.hCW CU.hgam W CU.hW
    (U.a t - U'.a t) hdvel hdS3 hdL2 hdfin0 t j
  have hmodeU' := fun (j : Fin d) => bareField_modeSums P CU'.hq hq0 CU'.hCW CU'.hgam W CU'.hW
    (U'.a t) (isVelocityMomentFamilyOn_of_full _ (hvelU' t htmem)) (CU'.hS3 t htmem) (CU'.hL2low t htmem)
    (CU'.hfin0 t htmem) t j
  -- fibre measurability and finiteness of the four sheared data families
  have hgradfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (gradVCoeff U.f0 α j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_gradVCoeff_fibre U.f0 α j k
      (CU.hf0measFibre α k) (CU.hf0measFibre _ k)
  have hgradfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (gradVCoeff U.f0 α j)) ≠ ⊤ :=
    fun α hα j => (sobolevNormQ_gradVCoeff_le q0 U.f0 α j (CU.hf0meas α) (CU.hf0meas _)
      (CU.hf0fin1 α hα) (CU.hf0fin0 _ (mem_multiIndexLeDeg_sub_single hα j))).1
  have hmomfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (dtMoment t (U.a t) α j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_dtMoment_fibre t (U.a t) α j k
      (hmfU α k) (hmfU _ k)
  have hmomfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMoment t (U.a t) α j)) ≠ ⊤ :=
    fun α hα j => (sobolevNormQ_dtMoment_le q0 t (U.a t) α j (hmU α) (hmU _)
      (CU.hfin1 t htmem α hα) (CU.hfin0 t htmem _ (mem_multiIndexLeDeg_sub_single hα j))).1
  have htopfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (dtMul t ((U.a t - U'.a t) α) j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_dtMul_fibre t ((U.a t - U'.a t) α) j k (hdfib α k)
  have htopfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMul t ((U.a t - U'.a t) α) j)) ≠ ⊤ :=
    fun α hα j => weightedCoeffSq_dtMul_ne_top q0 t ((U.a t - U'.a t) α) j (hdfin1 α hα)
  have hlowfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable
        (fun η : EuclideanSpace ℝ (Fin d) =>
          ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_const.mul (hdfib (α - Pi.single j 1) k)
  have hlowfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)) ≠ ⊤ :=
    fun α hα j => (sobolevNormQ_natCast_mul_le q0 (α j)
      ((U.a t - U'.a t) (α - Pi.single j 1))
      (hdfin0 _ (mem_multiIndexLeDeg_sub_single hα j))).1
  -- the four shear terms: product-measure measurability and finiteness
  have hmA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α)))
        (coeffMeasure d d) :=
    fun α hα => aestronglyMeasurable_shearDot_coeffMeasure t _ _ (hgradfib α)
      (L.hgradDiff t htmem α hα)
  have hmB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) α)))
        (coeffMeasure d d) :=
    fun α hα => aestronglyMeasurable_shearDot_coeffMeasure t _ _ (hmomfib α)
      (L.hmomDiff t htmem α hα)
  have hmC1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (shearDot t (bareFieldCoeff W (U'.a t 0) t) (dtMul t ((U.a t - U'.a t) α))))
        (coeffMeasure d d) :=
    fun α hα => aestronglyMeasurable_shearDot_coeffMeasure t _ _ (htopfib α)
      (L.hmomTop t htmem α hα)
  have hmC2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (shearDot t (bareFieldCoeff W (U'.a t 0) t)
            (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
              ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)))
        (coeffMeasure d d) :=
    fun α hα => aestronglyMeasurable_shearDot_coeffMeasure t _ _ (hlowfib α)
      (L.hmomLow t htmem α hα)
  have hfA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq0 ht0 _ _
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1) (hgradfib α) (hgradfin α hα)
      (L.hgradDiff t htmem α hα)
  have hfB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
          (dtMoment t (U.a t) α))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq0 ht0 _ _
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1) (hmomfib α) (hmomfin α hα)
      (L.hmomDiff t htmem α hα)
  have hfC1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t (bareFieldCoeff W (U'.a t 0) t)
          (dtMul t ((U.a t - U'.a t) α)))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq0 ht0 _ _
      (fun j => (hmodeU' j).1) (fun j => (hmodeU' j).2.2.1) (htopfib α) (htopfin α hα)
      (L.hmomTop t htmem α hα)
  have hfC2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t (bareFieldCoeff W (U'.a t 0) t)
          (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
            ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq0 ht0 _ _
      (fun j => (hmodeU' j).1) (fun j => (hmodeU' j).2.2.1) (hlowfib α) (hlowfin α hα)
      (L.hmomLow t htmem α hα)
  -- the commutator term
  have hmcomm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (commCoeff q0 t (bareFieldCoeff W (U'.a t 0) t) ((U.a t - U'.a t) α)))
        (coeffMeasure d d) :=
    fun α hα => (L.hcancel t htmem α hα).hcommmeas
  have hfcomm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry
        (commCoeff q0 t (bareFieldCoeff W (U'.a t 0) t) ((U.a t - U'.a t) α))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_zero_commCoeff_at_background_ne_top P CU'.hq hq0 CU'.hN
      CU'.hCW CU'.hgam (pmidOf_nonneg hq00) (hside_pmidOf CU'.hN CU'.hgam) W CU'.hW
      (U'.a t) (hvelU' t htmem) (CU'.hS3mid t htmem) (CU'.hL2mid t htmem)
      (CU'.hfinMid t htmem) ((U.a t - U'.a t) α) (hdfib α) (hdfin0 α hα)
  -- `eq:P15a-exact-cancel` at the difference field and datum
  have hcancel : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
          (sobolevMulCoeff q0 (shearDot t (bareFieldCoeff W (U'.a t 0) t)
            (dtMul t ((U.a t - U'.a t) α))))).re
        = (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
            (commCoeff q0 t (bareFieldCoeff W (U'.a t 0) t)
              ((U.a t - U'.a t) α))).re :=
    fun α hα => re_coeffPairing_shearDot_dtMul_eq_comm q0 (bareFieldCoeff W (U'.a t 0) t)
      ((U.a t - U'.a t) α)
      (bareFieldCoeff_conj W (U'.a t 0) CU'.hWconj (CU'.hbconj t htmem))
      (L.hcancel t htmem α hα)
  -- the four-term decomposition of the right-hand side
  have hF : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      unregDiffRhs W t (U.a t) (U'.a t) U.f0 α
        = -(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α))
          - shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) α)
          - shearDot t (bareFieldCoeff W (U'.a t 0) t) (dtMul t ((U.a t - U'.a t) α))
          - shearDot t (bareFieldCoeff W (U'.a t 0) t)
              (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
                ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η) :=
    fun α hα => unregDiffRhs_eq_four W t (U.a t) (U'.a t) U.f0 α
      (L.hmomTop t htmem α hα) (L.hmomLow t htmem α hα)
  -- the split and the four Cauchy--Schwarz steps
  have hsplit := sum_two_re_pairing_le P (U.a t - U'.a t)
    (fun α => shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α))
    (fun α => shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) α))
    (fun α => shearDot t (bareFieldCoeff W (U'.a t 0) t) (dtMul t ((U.a t - U'.a t) α)))
    (fun α => shearDot t (bareFieldCoeff W (U'.a t 0) t)
      (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η))
    (fun α => commCoeff q0 t (bareFieldCoeff W (U'.a t 0) t) ((U.a t - U'.a t) α))
    (fun α => unregDiffRhs W t (U.a t) (U'.a t) U.f0 α)
    hF (fun α _ => hdmeas α) hmA hmB hmC1 hmC2 hmcomm hdfin0 hfA hfB hfC1 hfC2 hfcomm hcancel
  -- the four group bounds
  have g1 := sum_shear_pairing_le P CU.hq hq0 CU.hCW CU.hgam W CU.hW ht0
    (U.a t - U'.a t) hdvel hdS3 hdL2 hdfin0 (U.a t - U'.a t)
    (fun α => gradVCoeff U.f0 α) hgradfib hgradfin
    (fun α hα => L.hgradDiff t htmem α hα)
    (Ma := xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)))
    (D := uniqMomentCount d P * M) hX0 le_rfl
    (sum_sobolevNormQ_gradVCoeff_le P U.f0 CU.hf0meas CU.hf0fin1 CU.hf0bound1 hM0)
  have g2 := sum_shear_pairing_le P CU.hq hq0 CU.hCW CU.hgam W CU.hW ht0
    (U.a t - U'.a t) hdvel hdS3 hdL2 hdfin0 (U.a t - U'.a t)
    (fun α => dtMoment t (U.a t) α) hmomfib hmomfin
    (fun α hα => L.hmomDiff t htmem α hα)
    (Ma := xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)))
    (D := (1 + t) * uniqMomentCount d P * M) hX0 le_rfl
    (sum_sobolevNormQ_dtMoment_le P ht0 (U.a t) (hmU) (CU.hfin1 t htmem)
      (CU.hbound1 t htmem) hM0)
  have g3 := sum_comm_pairing_le P CU'.hq hq0 CU'.hN CU'.hCW CU'.hgam W CU'.hW ht0
    (U'.a t) (hvelU' t htmem) (CU'.hS3mid t htmem) (CU'.hL2mid t htmem) (CU'.hfinMid t htmem) (U.a t - U'.a t)
    hdfib hdfin0 (Ma := M) hM0 (CU'.hboundMid t htmem)
  have g4 := sum_shear_pairing_le P CU'.hq hq0 CU'.hCW CU'.hgam W CU'.hW ht0
    (U'.a t) (isVelocityMomentFamilyOn_of_full _ (hvelU' t htmem)) (CU'.hS3 t htmem) (CU'.hL2low t htmem)
    (CU'.hfin0 t htmem) (U.a t - U'.a t)
    (fun α => fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
      ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)
    hlowfib hlowfin (fun α hα => L.hmomLow t htmem α hα)
    (Ma := M)
    (D := uniqMomentCount d P
      * xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)))
    hM0 (CU'.hbound0 t htmem)
    (sum_sobolevNormQ_lowerMoment_le P (U.a t - U'.a t) hdfin0 le_rfl hX0)
  -- assemble: dominate every `t`-power by `(1+t)^{q_0+2}`
  refine le_trans hsplit ?_
  obtain ⟨Xh, hXdef⟩ : ∃ x : ℝ,
      x = xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)) := ⟨_, rfl⟩
  rw [← hXdef] at g1 g2 g3 g4 hX0 ⊢
  have hPW : (1 + t) ^ (q0 + 1) ≤ (1 + t) ^ (q0 + 2) := one_add_rpow_le_rpow ht0 (by linarith)
  have hmulPW : (1 + t) ^ (q0 + 1) * (1 + t) = (1 + t) ^ (q0 + 2) := by
    have hpos : (0 : ℝ) < 1 + t := by linarith
    have hsp := Real.rpow_add hpos (q0 + 1) 1
    rw [Real.rpow_one] at hsp
    have hadd : q0 + 1 + (1 : ℝ) = q0 + 2 := by ring
    rw [hadd] at hsp
    rw [hsp]
  have hufc0 : (0 : ℝ) ≤ uniqFieldConst d P q0 C_W gamma :=
    uniqFieldConst_nonneg d P CU.hq hq0 CU.hCW CU.hgam
  have hK0 : (0 : ℝ) ≤ peetreConst q0 * uniqFieldConst d P q0 C_W gamma
      * uniqMomentCount d P * M := by
    have hpe : (0 : ℝ) ≤ peetreConst q0 := peetreConst_nonneg q0
    exact mul_nonneg (mul_nonneg (mul_nonneg hpe hufc0) huMC0) hM0
  have hXsq0 : (0 : ℝ) ≤ Xh ^ 2 := sq_nonneg _
  have hnormPW : (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 1) * Xh ^ 2
      ≤ (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 2) * Xh ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPW hK0) hXsq0
  have e1 : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
        * Xh * (uniqMomentCount d P * M) * Xh
      ≤ (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 2) * Xh ^ 2 := by
    have hE : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
          * Xh * (uniqMomentCount d P * M) * Xh
        = (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
          * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 1) * Xh ^ 2 := by
      ring
    rw [hE]
    exact hnormPW
  have e2 : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
        * Xh * ((1 + t) * uniqMomentCount d P * M) * Xh
      = (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 2) * Xh ^ 2 := by
    rw [← hmulPW]
    ring
  have e4 : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
        * M * (uniqMomentCount d P * Xh) * Xh
      ≤ (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 2) * Xh ^ 2 := by
    have hE : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
          * M * (uniqMomentCount d P * Xh) * Xh
        = (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
          * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 1) * Xh ^ 2 := by
      ring
    rw [hE]
    exact hnormPW
  rw [uniqConst]
  linarith [g1, g2, g3, g4, e1, e2, e4]

end
end Limit
end LandauDamping
