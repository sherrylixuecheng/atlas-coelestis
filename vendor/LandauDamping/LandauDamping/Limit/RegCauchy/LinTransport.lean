import LandauDamping.Limit.RegCauchy.LinComm

/-!
# P15 Layer D-E — epsilon-uniform transport remainder

This module isolates the positive Gaussian-derivative part of the regularized transport split.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- Quantitative form of `weightedCoeffSq_dtMul_ne_top`. -/
theorem sobolevNormQ_dtMul_le (q t : ℝ) (g : MixedCoeffField d d) (j : Fin d)
    (hfin : weightedCoeffSq (sobolevWeight (q + 1)) (mixedCoeffUncurry g) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (dtMul t g j)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (dtMul t g j))
          ≤ (1 + |t|) * sobolevNormQ (q + 1) (mixedCoeffUncurry g) := by
  have hfun : dtMul t g j = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
      Nonlinear.dtSymbol t k η j * g k η := by
    funext k η
    rw [dtMul_apply]
  have hdtdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * mixedBracket k η ^ (1 : ℝ) := by
    intro k η
    rw [Real.rpow_one]
    exact norm_dtSymbol_le t k η j
  rw [hfun]
  simpa only [add_assoc] using
    (sobolevNormQ_symbol_mul_le (q := q) (n := 1)
      (by positivity : (0 : ℝ) ≤ 1 + |t|)
      (fun k η => Nonlinear.dtSymbol t k η j) hdtdom g hfin)

private def sepsMomentRem (ε : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d)
    (α : Fin d → ℕ) : MixedCoeffField d d :=
  fun k η => ∑ γ ∈ (Finset.Iic α).erase 0,
    sepsMomentTerm ε α γ (b (α - γ)) k η

private theorem sepsMoment_eq_Seps_add_rem (ε : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    sepsMoment ε b α = Seps ε (b α) + sepsMomentRem ε b α := by
  funext k η
  exact congrFun (congrFun (sepsMoment_eq_Seps_add ε b α) k) η

/-- Every nonzero velocity-Leibniz summand gains the one order spent by `dtMul`. -/
private theorem sobolevNormQ_sepsMomentRem_le_gain_one (P : LDParameters d)
    {ε : ℝ} (hε : 0 < ε)
    (q : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (hα : (∑ j, α j) ≤ Nat.floor P.m)
    (hmeas : ∀ β : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b β)) (coeffMeasure d d))
    (hfin : ∀ γ ∈ (Finset.Iic α).erase 0,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b (α - γ))) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight (q + 1))
        (mixedCoeffUncurry (sepsMomentRem ε b α)) ≠ ⊤
      ∧ sobolevNormQ (q + 1) (mixedCoeffUncurry (sepsMomentRem ε b α))
          ≤ Nonlinear.GammaConst d (Nat.floor P.m)
              * ∑ γ ∈ (Finset.Iic α).erase 0,
                sobolevNormQ q (mixedCoeffUncurry (b (α - γ))) := by
  classical
  have hterm : ∀ γ ∈ (Finset.Iic α).erase 0,
      weightedCoeffSq (sobolevWeight (q + 1))
          (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ)))) ≠ ⊤
        ∧ sobolevNormQ (q + 1)
            (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ))))
          ≤ Nonlinear.GammaConst d (Nat.floor P.m)
              * sobolevNormQ q (mixedCoeffUncurry (b (α - γ))) := by
    intro γ hγ
    have hγI : γ ∈ Finset.Iic α := (Finset.mem_erase.mp hγ).2
    have hγ0 : γ ≠ 0 := (Finset.mem_erase.mp hγ).1
    have hone : 1 ≤ ∑ j, γ j := by
      rcases Nat.eq_zero_or_pos (∑ j, γ j) with hz | hp
      · exact absurd (funext fun j =>
          (Finset.sum_eq_zero_iff (f := γ) (s := Finset.univ)).mp hz j (Finset.mem_univ j)) hγ0
      · exact hp
    have hone' : (1 : ℝ) ≤ ((∑ j, γ j : ℕ) : ℝ) := by exact_mod_cast hone
    have hexp : q + 1 - ((∑ j, γ j : ℕ) : ℝ) ≤ q := by linarith
    have hfing := weightedCoeffSq_ne_top_of_exponent_le hexp _ (hfin γ hγ)
    have hbase := sobolevNormQ_sepsMomentTerm_le_gain hε (q + 1) α γ
      (b (α - γ)) hfing
    have hmono := sobolevNormQ_mono_exponent hexp _ (hfin γ hγ)
    have hCle := multiChoose_mul_SigmaConst_le_GammaConst hα hγI
    have hC0 : 0 ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
        * GaussianSymbol.SigmaConst d (∑ j, γ j) :=
      mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _)
    refine ⟨hbase.1, le_trans hbase.2 ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_left hmono hC0)
      (mul_le_mul_of_nonneg_right hCle (sobolevNormQ_nonneg _ _))
  have hm : ∀ γ ∈ (Finset.Iic α).erase 0,
      AEStronglyMeasurable
        (mixedCoeffUncurry (sepsMomentTerm ε α γ (b (α - γ))))
        (coeffMeasure d d) :=
    fun γ _ => aestronglyMeasurable_sepsMomentTerm ε α γ _ (hmeas (α - γ))
  unfold sepsMomentRem
  refine ⟨weightedCoeffSq_coeffFinsetSum_ne_top (q + 1) _ _ hm
    (fun γ hγ => (hterm γ hγ).1), ?_⟩
  refine le_trans (sobolevNormQ_finsetSum_le (q + 1) _ _ hm
    (fun γ hγ => (hterm γ hγ).1)) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun γ hγ => (hterm γ hγ).2

private theorem xlowNorm_sepsMomentRem_le_gain_one (P : LDParameters d)
    {ε : ℝ} (hε : 0 < ε) (q : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ β : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b β)) (coeffMeasure d d))
    (hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b β)) ≠ ⊤) :
    xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (sepsMomentRem ε b α))
      ≤ (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) ^ 2
          * Nonlinear.GammaConst d (Nat.floor P.m))
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by
  classical
  have hX0 := xlowNorm_nonneg P q (fun α => mixedCoeffUncurry (b α))
  have hNm0 : 0 ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hG0 := (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have hstep : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ (q + 1) (mixedCoeffUncurry (sepsMomentRem ε b α))
        ≤ Nonlinear.GammaConst d (Nat.floor P.m)
            * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
                * xlowNorm P q (fun β => mixedCoeffUncurry (b β))) := by
    intro α hα
    have hbase := (sobolevNormQ_sepsMomentRem_le_gain_one P hε q b α
      (mem_multiIndexLeDeg.mp hα) hmeas
      (fun γ hγ => hfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hα))).2
    have hsub : ∑ γ ∈ (Finset.Iic α).erase 0,
          sobolevNormQ q (mixedCoeffUncurry (b (α - γ)))
        ≤ ∑ γ ∈ Finset.Iic α,
          sobolevNormQ q (mixedCoeffUncurry (b (α - γ))) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        sobolevNormQ_nonneg _ _
    refine le_trans hbase (mul_le_mul_of_nonneg_left ?_ hG0)
    exact le_trans hsub (sum_Iic_sobolevNormQ_le P q b hα)
  rw [xlowNorm_def]
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nonlinear.Nm]
  ring_nf
  exact le_rfl

/-- The finite velocity-Leibniz price used by the regularized linear estimate. -/
def regMomentConst (d : ℕ) (P : LDParameters d) : ℝ :=
  (1 + ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)) ^ 2
    * (1 + Nonlinear.GammaConst d (Nat.floor P.m))

theorem regMomentConst_nonneg (d : ℕ) (P : LDParameters d) :
    0 ≤ regMomentConst d P := by
  rw [regMomentConst]
  exact mul_nonneg (sq_nonneg _) (by
    linarith [(Nonlinear.GammaConst_pos d (Nat.floor P.m)).le])

/-- A uniform constant for the corrected regularized `Lin` pairing estimate. -/
def regLinConst (d : ℕ) (P : LDParameters d) (q0 M C_W gamma : ℝ) (N : ℕ) : ℝ :=
  8 * (1 + regMomentConst d P) ^ 2 * uniqConst d P q0 M C_W gamma N

theorem regLinConst_nonneg (d : ℕ) (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {q0 M C_W gamma : ℝ} {N : ℕ}
    (hq0 : q0Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hM : 0 ≤ M) :
    0 ≤ regLinConst d P q0 M C_W gamma N := by
  rw [regLinConst]
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (uniqConst_nonneg d P hq hq0 hN hCW hgam hM)

def regTransportTop (ε t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (h : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) : MixedCoeffField d d :=
  Seps ε (shearDot t E (dtMul t (Seps ε (h α))))

def regTransportRemainder (ε t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (h : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) : MixedCoeffField d d :=
  Seps ε (shearDot t E (dtMul t (sepsMomentRem ε h α)))
    + Seps ε (shearDot t E (fun j k η =>
        ((α j : ℕ) : ℂ) * sepsMoment ε h (α - Pi.single j 1) k η))
    + sepsMomentRem ε
        (fun β => shearDot t E (dtMoment t (sepsMoment ε h) β)) α

theorem regTransport_eq_top_add_remainder (ε t : ℝ)
    (E : LatticeVec d → Fin d → ℂ)
    (h : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (hfull : ShearSummable t E (dtMul t (sepsMoment ε h α)))
    (htop : ShearSummable t E (dtMul t (Seps ε (h α))))
    (hlow : ShearSummable t E (fun j k η =>
      ((α j : ℕ) : ℂ) * sepsMoment ε h (α - Pi.single j 1) k η)) :
    sepsMoment ε (fun β => shearDot t E (dtMoment t (sepsMoment ε h) β)) α
      = regTransportTop ε t E h α + regTransportRemainder ε t E h α := by
  funext k η
  have hs := shearDot_dtMoment_split t E (sepsMoment ε h) α k η
    (hfull.summable_shearTerm k η) (hlow.summable_shearTerm k η)
  have hsub := shearDot_sub_data t E (dtMul t (sepsMoment ε h α))
    (dtMul t (Seps ε (h α))) k η
    (hfull.summable_shearTerm k η) (htop.summable_shearTerm k η)
  have hdata : dtMul t (sepsMoment ε h α) - dtMul t (Seps ε (h α))
      = dtMul t (sepsMomentRem ε h α) := by
    funext j k' η'
    change Nonlinear.dtSymbol t k' η' j * sepsMoment ε h α k' η'
        - Nonlinear.dtSymbol t k' η' j * Seps ε (h α) k' η'
      = Nonlinear.dtSymbol t k' η' j * sepsMomentRem ε h α k' η'
    rw [congrFun (congrFun (sepsMoment_eq_Seps_add_rem ε h α) k') η']
    simp only [Pi.add_apply]
    ring
  rw [hdata] at hsub
  have hinner : shearDot t E (dtMul t (sepsMoment ε h α)) k η
      = shearDot t E (dtMul t (Seps ε (h α))) k η
          + shearDot t E (dtMul t (sepsMomentRem ε h α)) k η := by
    linear_combination -hsub
  have hout := congrFun (congrFun (sepsMoment_eq_Seps_add_rem ε
    (fun β => shearDot t E (dtMoment t (sepsMoment ε h) β)) α) k) η
  rw [hout]
  simp only [regTransportTop, regTransportRemainder, Pi.add_apply, Seps_apply]
  rw [hs, hinner]
  ring

/-- The zero Gaussian-derivative transport summand is bounded at order `q0` from one extra
Sobolev order of the datum.  The Gaussian multipliers are contractions, so the constant is
independent of `ε`. -/
theorem xlowNorm_regTransportTop_le (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (E : LatticeVec d → Fin d → ℂ)
    (h : (Fin d → ℕ) → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d,
      Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (_hmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (h α)) (coeffMeasure d d))
    (hmeasfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (h α k) volume)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (h α)) ≠ ⊤)
    (hsum : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t E u)
    {A B : ℝ} (hB0 : 0 ≤ B)
    (hA : ∀ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) ≤ A)
    (hB : ∀ j : Fin d,
      Real.sqrt (∑' l : LatticeVec d,
        (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) ≤ B) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (regTransportTop ε t E h α))
      ≤ peetreConst q0
          * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * ((1 + t) * (d : ℝ) *
            xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (h α))) := by
  classical
  let X := xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (h α))
  let Φ := A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0
  have hX0 : 0 ≤ X := xlowNorm_nonneg P (q0 + 1) _
  have hJfib : ∀ α k, AEStronglyMeasurable (Seps ε (h α) k) volume :=
    fun α k => aestronglyMeasurable_Seps ε (h α) (hmeasfib α) k
  have hJfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (Seps ε (h α))) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_Seps_gain_ne_top 0 hε (h α) (by simpa using hfin α hα)
  have hJnorm : xlowNorm P (q0 + 1)
      (fun α => mixedCoeffUncurry (Seps ε (h α))) ≤ X :=
    xlowNorm_Seps_le P (q0 + 1) ε h hfin
  have humeas : ∀ α j k, AEStronglyMeasurable
      (dtMul t (Seps ε (h α)) j k) volume :=
    fun α j k => aestronglyMeasurable_dtMul_fibre t _ j k (hJfib α k)
  have hufin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMul t (Seps ε (h α)) j)) ≠ ⊤ :=
    fun α hα j => (sobolevNormQ_dtMul_le q0 t _ j (hJfin α hα)).1
  have hsumNorm : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (dtMul t (Seps ε (h α)) j))
      ≤ (1 + t) * (d : ℝ) * X := by
    calc
      _ ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ _j : Fin d,
          (1 + t) * sobolevNormQ (q0 + 1)
            (mixedCoeffUncurry (Seps ε (h α))) := by
        refine Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun j _ => ?_
        have hb := (sobolevNormQ_dtMul_le q0 t _ j (hJfin α hα)).2
        rwa [abs_of_nonneg ht] at hb
      _ = (1 + t) * (d : ℝ) * xlowNorm P (q0 + 1)
          (fun α => mixedCoeffUncurry (Seps ε (h α))) := by
        rw [xlowNorm_def]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        ring_nf
      _ ≤ (1 + t) * (d : ℝ) * X :=
        mul_le_mul_of_nonneg_left hJnorm
          (mul_nonneg (by linarith) (Nat.cast_nonneg d))
  have hs := xlowNorm_shearDot_le_of_field_bounds P hq0 ht E
    (fun α => dtMul t (Seps ε (h α))) hE1 hE2 humeas hufin
    (fun α _ => hsum _) hB0 hA hB
  have hPhi0 : 0 ≤ Φ := by
    dsimp [Φ]
    have hA0 := le_trans (tsum_nonneg fun _ => norm_nonneg _)
      (hA (Classical.choice (Fin.pos_iff_nonempty.mp P.hd)))
    have hdhalf : (d : ℝ) / 2 < q0 := by linarith [hq0.lt_of_dim]
    have hC := (latticeBracketConst_pos hdhalf).le
    exact add_nonneg hA0 (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos t).le) _) hB0) hC)
  have hshear := le_trans hs (mul_le_mul_of_nonneg_left hsumNorm
    (mul_nonneg (peetreConst_nonneg q0) hPhi0))
  exact le_trans (xlowNorm_Seps_le P q0 ε _ (fun α hα =>
    weightedCoeffSq_shearDot_vector_ne_top P hq0 ht E _ hE1 hE2
      (humeas α) (hufin α hα) (hsum _))) hshear

/-- Scalar absorption used after the three regularized transport remainders have been estimated. -/
private theorem regTransport_scalar_bound
    {p phi t dR K U X : ℝ} (hp : 0 ≤ p) (hphi : 0 ≤ phi) (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hU : 0 ≤ U) (hX : 0 ≤ X) (hdU : dR ≤ U) :
    (p * phi * ((1 + t) * dR * (K * X)) + p * phi * (U * (K * X)))
        + K * ((1 + t) * dR * p * phi * (K * X) + p * phi * (U * (K * X)))
      ≤ 4 * p * phi * (1 + t) * (1 + K) ^ 2 * U * X := by
  have ht1 : 1 ≤ 1 + t := by linarith
  have ht0' : 0 ≤ 1 + t := by linarith
  have hDU : (1 + t) * dR + U ≤ 2 * (1 + t) * U := by
    have h1 := mul_le_mul_of_nonneg_left hdU ht0'
    have h2 := mul_le_mul_of_nonneg_right ht1 hU
    linarith
  have hKK : K * (1 + K) ≤ (1 + K) ^ 2 := by nlinarith
  have hcore : K * (1 + K) * ((1 + t) * dR + U)
      ≤ 2 * (1 + t) * (1 + K) ^ 2 * U := by
    calc
      _ ≤ K * (1 + K) * (2 * (1 + t) * U) :=
        mul_le_mul_of_nonneg_left hDU (mul_nonneg hK (by linarith))
      _ ≤ (1 + K) ^ 2 * (2 * (1 + t) * U) :=
        mul_le_mul_of_nonneg_right hKK
          (mul_nonneg (mul_nonneg (by norm_num) ht0') hU)
      _ = 2 * (1 + t) * (1 + K) ^ 2 * U := by ring
  have hfac0 : 0 ≤ p * phi * X := mul_nonneg (mul_nonneg hp hphi) hX
  calc
    _ = p * phi * X * (K * (1 + K) * ((1 + t) * dR + U)) := by ring
    _ ≤ p * phi * X * (2 * (1 + t) * (1 + K) ^ 2 * U) :=
      mul_le_mul_of_nonneg_left hcore hfac0
    _ ≤ 4 * p * phi * (1 + t) * (1 + K) ^ 2 * U * X := by
      nlinarith [mul_nonneg hfac0
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1)
          ht0') (sq_nonneg (1 + K))) hU)]

/-- The non-cancelling part of the regularized transport term is epsilon-uniform: every
nonzero moment-symbol derivative gains the order spent by `dtMul`. -/
theorem xlowNorm_regTransportRemainder_le (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (E : LatticeVec d → Fin d → ℂ)
    (h : (Fin d → ℕ) → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d,
      Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (h α)) (coeffMeasure d d))
    (hmeasfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (h α k) volume)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (h α)) ≠ ⊤)
    (hsum : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t E u)
    {A B : ℝ} (hB0 : 0 ≤ B)
    (hA : ∀ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) ≤ A)
    (hB : ∀ j : Fin d,
      Real.sqrt (∑' l : LatticeVec d,
        (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) ≤ B) :
    xlowNorm P q0 (fun α =>
        mixedCoeffUncurry (regTransportRemainder ε t E h α))
      ≤ 4 * peetreConst q0
          * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * (1 + t) * (1 + regMomentConst d P) ^ 2
          * uniqMomentCount d P
          * xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) := by
  classical
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp P.hd
  let X := xlowNorm P q0 (fun α => mixedCoeffUncurry (h α))
  let K := regMomentConst d P
  let Φ := A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0
  have hX0 : 0 ≤ X := xlowNorm_nonneg P q0 _
  have hK0 : 0 ≤ K := regMomentConst_nonneg d P
  have hΦ0 : 0 ≤ Φ := by
    dsimp [Φ]
    have hA0 : 0 ≤ A := le_trans (by
      exact tsum_nonneg fun _ => norm_nonneg _)
      (hA (Classical.choice (inferInstance : Nonempty (Fin d))))
    have hS0 : 0 ≤ latticeBracketConst d q0 := by
      have hdhalf : (d : ℝ) / 2 < q0 := by linarith [hq0.lt_of_dim]
      exact (latticeBracketConst_pos hdhalf).le
    exact add_nonneg hA0 (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos t).le) _) hB0) hS0)
  have hJmeas : ∀ α,
      AEStronglyMeasurable (mixedCoeffUncurry (sepsMoment ε h α)) (coeffMeasure d d) :=
    fun α => aestronglyMeasurable_sepsMoment ε h α hmeas
  have hJfib : ∀ α k, AEStronglyMeasurable (sepsMoment ε h α k) volume :=
    fun α k => aestronglyMeasurable_sepsMoment_fibre ε h α k (fun β => hmeasfib β k)
  have hJfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (sepsMoment ε h α)) ≠ ⊤ := by
    intro α hα
    exact (sobolevNormQ_sepsMoment_le hε q0 h α hmeas
      (fun γ _ => hfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hα))).1
  have hJnorm : xlowNorm P q0 (fun α => mixedCoeffUncurry (sepsMoment ε h α))
      ≤ K * X := by
    have hb := xlowNorm_sepsMoment_le P hε q0 h hmeas hfin
    have hNm0 : 0 ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hG0 := (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
    have hcoef : ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
        * Nonlinear.GammaConst d (Nat.floor P.m) ≤ K := by
      dsimp [K, regMomentConst]
      nlinarith [sq_nonneg (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) - 1)]
    exact le_trans hb (mul_le_mul_of_nonneg_right hcoef hX0)
  have hRfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (sepsMomentRem ε h α)) ≠ ⊤ := by
    intro α hα
    exact (sobolevNormQ_sepsMomentRem_le_gain_one P hε q0 h α
      (mem_multiIndexLeDeg.mp hα) hmeas
      (fun γ hγ => hfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hα))).1
  have hRnorm : xlowNorm P (q0 + 1)
      (fun α => mixedCoeffUncurry (sepsMomentRem ε h α)) ≤ K * X := by
    have hb := xlowNorm_sepsMomentRem_le_gain_one P hε q0 h hmeas hfin
    have hNm0 : 0 ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hG0 := (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
    have hcoef : ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) ^ 2
        * Nonlinear.GammaConst d (Nat.floor P.m) ≤ K := by
      dsimp [K, regMomentConst]
      nlinarith
    exact le_trans hb (mul_le_mul_of_nonneg_right hcoef hX0)
  have hRfib : ∀ α k,
      AEStronglyMeasurable (sepsMomentRem ε h α k) volume := by
    intro α k
    have hfun : sepsMomentRem ε h α k =
        ∑ γ ∈ (Finset.Iic α).erase 0,
          sepsMomentTerm ε α γ (h (α - γ)) k := by
      funext η
      rw [Finset.sum_apply]
      rfl
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum ((Finset.Iic α).erase 0) fun γ _ =>
      aestronglyMeasurable_sepsMomentTerm_fibre ε α γ _ k (hmeasfib (α - γ) k)
  have huRmeas : ∀ α j k,
      AEStronglyMeasurable (dtMul t (sepsMomentRem ε h α) j k) volume :=
    fun α j k => aestronglyMeasurable_dtMul_fibre t _ j k (hRfib α k)
  have huRfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMul t (sepsMomentRem ε h α) j)) ≠ ⊤ :=
    fun α hα j => (sobolevNormQ_dtMul_le q0 t _ j (hRfin α hα)).1
  have hdtRsum : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (dtMul t (sepsMomentRem ε h α) j))
      ≤ (1 + t) * (d : ℝ) * (K * X) := by
    have hper : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (dtMul t (sepsMomentRem ε h α) j))
          ≤ (1 + t) * sobolevNormQ (q0 + 1)
              (mixedCoeffUncurry (sepsMomentRem ε h α)) := by
      intro α hα j
      have hb := (sobolevNormQ_dtMul_le q0 t _ j (hRfin α hα)).2
      rwa [abs_of_nonneg ht] at hb
    calc
      _ ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ _j : Fin d,
          (1 + t) * sobolevNormQ (q0 + 1)
            (mixedCoeffUncurry (sepsMomentRem ε h α)) :=
        Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun j _ => hper α hα j
      _ = (1 + t) * (d : ℝ) * xlowNorm P (q0 + 1)
          (fun α => mixedCoeffUncurry (sepsMomentRem ε h α)) := by
        rw [xlowNorm_def]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        ring_nf
      _ ≤ (1 + t) * (d : ℝ) * (K * X) :=
        mul_le_mul_of_nonneg_left hRnorm
          (mul_nonneg (by linarith) (Nat.cast_nonneg d))
  have hshearR : xlowNorm P q0 (fun α => mixedCoeffUncurry
        (shearDot t E (dtMul t (sepsMomentRem ε h α))))
      ≤ peetreConst q0 * Φ * ((1 + t) * (d : ℝ) * (K * X)) := by
    have hb := xlowNorm_shearDot_le_of_field_bounds P hq0 ht E
      (fun α => dtMul t (sepsMomentRem ε h α)) hE1 hE2 huRmeas huRfin
      (fun α _ => hsum _) hB0 hA hB
    exact le_trans hb (mul_le_mul_of_nonneg_left hdtRsum
      (mul_nonneg (peetreConst_nonneg q0) hΦ0))
  have huLmeas : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d), AEStronglyMeasurable
      (fun η => ((α j : ℕ) : ℂ) * sepsMoment ε h (α - Pi.single j 1) k η) volume :=
    fun α j k => aestronglyMeasurable_const.mul (hJfib (α - Pi.single j 1) k)
  have huLfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (fun k η => ((α j : ℕ) : ℂ) *
          sepsMoment ε h (α - Pi.single j 1) k η)) ≠ ⊤ := by
    intro α hα j
    exact (sobolevNormQ_natCast_mul_le q0 (α j)
      (sepsMoment ε h (α - Pi.single j 1))
      (hJfin _ (mem_multiIndexLeDeg_sub_single hα j))).1
  have hlowSum : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (fun k η =>
          ((α j : ℕ) : ℂ) * sepsMoment ε h (α - Pi.single j 1) k η))
      ≤ uniqMomentCount d P * (K * X) :=
    sum_sobolevNormQ_lowerMoment_le P (sepsMoment ε h) hJfin hJnorm
      (mul_nonneg hK0 hX0)
  have hshearL : xlowNorm P q0 (fun α => mixedCoeffUncurry
        (shearDot t E (fun j k η => ((α j : ℕ) : ℂ) *
          sepsMoment ε h (α - Pi.single j 1) k η)))
      ≤ peetreConst q0 * Φ * (uniqMomentCount d P * (K * X)) := by
    have hb := xlowNorm_shearDot_le_of_field_bounds P hq0 ht E
      (fun α j k η => ((α j : ℕ) : ℂ) *
        sepsMoment ε h (α - Pi.single j 1) k η)
      hE1 hE2 huLmeas huLfin (fun α _ => hsum _) hB0 hA hB
    exact le_trans hb (mul_le_mul_of_nonneg_left hlowSum
      (mul_nonneg (peetreConst_nonneg q0) hΦ0))
  let F : (Fin d → ℕ) → MixedCoeffField d d :=
    fun β => shearDot t E (dtMoment t (sepsMoment ε h) β)
  have huFmeas : ∀ β j k,
      AEStronglyMeasurable (dtMoment t (sepsMoment ε h) β j k) volume :=
    fun β j k => aestronglyMeasurable_dtMoment_fibre t (sepsMoment ε h) β j k
      (hJfib β k) (hJfib (β - Pi.single j 1) k)
  have huFfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMoment t (sepsMoment ε h) β j)) ≠ ⊤ := by
    intro β hβ j
    exact (sobolevNormQ_dtMoment_sepsMoment_le P hε q0 t h
      (mem_multiIndexLeDeg.mp hβ) j hmeas hfin).1
  have hFmeas : ∀ β, AEStronglyMeasurable (mixedCoeffUncurry (F β))
      (coeffMeasure d d) := fun β =>
    aestronglyMeasurable_shearDot_coeffMeasure t E _ (huFmeas β) (hsum _)
  have hFfin0 : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (F β)) ≠ ⊤ := by
    intro β hβ
    exact weightedCoeffSq_shearDot_vector_ne_top P hq0 ht E _ hE1 hE2
      (huFmeas β) (huFfin β hβ) (hsum _)
  have hFfinSub : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 - 1)) (mixedCoeffUncurry (F β)) ≠ ⊤ :=
    fun β hβ => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (hFfin0 β hβ)
  have hdhalf : (d : ℝ) / 2 < q0 := by linarith [hq0.lt_of_dim]
  have htopPer : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ (q0 - 1) (mixedCoeffUncurry
        (shearDot t E (dtMul t (sepsMoment ε h β))))
        ≤ (1 + t) * (d : ℝ) * peetreConst q0 * Φ
            * sobolevNormQ q0 (mixedCoeffUncurry (sepsMoment ε h β)) := by
    intro β hβ
    have hb := sobolevNormQ_shearDot_dtMul_le P hq0 ht E
      (sepsMoment ε h β) hE1 hE2 (hJfib β) (hJfin β hβ) (hsum _)
    rw [abs_of_nonneg ht] at hb
    have hl1 := l1L2Norm_le_sobolevNormQ hdhalf (sepsMoment ε h β) (hJfin β hβ)
    have hperj : ∀ j : Fin d,
        peetreConst q0 * ((∑' l, ‖E l j‖) *
              sobolevNormQ q0 (mixedCoeffUncurry (sepsMoment ε h β))
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
              * (l1L2Norm (sepsMoment ε h β)).toReal)
          ≤ peetreConst q0 * Φ *
              sobolevNormQ q0 (mixedCoeffUncurry (sepsMoment ε h β)) := by
      intro j
      have hn := sobolevNormQ_nonneg q0
        (mixedCoeffUncurry (sepsMoment ε h β))
      have hS0 : 0 ≤ latticeBracketConst d q0 :=
        (latticeBracketConst_pos hdhalf).le
      have hZ0 : 0 ≤ (Real.sqrt 2 * jbr t) ^ q0 :=
        Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos t).le) _
      have hfirst : (∑' l, ‖E l j‖) *
            sobolevNormQ q0 (mixedCoeffUncurry (sepsMoment ε h β))
          ≤ A * sobolevNormQ q0 (mixedCoeffUncurry (sepsMoment ε h β)) :=
        mul_le_mul_of_nonneg_right (hA j) hn
      have hsl : Real.sqrt (∑' l,
            (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) *
            (l1L2Norm (sepsMoment ε h β)).toReal
          ≤ B * (latticeBracketConst d q0 *
            sobolevNormQ q0 (mixedCoeffUncurry (sepsMoment ε h β))) :=
        mul_le_mul (hB j) hl1 ENNReal.toReal_nonneg hB0
      have hsecond : (Real.sqrt 2 * jbr t) ^ q0 *
            Real.sqrt (∑' l, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) *
              (l1L2Norm (sepsMoment ε h β)).toReal
          ≤ (Real.sqrt 2 * jbr t) ^ q0 * B *
              (latticeBracketConst d q0 *
                sobolevNormQ q0 (mixedCoeffUncurry (sepsMoment ε h β))) := by
        have hz := mul_le_mul_of_nonneg_left hsl hZ0
        nlinarith
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
        (peetreConst_nonneg q0)) ?_
      dsimp [Φ]
      ring_nf
      exact le_rfl
    refine le_trans hb ?_
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hperj j)
      (by linarith)) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    exact le_rfl
  have htopSum : ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ (q0 - 1) (mixedCoeffUncurry
          (shearDot t E (dtMul t (sepsMoment ε h β))))
      ≤ (1 + t) * (d : ℝ) * peetreConst q0 * Φ * (K * X) := by
    refine le_trans (Finset.sum_le_sum htopPer) ?_
    rw [← Finset.mul_sum, ← xlowNorm_def]
    exact mul_le_mul_of_nonneg_left hJnorm
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg d))
        (peetreConst_nonneg q0)) hΦ0)
  have hSLmeas : ∀ (α : Fin d → ℕ), AEStronglyMeasurable (mixedCoeffUncurry
      (shearDot t E (fun j k η => ((α j : ℕ) : ℂ) *
        sepsMoment ε h (α - Pi.single j 1) k η))) (coeffMeasure d d) :=
    fun α => aestronglyMeasurable_shearDot_coeffMeasure t E _ (huLmeas α) (hsum _)
  have hSLfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t E (fun j k η => ((α j : ℕ) : ℂ) *
          sepsMoment ε h (α - Pi.single j 1) k η))) ≠ ⊤ := by
    intro α hα
    let u : Fin d → MixedCoeffField d d := fun j k η =>
      ((α j : ℕ) : ℂ) * sepsMoment ε h (α - Pi.single j 1) k η
    change weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry (shearDot t E u)) ≠ ⊤
    exact weightedCoeffSq_shearDot_vector_ne_top P hq0 ht E u hE1 hE2
      (by simpa only [u] using huLmeas α)
      (by simpa only [u] using huLfin α hα) (hsum u)
  have hlowSub : xlowNorm P (q0 - 1) (fun α => mixedCoeffUncurry
        (shearDot t E (fun j k η => ((α j : ℕ) : ℂ) *
          sepsMoment ε h (α - Pi.single j 1) k η)))
      ≤ peetreConst q0 * Φ * (uniqMomentCount d P * (K * X)) := by
    exact le_trans (xlowNorm_mono_exponent P (by linarith)
      (fun α => mixedCoeffUncurry (shearDot t E (fun j k η => ((α j : ℕ) : ℂ) *
        sepsMoment ε h (α - Pi.single j 1) k η))) hSLfin0) hshearL
  have hJfin1 : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (sepsMoment ε h β)) ≠ ⊤ := by
    intro β hβ
    exact (sobolevNormQ_sepsMoment_le_gain_one P hε (q0 + 1) h
      (mem_multiIndexLeDeg.mp hβ) hmeas
      (fun γ _ => by
        simpa only [add_sub_cancel_right] using
          hfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hβ))).1
  have htopMeas : ∀ β, AEStronglyMeasurable (mixedCoeffUncurry
      (shearDot t E (dtMul t (sepsMoment ε h β)))) (coeffMeasure d d) := by
    intro β
    exact aestronglyMeasurable_shearDot_coeffMeasure t E _
      (fun j k => aestronglyMeasurable_dtMul_fibre t _ j k (hJfib β k)) (hsum _)
  have htopFinSub : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 - 1)) (mixedCoeffUncurry
        (shearDot t E (dtMul t (sepsMoment ε h β)))) ≠ ⊤ := by
    intro β hβ
    have hud : ∀ j, weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMul t (sepsMoment ε h β) j)) ≠ ⊤ :=
      fun j => (sobolevNormQ_dtMul_le q0 t _ j (hJfin1 β hβ)).1
    have hs0 := weightedCoeffSq_shearDot_vector_ne_top P hq0 ht E _ hE1 hE2
      (fun j k => aestronglyMeasurable_dtMul_fibre t _ j k (hJfib β k)) hud (hsum _)
    exact weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ hs0
  have hFsplit : ∀ β,
      F β = shearDot t E (dtMul t (sepsMoment ε h β))
        + shearDot t E (fun j k η => ((β j : ℕ) : ℂ) *
            sepsMoment ε h (β - Pi.single j 1) k η) := by
    intro β
    funext k η
    have hfull : ShearSummable t E (dtMul t (sepsMoment ε h β)) := hsum _
    have hlow : ShearSummable t E (fun j k' η' => ((β j : ℕ) : ℂ) *
        sepsMoment ε h (β - Pi.single j 1) k' η') := hsum _
    exact shearDot_dtMoment_split t E (sepsMoment ε h) β k η
      (hfull.summable_shearTerm k η) (hlow.summable_shearTerm k η)
  have hFnorm : xlowNorm P (q0 - 1) (fun β => mixedCoeffUncurry (F β))
      ≤ (1 + t) * (d : ℝ) * peetreConst q0 * Φ * (K * X)
          + peetreConst q0 * Φ * (uniqMomentCount d P * (K * X)) := by
    rw [xlowNorm_def]
    have hper : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ (q0 - 1) (mixedCoeffUncurry (F β))
          ≤ sobolevNormQ (q0 - 1) (mixedCoeffUncurry
              (shearDot t E (dtMul t (sepsMoment ε h β))))
            + sobolevNormQ (q0 - 1) (mixedCoeffUncurry
              (shearDot t E (fun j k η => ((β j : ℕ) : ℂ) *
                sepsMoment ε h (β - Pi.single j 1) k η))) := by
      intro β hβ
      rw [hFsplit β]
      exact sobolevNormQ_add_le (q0 - 1) (htopMeas β) (hSLmeas β)
        (htopFinSub β hβ)
        (weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (hSLfin0 β hβ))
    refine le_trans (Finset.sum_le_sum hper) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add htopSum hlowSub
  have hOuter : xlowNorm P q0 (fun α =>
        mixedCoeffUncurry (sepsMomentRem ε F α))
      ≤ K * ((1 + t) * (d : ℝ) * peetreConst q0 * Φ * (K * X)
          + peetreConst q0 * Φ * (uniqMomentCount d P * (K * X))) := by
    have hb := xlowNorm_sepsMomentRem_le_gain_one P hε (q0 - 1) F hFmeas hFfinSub
    have hNm0 : 0 ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hG0 := (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
    have hcoef : ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) ^ 2
        * Nonlinear.GammaConst d (Nat.floor P.m) ≤ K := by
      dsimp [K, regMomentConst]
      nlinarith
    have hb' : xlowNorm P q0 (fun α => mixedCoeffUncurry (sepsMomentRem ε F α))
        ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) ^ 2
          * Nonlinear.GammaConst d (Nat.floor P.m)
          * xlowNorm P (q0 - 1) (fun α => mixedCoeffUncurry (F α)) := by
      simpa only [sub_add_cancel] using hb
    refine le_trans hb' ?_
    exact le_trans (mul_le_mul_of_nonneg_right hcoef
      (xlowNorm_nonneg P (q0 - 1) _))
      (mul_le_mul_of_nonneg_left hFnorm hK0)
  have hSRmeas : ∀ α, AEStronglyMeasurable (mixedCoeffUncurry
      (shearDot t E (dtMul t (sepsMomentRem ε h α)))) (coeffMeasure d d) :=
    fun α => aestronglyMeasurable_shearDot_coeffMeasure t E _ (huRmeas α) (hsum _)
  have hSRfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t E (dtMul t (sepsMomentRem ε h α)))) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_shearDot_vector_ne_top P hq0 ht E _ hE1 hE2
      (huRmeas α) (huRfin α hα) (hsum _)
  have hSepsR : xlowNorm P q0 (fun α => mixedCoeffUncurry
        (Seps ε (shearDot t E (dtMul t (sepsMomentRem ε h α)))))
      ≤ peetreConst q0 * Φ * ((1 + t) * (d : ℝ) * (K * X)) :=
    le_trans (xlowNorm_Seps_le P q0 ε _ hSRfin) hshearR
  have hSepsL : xlowNorm P q0 (fun α => mixedCoeffUncurry
        (Seps ε (shearDot t E (fun j k η => ((α j : ℕ) : ℂ) *
          sepsMoment ε h (α - Pi.single j 1) k η))))
      ≤ peetreConst q0 * Φ * (uniqMomentCount d P * (K * X)) :=
    le_trans (xlowNorm_Seps_le P q0 ε _ hSLfin0) hshearL
  rw [xlowNorm_def]
  have hper : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry (regTransportRemainder ε t E h α))
        ≤ sobolevNormQ q0 (mixedCoeffUncurry
            (Seps ε (shearDot t E (dtMul t (sepsMomentRem ε h α)))))
          + sobolevNormQ q0 (mixedCoeffUncurry
            (Seps ε (shearDot t E (fun j k η => ((α j : ℕ) : ℂ) *
              sepsMoment ε h (α - Pi.single j 1) k η))))
          + sobolevNormQ q0 (mixedCoeffUncurry (sepsMomentRem ε F α)) := by
    intro α hα
    have hmRf : ∀ k : LatticeVec d, AEStronglyMeasurable
        (shearDot t E (dtMul t (sepsMomentRem ε h α)) k) volume := by
      intro k
      exact aestronglyMeasurable_shearDot t E _ (huRmeas α) k
        (Filter.Eventually.of_forall fun η =>
          (hsum (dtMul t (sepsMomentRem ε h α))).summable_shearTerm k η)
    have hmLf : ∀ k : LatticeVec d, AEStronglyMeasurable
        (shearDot t E (fun j k' η' => ((α j : ℕ) : ℂ) *
          sepsMoment ε h (α - Pi.single j 1) k' η') k) volume := by
      intro k
      let uL : Fin d → MixedCoeffField d d := fun j k' η' =>
        ((α j : ℕ) : ℂ) * sepsMoment ε h (α - Pi.single j 1) k' η'
      change AEStronglyMeasurable (shearDot t E uL k) volume
      exact aestronglyMeasurable_shearDot t E uL
        (by simpa only [uL] using huLmeas α) k
        (Filter.Eventually.of_forall fun η => (hsum uL).summable_shearTerm k η)
    have hmR : AEStronglyMeasurable (mixedCoeffUncurry
        (Seps ε (shearDot t E (dtMul t (sepsMomentRem ε h α)))))
        (coeffMeasure d d) :=
      aestronglyMeasurable_coeffMeasure_of_forall_slice
        (fun k => aestronglyMeasurable_Seps ε _ hmRf k)
    have hmL : AEStronglyMeasurable (mixedCoeffUncurry
        (Seps ε (shearDot t E (fun j k' η' => ((α j : ℕ) : ℂ) *
          sepsMoment ε h (α - Pi.single j 1) k' η')))) (coeffMeasure d d) :=
      aestronglyMeasurable_coeffMeasure_of_forall_slice
        (fun k => aestronglyMeasurable_Seps ε _ hmLf k)
    have hmO : AEStronglyMeasurable (mixedCoeffUncurry (sepsMomentRem ε F α))
        (coeffMeasure d d) := by
      have hfun : mixedCoeffUncurry (sepsMomentRem ε F α) =
          ∑ γ ∈ (Finset.Iic α).erase 0,
            mixedCoeffUncurry (sepsMomentTerm ε α γ (F (α - γ))) := by
        funext p
        rcases p with ⟨k, η⟩
        rw [Finset.sum_apply]
        rfl
      rw [hfun]
      exact Finset.aestronglyMeasurable_sum _ fun γ _ =>
        aestronglyMeasurable_sepsMomentTerm ε α γ _ (hFmeas (α - γ))
    have hfR := weightedCoeffSq_Seps_gain_ne_top 0 hε
      (shearDot t E (dtMul t (sepsMomentRem ε h α))) (by
        simpa using hSRfin α hα)
    have hfL := weightedCoeffSq_Seps_gain_ne_top 0 hε
      (shearDot t E (fun j k η => ((α j : ℕ) : ℂ) *
        sepsMoment ε h (α - Pi.single j 1) k η)) (by
          simpa using hSLfin0 α hα)
    have hfO := (sobolevNormQ_sepsMomentRem_le_gain_one P hε (q0 - 1) F α
      (mem_multiIndexLeDeg.mp hα) hFmeas
      (fun γ hγ => hFfinSub _ (Nonlinear.mem_multiIndexLeDeg_sub γ hα))).1
    have hfO' : weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (sepsMomentRem ε F α)) ≠ ⊤ := by
      simpa only [sub_add_cancel] using hfO
    have hdef : mixedCoeffUncurry (regTransportRemainder ε t E h α) =
        (mixedCoeffUncurry (Seps ε
            (shearDot t E (dtMul t (sepsMomentRem ε h α))))
          + mixedCoeffUncurry (Seps ε (shearDot t E (fun j k η =>
              ((α j : ℕ) : ℂ) * sepsMoment ε h
                (α - Pi.single j 1) k η))))
          + mixedCoeffUncurry (sepsMomentRem ε F α) := by
      funext p
      rcases p with ⟨k, η⟩
      rfl
    rw [hdef]
    exact le_trans (sobolevNormQ_add_le q0 (hmR.add hmL) hmO
      (weightedCoeffSq_add_ne_top (measurable_sobolevWeight q0) hmR hmL hfR hfL) hfO')
      (add_le_add_left (sobolevNormQ_add_le q0 hmR hmL hfR hfL)
        (sobolevNormQ q0 (mixedCoeffUncurry (sepsMomentRem ε F α))))
  refine le_trans (Finset.sum_le_sum hper) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← xlowNorm_def,
    ← xlowNorm_def, ← xlowNorm_def]
  refine le_trans (add_le_add (add_le_add hSepsR hSepsL) hOuter) ?_
  have hdU : (d : ℝ) ≤ uniqMomentCount d P := by
    have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg]
      simp
    have hcN : 1 ≤ (multiIndexLeDeg d (Nat.floor P.m)).card :=
      Finset.one_le_card.mpr ⟨0, hz⟩
    have hc : (1 : ℝ) ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := by
      exact_mod_cast hcN
    have hm : (1 : ℝ) ≤ 1 + (Nat.floor P.m : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hcd : (d : ℝ) ≤
        ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * d := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hd0
    have hcd0 : 0 ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * d :=
      mul_nonneg (Nat.cast_nonneg _) hd0
    have hcdm : ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * d ≤
        ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * d *
          (1 + (Nat.floor P.m : ℝ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm hcd0
    rw [uniqMomentCount]
    exact le_trans hcd hcdm
  have hp0 := peetreConst_nonneg q0
  have hu0 := uniqMomentCount_nonneg d P
  exact regTransport_scalar_bound hp0 hΦ0 ht hK0 hu0 hX0 hdU

end

end Limit

end LandauDamping
