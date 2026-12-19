import LandauDamping.Limit.RegCauchy.LinTransport
import LandauDamping.Limit.RegularizerError.Combined

/-!
# P15 Layer D-E — the regularized linear pairing estimate

The transport and Gaussian moment bookkeeping is isolated in `LinTransport`; this module carries
the public pairing surface and its final constant assembly.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

private theorem sobolevMulCoeff_Seps_comm_lin (q ε : ℝ) (g : MixedCoeffField d d) :
    sobolevMulCoeff q (Seps ε g) = Seps ε (sobolevMulCoeff q g) := by
  funext k η
  simp only [sobolevMulCoeff_apply, Seps_apply]
  ring

private theorem RegClass.hfin_one_lin {P : LDParameters d} {ε : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P ε W} (C : RegClass P ε W q0 T M C_W gamma N S)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (S.a t α)) ≠ ⊤ :=
  weightedCoeffSq_ne_top_of_exponent_le (q0_add_one_le_pmidOf q0 d) _
    (C.hfin t ht α hα).1

theorem RegClass.hfin_zero_lin {P : LDParameters d} {ε : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P ε W} (C : RegClass P ε W q0 T M C_W gamma N S)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (S.a t α)) ≠ ⊤ :=
  weightedCoeffSq_ne_top_of_exponent_le
    (le_trans (by linarith) (q0_add_one_le_pmidOf q0 d)) _ (C.hfin t ht α hα).1

/-- Fibrewise `q0`-weighted integrability descended from the intermediate-order licence. -/
theorem RegClass.hL2_zero_lin {P : LDParameters d} {ε : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P ε W} (C : RegClass P ε W q0 T M C_W gamma N S)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (k : LatticeVec d) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight q0 0 0 k ξ * ‖S.a t α k ξ‖) ^ 2) := by
  have hm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight q0 0 0 k ξ * ‖S.a t α k ξ‖) ^ 2) volume :=
    (((measurable_sobolevGevreyWeight q0 0 0 k).aestronglyMeasurable.mul
      (C.hmeasfib t ht α k).norm).pow 2)
  refine Integrable.mono' (C.hL2 t ht k α hα) hm ?_
  filter_upwards with ξ
  have hs : 0 ≤ sobolevGevreyWeight q0 0 0 k ξ * ‖S.a t α k ξ‖ :=
    mul_nonneg (sobolevGevreyWeight_pos _ _ _ _ _).le (norm_nonneg _)
  have hw := sobolevGevreyWeight_mono_sigma
    (le_trans (by linarith) (q0_add_one_le_pmidOf q0 d)) 0 0 k ξ
  have hle := mul_le_mul_of_nonneg_right hw (norm_nonneg (S.a t α k ξ))
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hs]
  nlinarith

/-- Mode bounds for the regularized field of a difference of two regularized profiles. -/
theorem regDiff_fieldModeBounds (P : LDParameters d) {ε ε' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P ε W} {S' : RegProfileSolution P ε' W}
    (C : RegClass P ε W q0 T M C_W gamma N S)
    (C' : RegClass P ε' W q0 T M C_W gamma N S') {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (j : Fin d) :
    Summable (fun k : LatticeVec d =>
        ‖fieldCoeff ε W ((S.a t - S'.a t) 0) t k j‖)
      ∧ (∑' k : LatticeVec d,
          ‖fieldCoeff ε W ((S.a t - S'.a t) 0) t k j‖)
          ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
            * xlowNorm P q0 (fun α => mixedCoeffUncurry ((S.a t - S'.a t) α))
      ∧ Summable (fun k : LatticeVec d =>
          (latticeBracket k ^ q0 *
            ‖fieldCoeff ε W ((S.a t - S'.a t) 0) t k j‖) ^ 2)
      ∧ Real.sqrt (∑' k : LatticeVec d,
          (latticeBracket k ^ q0 *
            ‖fieldCoeff ε W ((S.a t - S'.a t) 0) t k j‖) ^ 2)
          ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma
            * xlowNorm P q0 (fun α => mixedCoeffUncurry ((S.a t - S'.a t) α)) := by
  let D := S.a t - S'.a t
  have hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) D :=
    isVelocityMomentFamilyOn_sub _ (fun α hα => S.hvel t α hα)
      (fun α hα => S'.hvel t α hα)
      (C.hareg t ht) (C'.hareg t ht)
  have hreg : ∀ k, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * D 0 k (xToEuclidean ζ)) := by
    intro k
    simpa only [D, Pi.sub_apply, mul_sub] using
      S3RegX_sub (Nat.floor P.m) (C.hS3 t ht k) (C'.hS3 t ht k)
  have hL2 : ∀ k α, α ∈ multiIndexLeDeg d (Nat.floor P.m) → Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q0 0 0 k ξ * ‖D α k ξ‖) ^ 2) := by
    intro k α hα
    exact integrable_weight_norm_sq_sub (sobolevGevreyWeight q0 0 0)
      (fun k' => measurable_sobolevGevreyWeight q0 0 0 k')
      (S.a t α) (S'.a t α) k (C.hmeasfib t ht α k) (C'.hmeasfib t ht α k)
      (C.hL2_zero_lin ht k hα) (C'.hL2_zero_lin ht k hα)
  have hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (D α)) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      (S.hmeas t α) (S'.hmeas t α)
      (C.hfin_zero_lin ht hα) (C'.hfin_zero_lin ht hα)
  have hint : ∀ k η, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (η - ξ) : ℂ) * D 0 k ξ) := by
    intro k η
    have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg]
      simp
    have hL2' := mixedCoeffL2_of_gevrey_ne_top P t (S'.a t 0) (C'.hfin t ht 0 hz).2
    have hi' := integrable_thetaepsHeat_mul_fiber C.heps (S'.a t 0)
      (C'.hmeasfib t ht 0) hL2' k η
    simpa only [D, Pi.sub_def, mul_sub] using
      (C.hint_zero_at C.heps t ht k η).sub hi'
  have h1 := fieldCoeff_l1_le_xlowNorm P C.hq C.hq0 C.hCW C.hgam W C.hW
    D hvel hreg hL2 hfin C.heps hint t j
  have h2 := fieldCoeff_l2_weighted_le_xlowNorm P C.hq C.hq0 C.hCW C.hgam W C.hW
    D hvel hreg hL2 hfin C.heps hint t j
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem reg_fieldModeBounds (P : LDParameters d) {ε : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P ε W}
    (C : RegClass P ε W q0 T M C_W gamma N S) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (j : Fin d) :
    Summable (fun k : LatticeVec d => ‖fieldCoeff ε W (S.a t 0) t k j‖)
      ∧ (∑' k : LatticeVec d, ‖fieldCoeff ε W (S.a t 0) t k j‖)
          ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
            * xlowNorm P q0 (fun α => mixedCoeffUncurry (S.a t α))
      ∧ Summable (fun k : LatticeVec d =>
          (latticeBracket k ^ q0 * ‖fieldCoeff ε W (S.a t 0) t k j‖) ^ 2)
      ∧ Real.sqrt (∑' k : LatticeVec d,
          (latticeBracket k ^ q0 * ‖fieldCoeff ε W (S.a t 0) t k j‖) ^ 2)
          ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma
            * xlowNorm P q0 (fun α => mixedCoeffUncurry (S.a t α)) := by
  have h1 := fieldCoeff_l1_le_xlowNorm P C.hq C.hq0 C.hCW C.hgam W C.hW
    (S.a t) (fun α hα => S.hvel t α hα) (C.hS3 t ht)
    (fun k α hα => C.hL2_zero_lin ht k hα) (fun α hα => C.hfin_zero_lin ht hα)
    C.heps (C.hint_zero_at C.heps t ht) t j
  have h2 := fieldCoeff_l2_weighted_le_xlowNorm P C.hq C.hq0 C.hCW C.hgam W C.hW
    (S.a t) (fun α hα => S.hvel t α hα) (C.hS3 t ht)
    (fun k α hα => C.hL2_zero_lin ht k hα) (fun α hα => C.hfin_zero_lin ht hα)
    C.heps (C.hint_zero_at C.heps t ht) t j
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private theorem regFieldPhi_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma t Z : ℝ} (hq0 : q0Admissible P q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (ht : 0 ≤ t) (hZ0 : 0 ≤ Z) :
    fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * Z
        + (Real.sqrt 2 * jbr t) ^ q0
          * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Z)
          * latticeBracketConst d q0
      ≤ uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * Z := by
  have hq00 : 0 ≤ q0 := hq0.pos.le
  have hside0 : (d : ℝ) / 2 < q0 + gamma - ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero]
    linarith [hq0.lt_of_dim]
  have hfS0 : 0 ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
    fieldSumConst_nonneg (Pw := q0) (gamma := gamma) hq hCW hside0
  have hfL0 : 0 ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma :=
    fieldL2Const_nonneg (Pw := q0) (gamma := gamma) d (Nat.floor P.m) hq hCW
  have hdhalf : (d : ℝ) / 2 < q0 := by linarith [hq0.lt_of_dim]
  have hlb0 := (latticeBracketConst_pos hdhalf).le
  have hone : (1 : ℝ) ≤ (1 + t) ^ (q0 + 1) :=
    one_le_one_add_rpow ht (by linarith)
  have hz := sqrt_two_jbr_rpow_le (p := q0) (r := q0 + 1) ht hq00 (by linarith)
  have e1 : fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * Z
      ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
          * (1 + t) ^ (q0 + 1) * Z := by
    have h := mul_le_mul_of_nonneg_left hone hfS0
    rw [mul_one] at h
    exact mul_le_mul_of_nonneg_right h hZ0
  have e2 : (Real.sqrt 2 * jbr t) ^ q0
          * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma * Z)
          * latticeBracketConst d q0
      ≤ Real.sqrt 2 ^ q0 * fieldL2Const d (Nat.floor P.m) q0 C_W gamma
          * latticeBracketConst d q0 * (1 + t) ^ (q0 + 1) * Z := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hz (mul_nonneg hfL0 hZ0)) hlb0) ?_
    ring_nf
    exact le_rfl
  rw [uniqFieldConst]
  nlinarith [e1, e2]

private theorem regTransportRemainder_meas_fin (P : LDParameters d) {q0 : ℝ}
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
    (hfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (h α)) ≠ ⊤)
    (hfin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (h α)) ≠ ⊤)
    (hsum : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t E u)
    (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    AEStronglyMeasurable
        (mixedCoeffUncurry (regTransportRemainder ε t E h α)) (coeffMeasure d d)
      ∧ weightedCoeffSq (sobolevWeight q0)
          (mixedCoeffUncurry (regTransportRemainder ε t E h α)) ≠ ⊤ := by
  classical
  let F : (Fin d → ℕ) → MixedCoeffField d d :=
    fun β => shearDot t E (dtMoment t (sepsMoment ε h) β)
  have hJfib : ∀ β k, AEStronglyMeasurable (sepsMoment ε h β k) volume :=
    fun β k => aestronglyMeasurable_sepsMoment_fibre ε h β k (fun γ => hmeasfib γ k)
  have huFmeas : ∀ β j k,
      AEStronglyMeasurable (dtMoment t (sepsMoment ε h) β j k) volume :=
    fun β j k => aestronglyMeasurable_dtMoment_fibre t (sepsMoment ε h) β j k
      (hJfib β k) (hJfib (β - Pi.single j 1) k)
  have huFfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMoment t (sepsMoment ε h) β j)) ≠ ⊤ := by
    intro β hβ j
    exact (sobolevNormQ_dtMoment_sepsMoment_le P hε q0 t h
      (mem_multiIndexLeDeg.mp hβ) j hmeas hfin0).1
  have hFmeas : ∀ β, AEStronglyMeasurable (mixedCoeffUncurry (F β))
      (coeffMeasure d d) := fun β =>
    aestronglyMeasurable_shearDot_coeffMeasure t E _ (huFmeas β) (hsum _)
  have hFfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (F β)) ≠ ⊤ := by
    intro β hβ
    exact weightedCoeffSq_shearDot_vector_ne_top P hq0 ht E _ hE1 hE2
      (huFmeas β) (huFfin β hβ) (hsum _)
  have hmFull : AEStronglyMeasurable
      (mixedCoeffUncurry (sepsMoment ε F α)) (coeffMeasure d d) :=
    aestronglyMeasurable_sepsMoment ε F α hFmeas
  have hfFull : weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry (sepsMoment ε F α)) ≠ ⊤ :=
    (sobolevNormQ_sepsMoment_le hε q0 F α hFmeas
      (fun γ _ => hFfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hα))).1
  have hSfib : ∀ k, AEStronglyMeasurable (Seps ε (h α) k) volume :=
    aestronglyMeasurable_Seps ε (h α) (hmeasfib α)
  have hSfin1 : weightedCoeffSq (sobolevWeight (q0 + 1))
      (mixedCoeffUncurry (Seps ε (h α))) ≠ ⊤ :=
    weightedCoeffSq_Seps_gain_ne_top 0 hε (h α) (by simpa using hfin1 α hα)
  have huTopMeas : ∀ j k,
      AEStronglyMeasurable (dtMul t (Seps ε (h α)) j k) volume :=
    fun j k => aestronglyMeasurable_dtMul_fibre t _ j k (hSfib k)
  have huTopFin : ∀ j, weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry (dtMul t (Seps ε (h α)) j)) ≠ ⊤ :=
    fun j => (sobolevNormQ_dtMul_le q0 t _ j hSfin1).1
  have hmShear : AEStronglyMeasurable (mixedCoeffUncurry
      (shearDot t E (dtMul t (Seps ε (h α))))) (coeffMeasure d d) :=
    aestronglyMeasurable_shearDot_coeffMeasure t E _ huTopMeas (hsum _)
  have hfShear : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
      (shearDot t E (dtMul t (Seps ε (h α))))) ≠ ⊤ :=
    weightedCoeffSq_shearDot_vector_ne_top P hq0 ht E _ hE1 hE2
      huTopMeas huTopFin (hsum _)
  have hmShearFib : ∀ k, AEStronglyMeasurable
      (shearDot t E (dtMul t (Seps ε (h α))) k) volume := by
    intro k
    exact aestronglyMeasurable_shearDot t E _ huTopMeas k
      (Filter.Eventually.of_forall fun η => (hsum _).summable_shearTerm k η)
  have hmTop : AEStronglyMeasurable
      (mixedCoeffUncurry (regTransportTop ε t E h α)) (coeffMeasure d d) :=
    aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
      aestronglyMeasurable_Seps ε _ hmShearFib k
  have hfTop : weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry (regTransportTop ε t E h α)) ≠ ⊤ :=
    weightedCoeffSq_Seps_gain_ne_top 0 hε _ (by simpa using hfShear)
  have heq := regTransport_eq_top_add_remainder ε t E h α
    (hsum _) (hsum _) (hsum _)
  have hrem : regTransportRemainder ε t E h α = sepsMoment ε F α
      - regTransportTop ε t E h α := by
    rw [heq]
    abel
  rw [hrem]
  exact ⟨hmFull.sub hmTop,
    weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      hmFull hmTop hfFull hfTop⟩

theorem regTransportFull_meas_fin (P : LDParameters d) {q0 : ℝ}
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
    (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    AEStronglyMeasurable (mixedCoeffUncurry
        (sepsMoment ε (fun β => shearDot t E
          (dtMoment t (sepsMoment ε h) β)) α)) (coeffMeasure d d)
      ∧ weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
          (sepsMoment ε (fun β => shearDot t E
            (dtMoment t (sepsMoment ε h) β)) α)) ≠ ⊤ := by
  let F : (Fin d → ℕ) → MixedCoeffField d d :=
    fun β => shearDot t E (dtMoment t (sepsMoment ε h) β)
  have hJfib : ∀ β k, AEStronglyMeasurable (sepsMoment ε h β k) volume :=
    fun β k => aestronglyMeasurable_sepsMoment_fibre ε h β k (fun γ => hmeasfib γ k)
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
  have hFfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (F β)) ≠ ⊤ := by
    intro β hβ
    exact weightedCoeffSq_shearDot_vector_ne_top P hq0 ht E _ hE1 hE2
      (huFmeas β) (huFfin β hβ) (hsum _)
  exact ⟨aestronglyMeasurable_sepsMoment ε F α hFmeas,
    (sobolevNormQ_sepsMoment_le hε q0 F α hFmeas
      (fun γ _ => hFfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hα))).1⟩

theorem xlowNorm_regTransportFull_le (P : LDParameters d) {q0 : ℝ}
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
    (hfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (h α)) ≠ ⊤)
    (hfin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (h α)) ≠ ⊤)
    (hsum : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t E u)
    {A B : ℝ} (hB0 : 0 ≤ B)
    (hA : ∀ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) ≤ A)
    (hB : ∀ j : Fin d,
      Real.sqrt (∑' l : LatticeVec d,
        (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) ≤ B) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry
        (sepsMoment ε (fun β => shearDot t E
          (dtMoment t (sepsMoment ε h) β)) α))
      ≤ peetreConst q0
          * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * ((1 + t) * (d : ℝ) * xlowNorm P (q0 + 1)
              (fun α => mixedCoeffUncurry (h α)))
        + 4 * peetreConst q0
          * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * (1 + t) * (1 + regMomentConst d P) ^ 2
          * uniqMomentCount d P
          * xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) := by
  classical
  have htop := xlowNorm_regTransportTop_le P hq0 hε ht E h hE1 hE2
    hmeas hmeasfib hfin1 hsum hB0 hA hB
  have hrem := xlowNorm_regTransportRemainder_le P hq0 hε ht E h hE1 hE2
    hmeas hmeasfib hfin0 hsum hB0 hA hB
  rw [xlowNorm_def]
  have hper : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry
          (sepsMoment ε (fun β => shearDot t E
            (dtMoment t (sepsMoment ε h) β)) α))
        ≤ sobolevNormQ q0 (mixedCoeffUncurry (regTransportTop ε t E h α))
          + sobolevNormQ q0
              (mixedCoeffUncurry (regTransportRemainder ε t E h α)) := by
    intro α hα
    have hmf := regTransportFull_meas_fin P hq0 hε ht E h hE1 hE2
      hmeas hmeasfib hfin0 hsum α hα
    have hmr := regTransportRemainder_meas_fin P hq0 hε ht E h hE1 hE2
      hmeas hmeasfib hfin0 hfin1 hsum α hα
    have heq := regTransport_eq_top_add_remainder ε t E h α
      (hsum _) (hsum _) (hsum _)
    have htopEq : regTransportTop ε t E h α =
        sepsMoment ε (fun β => shearDot t E
          (dtMoment t (sepsMoment ε h) β)) α
          - regTransportRemainder ε t E h α := by
      rw [heq]
      abel
    have hmt : AEStronglyMeasurable
        (mixedCoeffUncurry (regTransportTop ε t E h α)) (coeffMeasure d d) := by
      rw [htopEq]
      exact hmf.1.sub hmr.1
    have hft : weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (regTransportTop ε t E h α)) ≠ ⊤ := by
      rw [htopEq]
      exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
        hmf.1 hmr.1 hmf.2 hmr.2
    rw [heq]
    exact sobolevNormQ_add_le q0 hmt hmr.1 hft hmr.2
  refine le_trans (Finset.sum_le_sum hper) ?_
  rw [Finset.sum_add_distrib, ← xlowNorm_def, ← xlowNorm_def]
  exact add_le_add htop hrem

private theorem sum_sobolev_product_le_xlow (P : LDParameters d) (q r : ℝ)
    (f g : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q (f α) * sobolevNormQ r (g α)
      ≤ xlowNorm P q f * xlowNorm P r g := by
  rw [xlowNorm_def, xlowNorm_def]
  exact sum_mul_le_sum_mul_sum _ _ _
    (fun α _ => sobolevNormQ_nonneg q (f α))
    (fun α _ => sobolevNormQ_nonneg r (g α))

private theorem dim_le_uniqMomentCount (P : LDParameters d) :
    (d : ℝ) ≤ uniqMomentCount d P := by
  have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg]
    simp
  have hc : 1 ≤ (multiIndexLeDeg d (Nat.floor P.m)).card :=
    Finset.card_pos.mpr ⟨0, hz⟩
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hm : 0 ≤ (Nat.floor P.m : ℝ) := Nat.cast_nonneg _
  have hcR : (1 : ℝ) ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := by
    exact_mod_cast hc
  have hm1 : (1 : ℝ) ≤ 1 + (Nat.floor P.m : ℝ) := by linarith
  rw [uniqMomentCount]
  calc
    (d : ℝ) = 1 * d * 1 := by ring
    _ ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * d
        * (1 + (Nat.floor P.m : ℝ)) := by gcongr

private theorem one_le_one_add_sq {x : ℝ} (hx : 0 ≤ x) : 1 ≤ (1 + x) ^ 2 := by
  nlinarith [sq_nonneg x]

private theorem reg_coeff_dom {R PF Q : ℝ} (hR : 1 ≤ R) (hPF : 0 ≤ PF) (hQ : 0 ≤ Q) :
    (2 + 8 * R) * PF + Q ≤ 8 * R * (3 * PF + Q) := by
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **`prop:P15-cauchy`, the regularized linear energy-pairing bound.**

The zero Gaussian-derivative background transport term is replaced exactly by its commutator.
All nonzero Gaussian derivatives are estimated by `regTransportRemainder`; the difference-field
transport is controlled by the full top-plus-remainder estimate. -/
theorem reg_lin_pairing_le (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {ε ε' : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P ε W) (S' : RegProfileSolution P ε' W)
    (C : RegClass P ε W q0 T M C_W gamma N S)
    (C' : RegClass P ε' W q0 T M C_W gamma N S')
    (L : RegDiffLicense P W q0 T S S') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        2 * (coeffPairing (sobolevMulCoeff q0 ((S.a t - S'.a t) α))
          (sobolevMulCoeff q0 (diffLinMoment ε W t (S.a t) (S'.a t)
            (gradVCoeff S.f0 α) α))).re
      ≤ 2 * xlowNorm P q0 (fun α => mixedCoeffUncurry ((S.a t - S'.a t) α))
          * (regLinConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2)
            * xlowNorm P q0 (fun α => mixedCoeffUncurry ((S.a t - S'.a t) α))) := by
  classical
  obtain ⟨ht0, htT⟩ := ht
  have htmem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht0, htT⟩
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht0
  let D : (Fin d → ℕ) → MixedCoeffField d d := S.a t - S'.a t
  let Ed : LatticeVec d → Fin d → ℂ := fieldCoeff ε W (D 0) t
  let Es : LatticeVec d → Fin d → ℂ := fieldCoeff ε W (S.a t 0) t
  let X := xlowNorm P q0 (fun α => mixedCoeffUncurry (D α))
  have hX0 : 0 ≤ X := xlowNorm_nonneg P q0 _
  have hM0 : 0 ≤ M := le_trans (xlowNorm_nonneg P (q0 + 1) _)
    (C.hbound t htmem)
  have hDmeas : ∀ α, AEStronglyMeasurable (mixedCoeffUncurry (D α))
      (coeffMeasure d d) := fun α => (S.hmeas t α).sub (S'.hmeas t α)
  have hDfib : ∀ α k, AEStronglyMeasurable (D α k) volume :=
    fun α k => (C.hmeasfib t htI α k).sub (C'.hmeasfib t htI α k)
  have hDfin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (D α)) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight (q0 + 1))
      (S.hmeas t α) (S'.hmeas t α)
      (C.hfin_one_lin htI hα) (C'.hfin_one_lin htI hα)
  have hDfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (D α)) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (hDfin1 α hα)
  have hSfin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (S'.a t α)) ≠ ⊤ :=
    fun α hα => C'.hfin_one_lin htI hα
  have hSfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (S'.a t α)) ≠ ⊤ :=
    fun α hα => C'.hfin_zero_lin htI hα
  have hmodeD := fun j => regDiff_fieldModeBounds P C C' htI j
  have hmodeS := fun j => reg_fieldModeBounds P C htI j
  have hsumD : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t Ed u := by
    intro u
    exact shearSummable_reg C.heps W (D 0) t u
  have hsumS : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t Es u := by
    intro u
    exact shearSummable_reg C.heps W (S.a t 0) t u
  have hgradfib : ∀ α j k, AEStronglyMeasurable (gradVCoeff S.f0 α j k) volume :=
    fun α j k => aestronglyMeasurable_gradVCoeff_fibre S.f0 α j k
      (C.hf0measFibre α k) (C.hf0measFibre _ k)
  have hgradfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (gradVCoeff S.f0 α j)) ≠ ⊤ := by
    intro α hα j
    have hsub := mem_multiIndexLeDeg_sub_single hα j
    exact (sobolevNormQ_gradVCoeff_le q0 S.f0 α j (C.hf0meas α) (C.hf0meas _)
      (C.hf0 α hα).2
      (weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (C.hf0 _ hsub).2)).1
  let A : (Fin d → ℕ) → MixedCoeffField d d :=
    fun α => shearDot t Ed (gradVCoeff S.f0 α)
  let B : (Fin d → ℕ) → MixedCoeffField d d := fun α =>
    sepsMoment ε (fun β => shearDot t Ed (dtMoment t (sepsMoment ε (S'.a t)) β)) α
  let C1 : (Fin d → ℕ) → MixedCoeffField d d :=
    fun α => regTransportTop ε t Es D α
  let C2 : (Fin d → ℕ) → MixedCoeffField d d :=
    fun α => regTransportRemainder ε t Es D α
  let Comm : (Fin d → ℕ) → MixedCoeffField d d :=
    fun α => Seps ε (commCoeff q0 t Es (Seps ε (D α)))
  have hmA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (A α)) (coeffMeasure d d) :=
    fun α _ => aestronglyMeasurable_shearDot_coeffMeasure t Ed _ (hgradfib α) (hsumD _)
  have hfA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (A α)) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_shearDot_vector_ne_top P C.hq0 ht0 Ed _
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1)
      (hgradfib α) (hgradfin α hα) (hsumD _)
  have hmB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (B α)) (coeffMeasure d d) := by
    intro α hα
    exact (regTransportFull_meas_fin P C.hq0 C.heps ht0 Ed (S'.a t)
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1)
      (S'.hmeas t) (C'.hmeasfib t htI) hSfin0 hsumD α hα).1
  have hfB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (B α)) ≠ ⊤ := by
    intro α hα
    exact (regTransportFull_meas_fin P C.hq0 C.heps ht0 Ed (S'.a t)
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1)
      (S'.hmeas t) (C'.hmeasfib t htI) hSfin0 hsumD α hα).2
  have hmC2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (C2 α)) (coeffMeasure d d) := by
    intro α hα
    exact (regTransportRemainder_meas_fin P C.hq0 C.heps ht0 Es D
      (fun j => (hmodeS j).1) (fun j => (hmodeS j).2.2.1)
      hDmeas hDfib hDfin0 hDfin1 hsumS α hα).1
  have hfC2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (C2 α)) ≠ ⊤ := by
    intro α hα
    exact (regTransportRemainder_meas_fin P C.hq0 C.heps ht0 Es D
      (fun j => (hmodeS j).1) (fun j => (hmodeS j).2.2.1)
      hDmeas hDfib hDfin0 hDfin1 hsumS α hα).2
  have hmFullS : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
        (sepsMoment ε (fun β => shearDot t Es
          (dtMoment t (sepsMoment ε D) β)) α)) (coeffMeasure d d) := by
    intro α hα
    exact (regTransportFull_meas_fin P C.hq0 C.heps ht0 Es D
      (fun j => (hmodeS j).1) (fun j => (hmodeS j).2.2.1)
      hDmeas hDfib hDfin0 hsumS α hα).1
  have hfFullS : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (sepsMoment ε (fun β => shearDot t Es
          (dtMoment t (sepsMoment ε D) β)) α)) ≠ ⊤ := by
    intro α hα
    exact (regTransportFull_meas_fin P C.hq0 C.heps ht0 Es D
      (fun j => (hmodeS j).1) (fun j => (hmodeS j).2.2.1)
      hDmeas hDfib hDfin0 hsumS α hα).2
  have htopEq : ∀ α,
      C1 α = sepsMoment ε (fun β => shearDot t Es
          (dtMoment t (sepsMoment ε D) β)) α - C2 α := by
    intro α
    have heq := regTransport_eq_top_add_remainder ε t Es D α
      (hsumS _) (hsumS _) (hsumS _)
    dsimp [C1, C2]
    rw [heq]
    abel
  have hmC1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (C1 α)) (coeffMeasure d d) := by
    intro α hα
    rw [htopEq α]
    exact (hmFullS α hα).sub (hmC2 α hα)
  have hfC1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (C1 α)) ≠ ⊤ := by
    intro α hα
    rw [htopEq α]
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      (hmFullS α hα) (hmC2 α hα) (hfFullS α hα) (hfC2 α hα)
  have hmComm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (Comm α)) (coeffMeasure d d) := by
    intro α hα
    refine CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice ?_
    intro k
    let comm : MixedCoeffField d d := commCoeff q0 t Es (Seps ε (D α))
    have hcomm : AEStronglyMeasurable (mixedCoeffUncurry comm) (coeffMeasure d d) :=
      (L.hcancel t htmem α hα).hcommmeas
    exact aestronglyMeasurable_Seps ε comm
      (fun l => CylinderFourier.aestronglyMeasurable_slice_of_coeffMeasure hcomm l) k
  have hmodeN : ∀ j : Fin d,
      Summable (fun l : LatticeVec d =>
          latticeBracket l ^ (N : ℝ) * ‖Es l j‖) := by
    intro j
    have h := bareFieldCoeff_mode_sum_le_of_trace C.hq C.hCW C.hgam
      (hside_pmidOf C.hN C.hgam) W C.hW (S.a t) (Jeps ε (S.a t 0))
      (C.hL2 t htI) (fun α hα => (C.hfin t htI α hα).1) t j
      (fun k => trace_bound_Jeps C.heps (pmidOf_nonneg C.hq0.pos.le) C.hq
        (S.a t) (fun α hα => S.hvel t α hα) (C.hS3mid t htI)
        (C.hL2 t htI) (C.hint_zero_at C.heps t htI) t k)
    simpa only [Es, fieldCoeff_eq_bareFieldCoeff] using h.1
  have hEsN : Summable fun l : LatticeVec d =>
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖Es l j‖ := by
    have hs := summable_finsetSum
      (F := fun (j : Fin d) (l : LatticeVec d) => latticeBracket l ^ (N : ℝ) * ‖Es l j‖)
      (Finset.univ : Finset (Fin d)) (fun j _ => hmodeN j)
    refine hs.congr ?_
    intro l
    rw [Finset.mul_sum, ← C.hN]
  have hfComm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry (Comm α)) ≠ ⊤ := by
    intro α hα
    have hbase := weightedCoeffSq_zero_commCoeff_ne_top P C.hq0 (t := t)
      Es (Seps ε (D α))
      hEsN (fun k => aestronglyMeasurable_Seps ε (D α) (hDfib α) k)
      (weightedCoeffSq_Seps_gain_ne_top 0 C.heps (D α) (by simpa using hDfin0 α hα))
    simpa only [Comm, zero_add] using
      (weightedCoeffSq_Seps_gain_ne_top 0 C.heps
        (commCoeff q0 t Es (Seps ε (D α))) (by simpa using hbase))
  have hcancel : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      (coeffPairing (sobolevMulCoeff q0 (D α)) (sobolevMulCoeff q0 (C1 α))).re
        = (coeffPairing (sobolevMulCoeff q0 (D α)) (Comm α)).re := by
    intro α hα
    have hmain := re_coeffPairing_shearDot_dtMul_Seps_eq_comm q0 ε Es (D α)
      (fieldCoeff_conj ε W (S.a t 0) C.hWconj (C.hbconj t htI) t)
      (L.hcancel t htmem α hα)
    simpa only [C1, Comm, Es, D, regTransportTop,
      coeffPairing_Seps_symm, ← sobolevMulCoeff_Seps_comm_lin] using hmain
  have hF : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      diffLinMoment ε W t (S.a t) (S'.a t) (gradVCoeff S.f0 α) α
        = -A α - B α - C1 α - C2 α := by
    intro α _
    have heq := regTransport_eq_top_add_remainder ε t Es D α
      (hsumS _) (hsumS _) (hsumS _)
    funext k η
    change -(shearDot t Ed (gradVCoeff S.f0 α) k η)
        - sepsMoment ε (fun β => shearDot t Es
            (dtMoment t (sepsMoment ε D) β)) α k η
        - B α k η = _
    rw [heq]
    dsimp only [A, B, C1, C2]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  have hsplit := sum_two_re_pairing_le P D A B C1 C2 Comm
    (fun α => diffLinMoment ε W t (S.a t) (S'.a t) (gradVCoeff S.f0 α) α)
    hF (fun α _ => hDmeas α) hmA hmB hmC1 hmC2 hmComm hDfin0 hfA hfB hfC1 hfC2
    hfComm hcancel
  have hp0 : 0 ≤ peetreConst q0 := peetreConst_nonneg q0
  have hfs0 : 0 ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma := by
    exact fieldSumConst_nonneg (Pw := q0) (gamma := gamma) C.hq C.hCW (by
      rw [Nat.cast_zero]
      linarith [C.hq0.lt_of_dim, C.hgam])
  have hfl0 : 0 ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma :=
    fieldL2Const_nonneg (Pw := q0) (gamma := gamma)
      d (Nat.floor P.m) C.hq C.hCW
  have huf0 : 0 ≤ uniqFieldConst d P q0 C_W gamma :=
    uniqFieldConst_nonneg d P C.hq C.hq0 C.hCW C.hgam
  have hu0 : 0 ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
  have hk0 : 0 ≤ regMomentConst d P := regMomentConst_nonneg d P
  have hr0 : 0 ≤ (1 + regMomentConst d P) ^ 2 := sq_nonneg _
  have htone0 : 0 ≤ 1 + t := by linarith
  have htp10 : 0 ≤ (1 + t) ^ (q0 + 1) := Real.rpow_nonneg htone0 _
  have hphiD := regFieldPhi_le P C.hq C.hq0 C.hCW C.hgam ht0 hX0
  have hgrad := sum_sobolevNormQ_gradVCoeff_le P S.f0 C.hf0meas
    (fun α hα => (C.hf0 α hα).2) C.hf0boundOne hM0
  have hgrad0 : 0 ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
      sobolevNormQ q0 (mixedCoeffUncurry (gradVCoeff S.f0 α j)) :=
    Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => sobolevNormQ_nonneg _ _
  have hAnorm0 := xlowNorm_shearDot_le_of_field_bounds P C.hq0 ht0 Ed
    (fun α => gradVCoeff S.f0 α) (fun j => (hmodeD j).1)
    (fun j => (hmodeD j).2.2.1) hgradfib hgradfin
    (fun α _ => hsumD _) (mul_nonneg hfl0 hX0)
    (fun j => (hmodeD j).2.1) (fun j => (hmodeD j).2.2.2)
  have hAnorm : xlowNorm P q0 (fun α => mixedCoeffUncurry (A α))
      ≤ peetreConst q0
          * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
          * (uniqMomentCount d P * M) := by
    refine le_trans (by simpa only [A] using hAnorm0) ?_
    gcongr
  have hS'1 : xlowNorm P (q0 + 1)
      (fun α => mixedCoeffUncurry (S'.a t α)) ≤ M := C'.hbound t htmem
  have hS'10 : 0 ≤ xlowNorm P (q0 + 1)
      (fun α => mixedCoeffUncurry (S'.a t α)) := xlowNorm_nonneg P (q0 + 1) _
  have hS'0 : xlowNorm P q0
      (fun α => mixedCoeffUncurry (S'.a t α)) ≤ M :=
    le_trans (xlowNorm_mono_exponent P (by linarith) _ hSfin1) hS'1
  have hS'00 : 0 ≤ xlowNorm P q0
      (fun α => mixedCoeffUncurry (S'.a t α)) := xlowNorm_nonneg P q0 _
  have hBnorm0 := xlowNorm_regTransportFull_le P C.hq0 C.heps ht0 Ed (S'.a t)
    (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1)
    (S'.hmeas t) (C'.hmeasfib t htI) hSfin0 hSfin1 hsumD
    (mul_nonneg hfl0 hX0) (fun j => (hmodeD j).2.1)
    (fun j => (hmodeD j).2.2.2)
  have hBnorm : xlowNorm P q0 (fun α => mixedCoeffUncurry (B α))
      ≤ peetreConst q0
          * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
          * ((1 + t) * (d : ℝ) * M)
        + 4 * peetreConst q0
          * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
          * (1 + t) * (1 + regMomentConst d P) ^ 2
          * uniqMomentCount d P * M := by
    refine le_trans (by simpa only [B] using hBnorm0) ?_
    gcongr
  have hS1 : xlowNorm P (q0 + 1)
      (fun α => mixedCoeffUncurry (S.a t α)) ≤ M := C.hbound t htmem
  have hS0 : xlowNorm P q0
      (fun α => mixedCoeffUncurry (S.a t α)) ≤ M :=
    le_trans (xlowNorm_mono_exponent P (by linarith) _
      (fun α hα => C.hfin_one_lin htI hα)) hS1
  have hphiS := regFieldPhi_le P C.hq C.hq0 C.hCW C.hgam ht0
    (xlowNorm_nonneg P q0 (fun α => mixedCoeffUncurry (S.a t α)))
  have hC2norm0 := xlowNorm_regTransportRemainder_le P C.hq0 C.heps ht0 Es D
    (fun j => (hmodeS j).1) (fun j => (hmodeS j).2.2.1)
    hDmeas hDfib hDfin0 hsumS (mul_nonneg hfl0
      (xlowNorm_nonneg P q0 (fun α => mixedCoeffUncurry (S.a t α))))
    (fun j => (hmodeS j).2.1) (fun j => (hmodeS j).2.2.2)
  have hC2norm : xlowNorm P q0 (fun α => mixedCoeffUncurry (C2 α))
      ≤ 4 * peetreConst q0
          * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * M)
          * (1 + t) * (1 + regMomentConst d P) ^ 2
          * uniqMomentCount d P * X := by
    have hphiSM :
        fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
              * xlowNorm P q0 (fun α => mixedCoeffUncurry (S.a t α))
            + (Real.sqrt 2 * jbr t) ^ q0
              * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma
                * xlowNorm P q0 (fun α => mixedCoeffUncurry (S.a t α)))
              * latticeBracketConst d q0
          ≤ uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * M :=
      le_trans hphiS (mul_le_mul_of_nonneg_left hS0 (mul_nonneg huf0 htp10))
    refine le_trans (by simpa only [C2] using hC2norm0) ?_
    gcongr
  let Comm0 : (Fin d → ℕ) → MixedCoeffField d d :=
    fun α => commCoeff q0 t Es (Seps ε (D α))
  have hfComm0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (0 : ℝ))
        (mixedCoeffUncurry (Comm0 α)) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_zero_commCoeff_ne_top P C.hq0 (t := t)
      Es (Seps ε (D α)) hEsN
      (fun k => aestronglyMeasurable_Seps ε (D α) (hDfib α) k)
      (weightedCoeffSq_Seps_gain_ne_top 0 C.heps (D α)
        (by simpa using hDfin0 α hα))
  have hmid : xlowNorm P (pmidOf q0 d)
      (fun α => mixedCoeffUncurry (S.a t α)) ≤ M := by
    simpa only [xmidNorm_def] using C.hboundMid t htmem
  have hfsN : 0 ≤ fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma :=
    fieldSumConst_nonneg C.hq C.hCW (hside_pmidOf C.hN C.hgam)
  have hcc0 : 0 ≤ commConst q0 := commConst_nonneg C.hq0.pos.le
  let KC := commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
      * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * M)
  have hsj0 : 0 ≤ (Real.sqrt 2 * jbr t) ^ (q0 + 1) :=
    Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos t).le) _
  have hKC0 : 0 ≤ KC := by
    dsimp only [KC]
    exact mul_nonneg (mul_nonneg (mul_nonneg hcc0 htone0) hsj0)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hfsN) hM0)
  have hcommPer : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ 0 (mixedCoeffUncurry (Comm0 α))
        ≤ KC * sobolevNormQ q0 (mixedCoeffUncurry (Seps ε (D α))) := by
    intro α hα
    have hc := commCoeff_bound_at_reg_background P C.hq C.hq0 C.hN C.heps
      C.hCW C.hgam (pmidOf_nonneg C.hq0.pos.le) (hside_pmidOf C.hN C.hgam)
      W C.hW (S.a t) (fun β hβ => S.hvel t β hβ) (C.hS3mid t htI)
      (C.hL2 t htI) (fun β hβ => (C.hfin t htI β hβ).1)
      (C.hint_zero_at C.heps t htI) ht0
      (Seps ε (D α)) (fun k => aestronglyMeasurable_Seps ε (D α) (hDfib α) k)
      (weightedCoeffSq_Seps_gain_ne_top 0 C.heps (D α)
        (by simpa using hDfin0 α hα))
    refine le_trans (by simpa only [Comm0, Es] using hc) ?_
    dsimp only [KC]
    gcongr
    exact sobolevNormQ_nonneg _ _
  have hComm0norm : xlowNorm P 0 (fun α => mixedCoeffUncurry (Comm0 α)) ≤ KC * X := by
    rw [xlowNorm_def]
    refine le_trans (Finset.sum_le_sum hcommPer) ?_
    rw [← Finset.mul_sum, ← xlowNorm_def]
    exact mul_le_mul_of_nonneg_left
      (xlowNorm_Seps_le P q0 ε D hDfin0) hKC0
  have hCommnorm : xlowNorm P 0 (fun α => mixedCoeffUncurry (Comm α)) ≤ KC * X := by
    refine le_trans ?_ hComm0norm
    simpa only [Comm, Comm0] using xlowNorm_Seps_le P 0 ε Comm0 hfComm0
  let PF := peetreConst q0 * uniqFieldConst d P q0 C_W gamma
      * uniqMomentCount d P * M
  let R := (1 + regMomentConst d P) ^ 2
  let Q := commConst q0 * Real.sqrt 2 ^ (q0 + 1)
      * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * M)
  let TP := (1 + t) ^ (q0 + 2)
  have hPF0 : 0 ≤ PF := by dsimp only [PF]; positivity
  have hR1 : 1 ≤ R := by exact one_le_one_add_sq hk0
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR1
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; positivity
  have hTP0 : 0 ≤ TP := by dsimp only [TP]; positivity
  have hPW : (1 + t) ^ (q0 + 1) ≤ TP := by
    dsimp only [TP]
    exact one_add_rpow_le_rpow ht0 (by linarith)
  have hmulPW : (1 + t) ^ (q0 + 1) * (1 + t) = TP := by
    dsimp only [TP]
    have hpos : (0 : ℝ) < 1 + t := by linarith
    have hsp := Real.rpow_add hpos (q0 + 1) 1
    rw [Real.rpow_one] at hsp
    have hadd : q0 + 1 + (1 : ℝ) = q0 + 2 := by ring
    rw [hadd] at hsp
    exact hsp.symm
  have hAnormN : xlowNorm P q0 (fun α => mixedCoeffUncurry (A α)) ≤ PF * TP * X := by
    refine le_trans hAnorm ?_
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPW hPF0) hX0
    simpa only [PF, mul_assoc, mul_comm, mul_left_comm] using hh
  have hdU : (d : ℝ) ≤ uniqMomentCount d P := dim_le_uniqMomentCount P
  have eBtop : peetreConst q0
          * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
          * ((1 + t) * (d : ℝ) * M)
      ≤ PF * TP * X := by
    have h := mul_le_mul_of_nonneg_left hdU
      (mul_nonneg (mul_nonneg (mul_nonneg hp0 huf0) htp10)
        (mul_nonneg hX0 (mul_nonneg htone0 hM0)))
    have h' : peetreConst q0
          * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
          * ((1 + t) * (d : ℝ) * M)
        ≤ peetreConst q0
          * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
          * ((1 + t) * uniqMomentCount d P * M) := by
      convert h using 1 <;> ring
    refine le_trans h' (le_of_eq ?_)
    rw [← hmulPW]
    dsimp only [PF]
    ring
  have eBrem : 4 * peetreConst q0
          * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
          * (1 + t) * (1 + regMomentConst d P) ^ 2
          * uniqMomentCount d P * M
      = 4 * R * PF * TP * X := by
    rw [← hmulPW]
    dsimp only [R, PF]
    ring
  have hBnormN : xlowNorm P q0 (fun α => mixedCoeffUncurry (B α))
      ≤ (1 + 4 * R) * PF * TP * X := by
    calc
      xlowNorm P q0 (fun α => mixedCoeffUncurry (B α))
          ≤ peetreConst q0
              * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
              * ((1 + t) * (d : ℝ) * M)
            + 4 * peetreConst q0
              * (uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1) * X)
              * (1 + t) * (1 + regMomentConst d P) ^ 2
              * uniqMomentCount d P * M := hBnorm
      _ ≤ PF * TP * X + 4 * R * PF * TP * X :=
        add_le_add eBtop (le_of_eq eBrem)
      _ = (1 + 4 * R) * PF * TP * X := by ring
  have hC2normN : xlowNorm P q0 (fun α => mixedCoeffUncurry (C2 α))
      ≤ 4 * R * PF * TP * X := by
    refine le_trans hC2norm (le_of_eq ?_)
    rw [← hmulPW]
    dsimp only [R, PF]
    ring
  have hsqrt := sqrt_two_jbr_rpow_le (p := q0 + 1) (r := q0 + 1)
    ht0 (by linarith [C.hq0.pos]) le_rfl
  have hKCN : KC ≤ Q * TP := by
    calc
      KC ≤ commConst q0 * (1 + t)
          * (Real.sqrt 2 ^ (q0 + 1) * (1 + t) ^ (q0 + 1))
          * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N (pmidOf q0 d) C_W gamma * M) := by
            dsimp only [KC]
            gcongr
      _ = Q * TP := by
        dsimp only [Q]
        rw [← hmulPW]
        ring
  have hCommnormN : xlowNorm P 0 (fun α => mixedCoeffUncurry (Comm α)) ≤ Q * TP * X :=
    le_trans hCommnorm (mul_le_mul_of_nonneg_right hKCN hX0)
  have gA0 := sum_sobolev_product_le_xlow P q0 q0
    (fun α => mixedCoeffUncurry (D α)) (fun α => mixedCoeffUncurry (A α))
  have gB0 := sum_sobolev_product_le_xlow P q0 q0
    (fun α => mixedCoeffUncurry (D α)) (fun α => mixedCoeffUncurry (B α))
  have gC0 := sum_sobolev_product_le_xlow P q0 q0
    (fun α => mixedCoeffUncurry (D α)) (fun α => mixedCoeffUncurry (C2 α))
  have gK0 := sum_sobolev_product_le_xlow P q0 0
    (fun α => mixedCoeffUncurry (D α)) (fun α => mixedCoeffUncurry (Comm α))
  have gA : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (D α))
          * sobolevNormQ q0 (mixedCoeffUncurry (A α))
      ≤ PF * TP * X ^ 2 := by
    refine le_trans gA0 ?_
    calc
      X * xlowNorm P q0 (fun α => mixedCoeffUncurry (A α))
          ≤ X * (PF * TP * X) := mul_le_mul_of_nonneg_left hAnormN hX0
      _ = PF * TP * X ^ 2 := by ring
  have gB : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (D α))
          * sobolevNormQ q0 (mixedCoeffUncurry (B α))
      ≤ (1 + 4 * R) * PF * TP * X ^ 2 := by
    refine le_trans gB0 ?_
    calc
      X * xlowNorm P q0 (fun α => mixedCoeffUncurry (B α))
          ≤ X * ((1 + 4 * R) * PF * TP * X) :=
        mul_le_mul_of_nonneg_left hBnormN hX0
      _ = (1 + 4 * R) * PF * TP * X ^ 2 := by ring
  have gC : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (D α))
          * sobolevNormQ q0 (mixedCoeffUncurry (C2 α))
      ≤ 4 * R * PF * TP * X ^ 2 := by
    refine le_trans gC0 ?_
    calc
      X * xlowNorm P q0 (fun α => mixedCoeffUncurry (C2 α))
          ≤ X * (4 * R * PF * TP * X) :=
        mul_le_mul_of_nonneg_left hC2normN hX0
      _ = 4 * R * PF * TP * X ^ 2 := by ring
  have gK : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q0 (mixedCoeffUncurry (D α))
          * sobolevNormQ 0 (mixedCoeffUncurry (Comm α))
      ≤ Q * TP * X ^ 2 := by
    refine le_trans gK0 ?_
    calc
      X * xlowNorm P 0 (fun α => mixedCoeffUncurry (Comm α))
          ≤ X * (Q * TP * X) := mul_le_mul_of_nonneg_left hCommnormN hX0
      _ = Q * TP * X ^ 2 := by ring
  refine le_trans (by simpa only [D] using hsplit) ?_
  have hcoef : (2 + 8 * R) * PF + Q ≤ 8 * R * (3 * PF + Q) :=
    reg_coeff_dom hR1 hPF0 hQ0
  have hinside :
      (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (D α))
            * sobolevNormQ q0 (mixedCoeffUncurry (A α)))
        + (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (D α))
            * sobolevNormQ q0 (mixedCoeffUncurry (B α)))
        + (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (D α))
            * sobolevNormQ 0 (mixedCoeffUncurry (Comm α)))
        + (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (D α))
            * sobolevNormQ q0 (mixedCoeffUncurry (C2 α)))
      ≤ 8 * R * (3 * PF + Q) * TP * X ^ 2 := by
    have hscale := mul_le_mul_of_nonneg_right hcoef
      (mul_nonneg hTP0 (sq_nonneg X))
    have hscale' : ((2 + 8 * R) * PF + Q) * TP * X ^ 2
        ≤ 8 * R * (3 * PF + Q) * TP * X ^ 2 := by
      convert hscale using 1 <;> ring
    have hsum := add_le_add (add_le_add (add_le_add gA gB) gK) gC
    refine le_trans hsum (le_trans (le_of_eq ?_) hscale')
    ring
  have h2 := mul_le_mul_of_nonneg_left hinside (by norm_num : (0 : ℝ) ≤ 2)
  dsimp only [R, PF, Q, TP] at h2 ⊢
  rw [regLinConst, uniqConst]
  convert h2 using 1
  all_goals ring

/-- Measurability and retained Sobolev-square finiteness of the complete linear difference family. -/
theorem diffLinMoment_meas_fin (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {ε ε' : ℝ} {W : LatticeVec d → ℂ}
    {S : RegProfileSolution P ε W} {S' : RegProfileSolution P ε' W}
    (C : RegClass P ε W q0 T M C_W gamma N S)
    (C' : RegClass P ε' W q0 T M C_W gamma N S')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
        (diffLinMoment ε W t (S.a t) (S'.a t) (gradVCoeff S.f0 α) α))
        (coeffMeasure d d)) ∧
    (∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (diffLinMoment ε W t (S.a t) (S'.a t) (gradVCoeff S.f0 α) α)) ≠ ⊤) := by
  classical
  let D : (Fin d → ℕ) → MixedCoeffField d d := S.a t - S'.a t
  let Ed : LatticeVec d → Fin d → ℂ := fieldCoeff ε W (D 0) t
  let Es : LatticeVec d → Fin d → ℂ := fieldCoeff ε W (S.a t 0) t
  let A : (Fin d → ℕ) → MixedCoeffField d d :=
    fun α => shearDot t Ed (gradVCoeff S.f0 α)
  let B : (Fin d → ℕ) → MixedCoeffField d d := fun α =>
    sepsMoment ε (fun β => shearDot t Ed (dtMoment t (sepsMoment ε (S'.a t)) β)) α
  let F : (Fin d → ℕ) → MixedCoeffField d d := fun α =>
    sepsMoment ε (fun β => shearDot t Es (dtMoment t (sepsMoment ε D) β)) α
  have ht0 : 0 ≤ t := ht.1
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht0
  have hDmeas : ∀ α, AEStronglyMeasurable (mixedCoeffUncurry (D α))
      (coeffMeasure d d) := fun α => (S.hmeas t α).sub (S'.hmeas t α)
  have hDfib : ∀ α k, AEStronglyMeasurable (D α k) volume :=
    fun α k => (C.hmeasfib t htI α k).sub (C'.hmeasfib t htI α k)
  have hDfin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (D α)) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight (q0 + 1))
      (S.hmeas t α) (S'.hmeas t α) (C.hfin_one_lin htI hα) (C'.hfin_one_lin htI hα)
  have hDfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (D α)) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (hDfin1 α hα)
  have hSfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (S'.a t α)) ≠ ⊤ :=
    fun α hα => C'.hfin_zero_lin htI hα
  have hmodeD := fun j => regDiff_fieldModeBounds P C C' htI j
  have hmodeS := fun j => reg_fieldModeBounds P C htI j
  have hsumD : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t Ed u :=
    fun u => shearSummable_reg C.heps W (D 0) t u
  have hsumS : ∀ u : Fin d → MixedCoeffField d d, ShearSummable t Es u :=
    fun u => shearSummable_reg C.heps W (S.a t 0) t u
  have hgradfib : ∀ α j k, AEStronglyMeasurable (gradVCoeff S.f0 α j k) volume :=
    fun α j k => aestronglyMeasurable_gradVCoeff_fibre S.f0 α j k
      (C.hf0measFibre α k) (C.hf0measFibre _ k)
  have hgradfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (gradVCoeff S.f0 α j)) ≠ ⊤ := by
    intro α hα j
    have hsub := mem_multiIndexLeDeg_sub_single hα j
    exact (sobolevNormQ_gradVCoeff_le q0 S.f0 α j (C.hf0meas α) (C.hf0meas _)
      (C.hf0 α hα).2
      (weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (C.hf0 _ hsub).2)).1
  have hmA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (A α)) (coeffMeasure d d) :=
    fun α _ => aestronglyMeasurable_shearDot_coeffMeasure t Ed _ (hgradfib α) (hsumD _)
  have hfA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (A α)) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_shearDot_vector_ne_top P C.hq0 ht0 Ed _
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1)
      (hgradfib α) (hgradfin α hα) (hsumD _)
  have hmB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (B α)) (coeffMeasure d d) := by
    intro α hα
    exact (regTransportFull_meas_fin P C.hq0 C.heps ht0 Ed (S'.a t)
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1)
      (S'.hmeas t) (C'.hmeasfib t htI) hSfin0 hsumD α hα).1
  have hfB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (B α)) ≠ ⊤ := by
    intro α hα
    exact (regTransportFull_meas_fin P C.hq0 C.heps ht0 Ed (S'.a t)
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1)
      (S'.hmeas t) (C'.hmeasfib t htI) hSfin0 hsumD α hα).2
  have hmF : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (F α)) (coeffMeasure d d) := by
    intro α hα
    exact (regTransportFull_meas_fin P C.hq0 C.heps ht0 Es D
      (fun j => (hmodeS j).1) (fun j => (hmodeS j).2.2.1)
      hDmeas hDfib hDfin0 hsumS α hα).1
  have hfF : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (F α)) ≠ ⊤ := by
    intro α hα
    exact (regTransportFull_meas_fin P C.hq0 C.heps ht0 Es D
      (fun j => (hmodeS j).1) (fun j => (hmodeS j).2.2.1)
      hDmeas hDfib hDfin0 hsumS α hα).2
  have heq : ∀ α, diffLinMoment ε W t (S.a t) (S'.a t) (gradVCoeff S.f0 α) α
      = -A α - F α - B α := by
    intro α
    rfl
  constructor
  · intro α hα
    rw [heq α, mixedCoeffUncurry_sub, mixedCoeffUncurry_sub, mixedCoeffUncurry_neg]
    exact ((hmA α hα).neg.sub (hmF α hα)).sub (hmB α hα)
  · intro α hα
    rw [heq α]
    have hnA : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (-A α)) ≠ ⊤ := by
      rw [mixedCoeffUncurry_neg, weightedCoeffSq_neg]
      exact hfA α hα
    have hmNA : AEStronglyMeasurable (mixedCoeffUncurry (-A α)) (coeffMeasure d d) := by
      rw [mixedCoeffUncurry_neg]
      exact (hmA α hα).neg
    have hnAF := weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      hmNA (hmF α hα) hnA (hfF α hα)
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      (hmNA.sub (hmF α hα)) (hmB α hα) hnAF (hfB α hα)

end

end Limit

end LandauDamping
