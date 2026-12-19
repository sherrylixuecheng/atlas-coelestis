import LandauDamping.Limit.RegCauchy.FieldDiff
import LandauDamping.Limit.CauchyRepair.FieldXlow
import LandauDamping.Limit.Domination

/-!
# Field-mode bounds from an arbitrary trace majorant

This module isolates the Fourier-symbol and lattice-summation part of the field estimate.  Unlike
`bareFieldCoeff_mode_sum_le_of_trace`, the right-hand side is an arbitrary nonnegative lattice
majorant.  This is the interface needed for the direct FTC estimate of a difference of two
regularizers, whose heat and cutoff pieces involve different Sobolev orders.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

variable {d : ℕ}

/-- The field symbol converts an arbitrary weighted trace majorant into a stronger weighted field
majorant.  This is Step 3 of `lem:P15-field`, with the moment-family expression abstracted away. -/
theorem latticeBracket_rpow_add_mul_norm_bareFieldCoeff_le_of_majorant
    {Pw C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 0 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : MixedCoeffField d d) (t : ℝ) (j : Fin d)
    (S : LatticeVec d → ℝ) (hS : ∀ k, 0 ≤ S k)
    (htrace : ∀ k, latticeBracket k ^ Pw * ‖bareTrace b t k‖ ≤ S k)
    (k : LatticeVec d) :
    latticeBracket k ^ (Pw + gamma) * ‖bareFieldCoeff W b t k j‖
      ≤ (C_W * 2 ^ (gamma / 2)) * S k := by
  have h2pos : (0 : ℝ) < 2 ^ (gamma / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rcases eq_or_ne k 0 with rfl | hk
  · rw [bareFieldCoeff_zero]
    simp only [Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (hS 0)
  · have hbpos : (0 : ℝ) < latticeBracket k :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
    have hnpos : (0 : ℝ) < latticeNorm k := latticeNorm_pos hk
    have hsym : |(k j : ℝ)| * ‖W k‖
        ≤ C_W * 2 ^ (gamma / 2) * latticeBracket k ^ (-gamma) := by
      have h1 : |(k j : ℝ)| ≤ latticeNorm k := abs_intCast_le_latticeNorm k j
      have h2 : ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)) := hW k hk
      have hx : latticeNorm k * latticeNorm k ^ (-(1 + gamma))
          = latticeNorm k ^ (-gamma) := by
        nth_rewrite 1 [show latticeNorm k = latticeNorm k ^ (1 : ℝ) from
          (Real.rpow_one _).symm]
        rw [← Real.rpow_add hnpos]
        congr 1
        ring
      calc |(k j : ℝ)| * ‖W k‖
          ≤ latticeNorm k * (C_W * latticeNorm k ^ (-(1 + gamma))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (latticeNorm_nonneg k)
        _ = C_W * latticeNorm k ^ (-gamma) := by rw [← hx]; ring
        _ ≤ C_W * (2 ^ (gamma / 2) * latticeBracket k ^ (-gamma)) :=
            mul_le_mul_of_nonneg_left (latticeNorm_rpow_neg_le hk hgam) hCW.le
        _ = C_W * 2 ^ (gamma / 2) * latticeBracket k ^ (-gamma) := by ring
    have hexp : latticeBracket k ^ (Pw + gamma) * latticeBracket k ^ (-gamma)
        = latticeBracket k ^ Pw := by
      rw [← Real.rpow_add hbpos]
      ring_nf
    calc latticeBracket k ^ (Pw + gamma) * ‖bareFieldCoeff W b t k j‖
        = latticeBracket k ^ (Pw + gamma)
            * (|(k j : ℝ)| * ‖W k‖ * ‖bareTrace b t k‖) := by
          rw [norm_bareFieldCoeff]
      _ ≤ latticeBracket k ^ (Pw + gamma)
            * ((C_W * 2 ^ (gamma / 2) * latticeBracket k ^ (-gamma))
                * ‖bareTrace b t k‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hbpos.le _)
          exact mul_le_mul_of_nonneg_right hsym (norm_nonneg _)
      _ = (C_W * 2 ^ (gamma / 2))
            * (latticeBracket k ^ Pw * ‖bareTrace b t k‖) := by
          rw [← hexp]
          ring
      _ ≤ (C_W * 2 ^ (gamma / 2)) * S k :=
          mul_le_mul_of_nonneg_left (htrace k) (by positivity)

/-- Weighted `ℓ²` field estimate from an arbitrary square-summable trace majorant. -/
theorem bareFieldCoeff_l2_weighted_le_of_trace_majorant
    {Pw C_W gamma R : ℝ} (hCW : 0 < C_W) (hgam : 0 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : MixedCoeffField d d) (t : ℝ) (j : Fin d)
    (S : LatticeVec d → ℝ) (hS : ∀ k, 0 ≤ S k)
    (htrace : ∀ k, latticeBracket k ^ Pw * ‖bareTrace b t k‖ ≤ S k)
    (hSsum : Summable (fun k : LatticeVec d => S k ^ 2))
    (hSR : Real.sqrt (∑' k : LatticeVec d, S k ^ 2) ≤ R) :
    Summable (fun k : LatticeVec d =>
        (latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖) ^ 2)
      ∧ Real.sqrt (∑' k : LatticeVec d,
          (latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖) ^ 2)
        ≤ (C_W * 2 ^ (gamma / 2)) * R := by
  let C : ℝ := C_W * 2 ^ (gamma / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm : ∀ k : LatticeVec d,
      latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖ ≤ C * S k := by
    intro k
    have hmono : latticeBracket k ^ Pw ≤ latticeBracket k ^ (Pw + gamma) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_latticeBracket k) (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))
      (latticeBracket_rpow_add_mul_norm_bareFieldCoeff_le_of_majorant
        hCW hgam W hW b t j S hS htrace k)
  have hsq : ∀ k : LatticeVec d,
      (latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖) ^ 2 ≤ (C * S k) ^ 2 := by
    intro k
    have hl : 0 ≤ latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖ :=
      mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _) (norm_nonneg _)
    have hr : 0 ≤ C * S k := mul_nonneg hC (hS k)
    nlinarith [hterm k]
  have hmaj : Summable (fun k : LatticeVec d => (C * S k) ^ 2) := by
    simpa only [mul_pow] using hSsum.mul_left (C ^ 2)
  have hlhs : Summable (fun k : LatticeVec d =>
      (latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq hmaj
  refine ⟨hlhs, ?_⟩
  have htsum := Summable.tsum_le_tsum hsq hlhs hmaj
  calc Real.sqrt (∑' k : LatticeVec d,
        (latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖) ^ 2)
      ≤ Real.sqrt (∑' k : LatticeVec d, (C * S k) ^ 2) := Real.sqrt_le_sqrt htsum
    _ = C * Real.sqrt (∑' k : LatticeVec d, S k ^ 2) := by
      rw [show (∑' k : LatticeVec d, (C * S k) ^ 2) = C ^ 2 * ∑' k, S k ^ 2 by
        simp only [mul_pow, tsum_mul_left]]
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
    _ ≤ C * R := mul_le_mul_of_nonneg_left hSR hC

/-- Both field-mode bounds needed by the shear-product estimate, obtained from the same
square-summable trace majorant.  The unweighted `ℓ¹` estimate is the standard lattice
`ℓ² → ℓ¹` embedding at exponent `Pw`. -/
theorem bareFieldCoeff_mode_bounds_of_trace_majorant
    {Pw C_W gamma R : ℝ} (hPw : (d : ℝ) / 2 < Pw)
    (hCW : 0 < C_W) (hgam : 0 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : MixedCoeffField d d) (t : ℝ) (j : Fin d)
    (S : LatticeVec d → ℝ) (hS : ∀ k, 0 ≤ S k)
    (htrace : ∀ k, latticeBracket k ^ Pw * ‖bareTrace b t k‖ ≤ S k)
    (hSsum : Summable (fun k : LatticeVec d => S k ^ 2))
    (hSR : Real.sqrt (∑' k : LatticeVec d, S k ^ 2) ≤ R) :
    Summable (fun k : LatticeVec d => ‖bareFieldCoeff W b t k j‖) ∧
      (∑' k : LatticeVec d, ‖bareFieldCoeff W b t k j‖) ≤
        latticeBracketConst d Pw * (C_W * 2 ^ (gamma / 2) * R) ∧
      Summable (fun k : LatticeVec d =>
        (latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖) ^ 2) ∧
      Real.sqrt (∑' k : LatticeVec d,
        (latticeBracket k ^ Pw * ‖bareFieldCoeff W b t k j‖) ^ 2) ≤
          C_W * 2 ^ (gamma / 2) * R := by
  have h₂ := bareFieldCoeff_l2_weighted_le_of_trace_majorant hCW hgam W hW b t j S hS
    htrace hSsum hSR
  have h₁ := weighted_l1_le_latticeBracketConst_mul_l2 hPw
    (fun k : LatticeVec d => bareFieldCoeff W b t k j) h₂.1
  exact ⟨h₁.1, h₁.2.trans (mul_le_mul_of_nonneg_left h₂.2
    (latticeBracketConst_pos hPw).le), h₂.1, h₂.2⟩

/-- The two finite moment families in the direct `Jᵇ_ε - Jᵇ_ε'` trace estimate form a
square-summable lattice majorant.  The first family is the heat error (one differentiated
velocity moment), and the second is the cutoff error (the undifferentiated moments at the reserve
order).  This is the finite-index Cauchy--Schwarz and `tsum` aggregation used before applying
`bareFieldCoeff_l2_weighted_le_of_trace_majorant`. -/
theorem two_fibreSqrtSum_trace_majorant
    {ι κ : Type*} {q r A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {I : Finset ι} {J : Finset κ}
    (a : ι → MixedCoeffField d d) (c : κ → MixedCoeffField d d)
    (hIq : ∀ α ∈ I, ∀ k : LatticeVec d, Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight q k η * ‖a α k η‖) ^ 2))
    (hIfin : ∀ α ∈ I,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (hJr : ∀ α ∈ J, ∀ k : LatticeVec d, Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight r k η * ‖c α k η‖) ^ 2))
    (hJfin : ∀ α ∈ J,
      weightedCoeffSq (sobolevWeight r) (mixedCoeffUncurry (c α)) ≠ ⊤) :
    let S : LatticeVec d → ℝ := fun k =>
      A * ∑ α ∈ I, Real.sqrt (fibreSq q (a α) k) +
      B * ∑ α ∈ J, Real.sqrt (fibreSq r (c α) k)
    (∀ k, 0 ≤ S k) ∧ Summable (fun k => S k ^ 2) ∧
      Real.sqrt (∑' k, S k ^ 2) ≤
        A * Real.sqrt (I.card : ℝ) *
            (∑ α ∈ I, sobolevNormQ q (mixedCoeffUncurry (a α))) +
        B * Real.sqrt (J.card : ℝ) *
            (∑ α ∈ J, sobolevNormQ r (mixedCoeffUncurry (c α))) := by
  dsimp only
  let X : LatticeVec d → ℝ := fun k =>
    ∑ α ∈ I, Real.sqrt (fibreSq q (a α) k)
  let Y : LatticeVec d → ℝ := fun k =>
    ∑ α ∈ J, Real.sqrt (fibreSq r (c α) k)
  have hX0 : ∀ k, 0 ≤ X k := fun k => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hY0 : ∀ k, 0 ≤ Y k := fun k => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hXsq : ∀ k, X k ^ 2 ≤ (I.card : ℝ) * ∑ α ∈ I, fibreSq q (a α) k := by
    intro k
    refine le_trans (sq_sum_le_card_mul_sum_sq (s := I)
      (f := fun α => Real.sqrt (fibreSq q (a α) k))) ?_
    refine le_of_eq (congrArg ((I.card : ℝ) * ·) ?_)
    exact Finset.sum_congr rfl fun α _ => Real.sq_sqrt (fibreSq_nonneg q (a α) k)
  have hYsq : ∀ k, Y k ^ 2 ≤ (J.card : ℝ) * ∑ α ∈ J, fibreSq r (c α) k := by
    intro k
    refine le_trans (sq_sum_le_card_mul_sum_sq (s := J)
      (f := fun α => Real.sqrt (fibreSq r (c α) k))) ?_
    refine le_of_eq (congrArg ((J.card : ℝ) * ·) ?_)
    exact Finset.sum_congr rfl fun α _ => Real.sq_sqrt (fibreSq_nonneg r (c α) k)
  have hXfib : ∀ α ∈ I, Summable (fun k => fibreSq q (a α) k) ∧
      ∑' k, fibreSq q (a α) k = sobolevNormQ q (mixedCoeffUncurry (a α)) ^ 2 := by
    intro α hα
    obtain ⟨hs, heq⟩ := summable_fibreSq_and_tsum q (a α) (hIq α hα) (hIfin α hα)
    refine ⟨hs, ?_⟩
    rw [heq, sobolevNormQ_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hYfib : ∀ α ∈ J, Summable (fun k => fibreSq r (c α) k) ∧
      ∑' k, fibreSq r (c α) k = sobolevNormQ r (mixedCoeffUncurry (c α)) ^ 2 := by
    intro α hα
    obtain ⟨hs, heq⟩ := summable_fibreSq_and_tsum r (c α) (hJr α hα) (hJfin α hα)
    refine ⟨hs, ?_⟩
    rw [heq, sobolevNormQ_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hXs : Summable (fun k => X k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hXsq
      ((summable_finsetSum I fun α hα => (hXfib α hα).1).mul_left _)
  have hYs : Summable (fun k => Y k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hYsq
      ((summable_finsetSum J fun α hα => (hYfib α hα).1).mul_left _)
  have hAX : Summable (fun k => (A * X k) ^ 2) := by
    simpa only [mul_pow] using hXs.mul_left (A ^ 2)
  have hBY : Summable (fun k => (B * Y k) ^ 2) := by
    simpa only [mul_pow] using hYs.mul_left (B ^ 2)
  obtain ⟨hsum, hMink⟩ := CylinderFourier.summable_and_sqrt_tsum_sq_add_le
    (fun k => A * X k) (fun k => B * Y k)
    (fun k => mul_nonneg hA (hX0 k)) (fun k => mul_nonneg hB (hY0 k)) hAX hBY
  have hXtsum : ∑' k, X k ^ 2 ≤ (I.card : ℝ) *
      ∑ α ∈ I, sobolevNormQ q (mixedCoeffUncurry (a α)) ^ 2 := by
    calc
      ∑' k, X k ^ 2 ≤ ∑' k, (I.card : ℝ) * ∑ α ∈ I, fibreSq q (a α) k :=
        Summable.tsum_le_tsum hXsq hXs
          ((summable_finsetSum I fun α hα => (hXfib α hα).1).mul_left _)
      _ = (I.card : ℝ) * ∑ α ∈ I, ∑' k, fibreSq q (a α) k := by
        rw [tsum_mul_left, Summable.tsum_finsetSum fun α hα => (hXfib α hα).1]
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun α hα => (hXfib α hα).2
  have hYtsum : ∑' k, Y k ^ 2 ≤ (J.card : ℝ) *
      ∑ α ∈ J, sobolevNormQ r (mixedCoeffUncurry (c α)) ^ 2 := by
    calc
      ∑' k, Y k ^ 2 ≤ ∑' k, (J.card : ℝ) * ∑ α ∈ J, fibreSq r (c α) k :=
        Summable.tsum_le_tsum hYsq hYs
          ((summable_finsetSum J fun α hα => (hYfib α hα).1).mul_left _)
      _ = (J.card : ℝ) * ∑ α ∈ J, ∑' k, fibreSq r (c α) k := by
        rw [tsum_mul_left, Summable.tsum_finsetSum fun α hα => (hYfib α hα).1]
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun α hα => (hYfib α hα).2
  have hXroot : Real.sqrt (∑' k, X k ^ 2) ≤ Real.sqrt (I.card : ℝ) *
      ∑ α ∈ I, sobolevNormQ q (mixedCoeffUncurry (a α)) := by
    refine le_trans (Real.sqrt_le_sqrt hXtsum) ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine le_trans (sqrt_sum_le_sum_sqrt _ _ fun α _ => sq_nonneg _) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun α _ =>
      Real.sqrt_sq (sobolevNormQ_nonneg q (mixedCoeffUncurry (a α)))
  have hYroot : Real.sqrt (∑' k, Y k ^ 2) ≤ Real.sqrt (J.card : ℝ) *
      ∑ α ∈ J, sobolevNormQ r (mixedCoeffUncurry (c α)) := by
    refine le_trans (Real.sqrt_le_sqrt hYtsum) ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine le_trans (sqrt_sum_le_sum_sqrt _ _ fun α _ => sq_nonneg _) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun α _ =>
      Real.sqrt_sq (sobolevNormQ_nonneg r (mixedCoeffUncurry (c α)))
  refine ⟨fun k => add_nonneg (mul_nonneg hA (hX0 k)) (mul_nonneg hB (hY0 k)), hsum, ?_⟩
  have hAXsum : ∑' k : LatticeVec d, (A * X k) ^ 2 =
      A ^ 2 * ∑' k : LatticeVec d, X k ^ 2 := by
    simp only [mul_pow, tsum_mul_left]
  have hBYsum : ∑' k : LatticeVec d, (B * Y k) ^ 2 =
      B ^ 2 * ∑' k : LatticeVec d, Y k ^ 2 := by
    simp only [mul_pow, tsum_mul_left]
  calc
    Real.sqrt (∑' k, (A * X k + B * Y k) ^ 2)
        ≤ Real.sqrt (∑' k, (A * X k) ^ 2) + Real.sqrt (∑' k, (B * Y k) ^ 2) := hMink
    _ = A * Real.sqrt (∑' k, X k ^ 2) + B * Real.sqrt (∑' k, Y k ^ 2) := by
      rw [hAXsum, hBYsum, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA,
        Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
    _ ≤ A * (Real.sqrt (I.card : ℝ) *
            ∑ α ∈ I, sobolevNormQ q (mixedCoeffUncurry (a α))) +
          B * (Real.sqrt (J.card : ℝ) *
            ∑ α ∈ J, sobolevNormQ r (mixedCoeffUncurry (c α))) :=
      add_le_add (mul_le_mul_of_nonneg_left hXroot hA) (mul_le_mul_of_nonneg_left hYroot hB)
    _ = _ := by ring

/-- Energy-budget form of `two_fibreSqrtSum_trace_majorant`.  Both finite trace families may use
different Sobolev orders, but are charged to one ambient Gevrey moment budget. -/
theorem two_fibreSqrtSum_trace_majorant_le_gevrey
    (P : LDParameters d) (t : ℝ) {q r A B M : ℝ}
    (hq : q ≤ P.sigma + 1) (hr : r ≤ P.sigma + 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {I J K : Finset (Fin d → ℕ)} (hIK : I ⊆ K) (hJK : J ⊆ K)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hIq : ∀ α ∈ I, ∀ k : LatticeVec d, Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight q k η * ‖a α k η‖) ^ 2))
    (hJr : ∀ α ∈ J, ∀ k : LatticeVec d, Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight r k η * ‖a α k η‖) ^ 2))
    (hfin : ∀ α ∈ K, weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (a α)) ≠ ⊤)
    (hM : ∑ α ∈ K, gevreyNormB P t (mixedCoeffUncurry (a α)) ≤ M) :
    let S : LatticeVec d → ℝ := fun k =>
      A * ∑ α ∈ I, Real.sqrt (fibreSq q (a α) k) +
      B * ∑ α ∈ J, Real.sqrt (fibreSq r (a α) k)
    (∀ k, 0 ≤ S k) ∧ Summable (fun k => S k ^ 2) ∧
      Real.sqrt (∑' k, S k ^ 2) ≤
        (A * Real.sqrt (I.card : ℝ) + B * Real.sqrt (J.card : ℝ)) * M := by
  have hIfin : ∀ α ∈ I,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a α)) ≠ ⊤ := by
    intro α hα
    exact ne_top_of_le_ne_top (hfin α (hIK hα))
      (weightedCoeffSq_mono_weight
        (fun k η => sobolevWeight_le_sobolevGevreyWeight P t hq k η)
        (mixedCoeffUncurry (a α)))
  have hJfin : ∀ α ∈ J,
      weightedCoeffSq (sobolevWeight r) (mixedCoeffUncurry (a α)) ≠ ⊤ := by
    intro α hα
    exact ne_top_of_le_ne_top (hfin α (hJK hα))
      (weightedCoeffSq_mono_weight
        (fun k η => sobolevWeight_le_sobolevGevreyWeight P t hr k η)
        (mixedCoeffUncurry (a α)))
  have hbase := two_fibreSqrtSum_trace_majorant hA hB a a hIq hIfin hJr hJfin
  dsimp only at hbase ⊢
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.trans ?_⟩
  have hI : ∑ α ∈ I, sobolevNormQ q (mixedCoeffUncurry (a α)) ≤ M := by
    calc
      ∑ α ∈ I, sobolevNormQ q (mixedCoeffUncurry (a α))
          ≤ ∑ α ∈ I, gevreyNormB P t (mixedCoeffUncurry (a α)) :=
        Finset.sum_le_sum fun α hα =>
          sobolevNormQ_le_gevreyNormB P t hq (hfin α (hIK hα))
      _ ≤ ∑ α ∈ K, gevreyNormB P t (mixedCoeffUncurry (a α)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hIK
          (fun _ _ _ => gevreyNormB_nonneg _ _ _)
      _ ≤ M := hM
  have hJ : ∑ α ∈ J, sobolevNormQ r (mixedCoeffUncurry (a α)) ≤ M := by
    calc
      ∑ α ∈ J, sobolevNormQ r (mixedCoeffUncurry (a α))
          ≤ ∑ α ∈ J, gevreyNormB P t (mixedCoeffUncurry (a α)) :=
        Finset.sum_le_sum fun α hα =>
          sobolevNormQ_le_gevreyNormB P t hr (hfin α (hJK hα))
      _ ≤ ∑ α ∈ K, gevreyNormB P t (mixedCoeffUncurry (a α)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hJK
          (fun _ _ _ => gevreyNormB_nonneg _ _ _)
      _ ≤ M := hM
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun _ _ => gevreyNormB_nonneg _ _ _).trans hM
  calc
    A * Real.sqrt (I.card : ℝ) *
          (∑ α ∈ I, sobolevNormQ q (mixedCoeffUncurry (a α))) +
        B * Real.sqrt (J.card : ℝ) *
          (∑ α ∈ J, sobolevNormQ r (mixedCoeffUncurry (a α)))
      ≤ A * Real.sqrt (I.card : ℝ) * M + B * Real.sqrt (J.card : ℝ) * M := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hI (mul_nonneg hA (Real.sqrt_nonneg _)))
          (mul_le_mul_of_nonneg_left hJ (mul_nonneg hB (Real.sqrt_nonneg _)))
    _ = (A * Real.sqrt (I.card : ℝ) + B * Real.sqrt (J.card : ℝ)) * M := by ring

/-- Cross-scale version of the direct trace error.  It is deliberately stated before any
finite-index aggregation: the heat and cutoff contributions from the two scales combine only by
the triangle inequality, with coefficients `eps + eps'` and the sum of the two cutoff rates. -/
theorem latticeBracket_rpow_mul_norm_Jeps_sub_Jeps_le
    (q : ℕ) (hq : d < 2 * q) {q0 r eps eps' : ℝ}
    (hq0 : 0 ≤ q0) (hdr : (d : ℝ) < r) (hqr : q0 ≤ r)
    (heps : 0 < eps) (heps' : 0 < eps')
    (heps1 : eps ≤ 1) (heps1' : eps' ≤ 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvelTop : IsVelocityMomentFamilyOn (multiIndexLeDeg d (q + 1)) a)
    (hreg0 : ∀ k : LatticeVec d,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun zeta : X d => a 0 k (xToEuclidean zeta)))
    (hregR : ∀ k : LatticeVec d, S3RegX q (fun zeta : X d =>
      ((sobolevGevreyWeight r 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
        a 0 k (xToEuclidean zeta)))
    (hmeas : ∀ alpha k, AEStronglyMeasurable (a alpha k) volume)
    (hL2R : ∀ k, ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight r k eta * ‖a alpha k eta‖) ^ 2) volume)
    (hL2q0 : ∀ k, ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight q0 k eta * ‖a alpha k eta‖) ^ 2) volume)
    (hint : ∀ k eta, Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) volume)
    (hint' : ∀ k eta, Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps' (eta - xi) : ℂ) * a 0 k xi) volume)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ q0 * ‖Jeps eps (a 0) k eta - Jeps eps' (a 0) k eta‖ ≤
      FunctionSpaces.heatMomentConst d 0 * (eps + eps') * Csup d q 0 0 0 *
          ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
            Real.sqrt (fibreSq q0 (a (Pi.single j 1 + beta)) k)
        + (eps ^ (r - q0) + eps' ^ (r - q0)) * Csup d q 0 0 r *
          ∑ alpha ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq r (a alpha) k) := by
  have hε := latticeBracket_rpow_mul_norm_Jeps_sub_self_le q hq hq0 hdr hqr
    heps heps1 a hvelTop hreg0 hregR hmeas hL2R hL2q0 hint k eta
  have hε' := latticeBracket_rpow_mul_norm_Jeps_sub_self_le q hq hq0 hdr hqr
    heps' heps1' a hvelTop hreg0 hregR hmeas hL2R hL2q0 hint' k eta
  have htri : ‖Jeps eps (a 0) k eta - Jeps eps' (a 0) k eta‖ ≤
      ‖Jeps eps (a 0) k eta - a 0 k eta‖ +
        ‖Jeps eps' (a 0) k eta - a 0 k eta‖ := by
    calc
      ‖Jeps eps (a 0) k eta - Jeps eps' (a 0) k eta‖
          = ‖(Jeps eps (a 0) k eta - a 0 k eta) -
              (Jeps eps' (a 0) k eta - a 0 k eta)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  have hw0 : 0 ≤ latticeBracket k ^ q0 :=
    Real.rpow_nonneg (latticeBracket_nonneg k) _
  calc
    latticeBracket k ^ q0 * ‖Jeps eps (a 0) k eta - Jeps eps' (a 0) k eta‖
        ≤ latticeBracket k ^ q0 *
            (‖Jeps eps (a 0) k eta - a 0 k eta‖ +
              ‖Jeps eps' (a 0) k eta - a 0 k eta‖) :=
          mul_le_mul_of_nonneg_left htri hw0
    _ = latticeBracket k ^ q0 * ‖Jeps eps (a 0) k eta - a 0 k eta‖ +
          latticeBracket k ^ q0 * ‖Jeps eps' (a 0) k eta - a 0 k eta‖ := by ring
    _ ≤ _ := by
      refine (add_le_add hε hε').trans_eq ?_
      ring

end Limit

end LandauDamping
