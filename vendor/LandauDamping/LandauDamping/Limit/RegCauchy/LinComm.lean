import LandauDamping.Limit.Smoothing.MomentSum
import LandauDamping.Limit.RegLicence.Cancel
import LandauDamping.Limit.RegLicence.Pair
import LandauDamping.Limit.RegFieldModeSum
import LandauDamping.Limit.Forcing.QuadDecomp

/-!
# P15 Layer D-E — transport helpers for the regularized linear estimate

This module exposes the exact-order constant collapse needed by the regularized Cauchy estimate.
The sharper weighted Leibniz sum is already
`Limit.sobolevNormQ_sepsMoment_le`; its name therefore cannot honestly be reused here.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- **`lem:P00-Smap`, at the exact moment order.** The regularized moment transform obeys

`‖(S_ε c)_α‖_{H^{q₀}} ≤ Γ_{|α|} ∑_{γ ≤ α} ‖c_{α-γ}‖_{H^{q₀}}`.

The existing theorem `sobolevNormQ_sepsMoment_le` gives the sharper sum with coefficient
`multiChoose α γ * SigmaConst d |γ|`.  Each coefficient is bounded by their complete
nonnegative sum, and `Nonlinear.sum_multiChoose_mul_SigmaConst_le_GammaConst α le_rfl`
collapses that sum to `GammaConst d |α|`.

The parameter and admissibility binders are retained in the P15 interface, although this
pointwise regularizer estimate itself is valid without spending them. -/
theorem sobolevNormQ_sepsMoment_le_GammaConst (P : LDParameters d) {q0 : ℝ}
    (_hq0 : q0Admissible P q0) {ε _t : ℝ} (hε : 0 < ε)
    (c : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (c α')) (coeffMeasure d d))
    (hfin : ∀ γ ∈ Finset.Iic α, weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry (c (α - γ))) ≠ ⊤) :
    sobolevNormQ q0 (mixedCoeffUncurry (sepsMoment ε c α))
      ≤ Nonlinear.GammaConst d (∑ i, α i)
          * ∑ γ ∈ Finset.Iic α,
            sobolevNormQ q0 (mixedCoeffUncurry (c (α - γ))) := by
  classical
  have hbase := (sobolevNormQ_sepsMoment_le hε q0 c α hmeas hfin).2
  have hcollapse :=
    Nonlinear.sum_multiChoose_mul_SigmaConst_le_GammaConst α (m := ∑ i, α i) le_rfl
  refine le_trans hbase ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun γ hγ => ?_
  have hcoeff : ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
      * GaussianSymbol.SigmaConst d (∑ i, γ i)
        ≤ Nonlinear.GammaConst d (∑ i, α i) := by
    refine le_trans (Finset.single_le_sum (s := Finset.Iic α) (f := fun β =>
      ((Nonlinear.multiChoose α β : ℕ) : ℝ)
        * GaussianSymbol.SigmaConst d (∑ i, β i)) ?_ hγ) hcollapse
    intro β _
    exact mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _)
  exact mul_le_mul_of_nonneg_right
    hcoeff (sobolevNormQ_nonneg _ _)

/-! ## Exact cancellation for the zero Leibniz summand -/

/-- The real Gaussian multiplier and the real Sobolev multiplier commute pointwise. -/
private theorem sobolevMulCoeff_Seps_comm (q ε : ℝ) (g : MixedCoeffField d d) :
    sobolevMulCoeff q (Seps ε g) = Seps ε (sobolevMulCoeff q g) := by
  funext k η
  simp only [sobolevMulCoeff_apply, Seps_apply]
  ring

/-- **Blueprint item 20 — exact cancellation after sliding the outer `S_ε`.**

The zero Leibniz summand in the regularized linear term has an outer `S_ε` and an inner
`𝒟ₜ(S_ε g)`. Self-adjointness of the real Gaussian symbol moves the outer multiplier to the
left factor, and `sobolevMulCoeff_Seps_comm` identifies that factor with the same
`S_ε g` occurring inside `𝒟ₜ`. The landed arbitrary-order cancellation theorem then applies
without gaining a Sobolev bracket.

This is the narrow form consumed by the `γ = 0` branch of the P15 Cauchy estimate. -/
theorem re_coeffPairing_shearDot_dtMul_Seps_eq_comm (q ε : ℝ) {t : ℝ}
    (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d),
      E (-l) j = (starRingEnd ℂ) (E l j))
    (L : CancelLicense q t E (Seps ε g)) :
    (coeffPairing (sobolevMulCoeff q g)
        (sobolevMulCoeff q
          (Seps ε (shearDot t E (dtMul t (Seps ε g)))))).re
      = (coeffPairing (sobolevMulCoeff q (Seps ε g))
          (commCoeff q t E (Seps ε g))).re := by
  have hmain := re_coeffPairing_shearDot_dtMul_eq_comm q E (Seps ε g) hconj L
  rw [sobolevMulCoeff_Seps_comm q ε,
    coeffPairing_Seps_symm, ← sobolevMulCoeff_Seps_comm q ε g]
  exact hmain

/-! ## The corrected `Lin` pairing surface -/

/-- Sum the landed per-index sheared-product estimate over the retained moment range. -/
theorem xlowNorm_shearDot_le_of_field_bounds (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {t : ℝ} (ht : 0 ≤ t)
    (E : LatticeVec d → Fin d → ℂ)
    (u : (Fin d → ℕ) → Fin d → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d,
      Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hu : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u α j k) volume)
    (hufin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u α j)) ≠ ⊤)
    (hsum : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ShearSummable t E (u α))
    {A B : ℝ} (hB0 : 0 ≤ B)
    (hA : ∀ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) ≤ A)
    (hB : ∀ j : Fin d,
      Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) ≤ B) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (shearDot t E (u α)))
      ≤ peetreConst q0
          * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
              sobolevNormQ q0 (mixedCoeffUncurry (u α j)) := by
  rw [xlowNorm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun α hα =>
    sobolevNormQ_shearDot_vector_le_of_field_bounds P hq0 ht E (u α)
      hE1 hE2 (hu α) (hufin α hα) (hsum α hα) hB0 hA hB

/-- The applied commutator estimate with the background field regularized by `J_ε`.
This is the same mode-sum proof as `commCoeff_bound_at_background`; the only changed input is
`trace_bound_Jeps`, whose constant is independent of `ε`. -/
theorem commCoeff_bound_at_reg_background (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {N : ℕ} (hN : (N : ℝ) = q0 + 1) {Pw C_W gamma ε : ℝ}
    (hε : 0 < ε) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hPw : 0 ≤ Pw)
    (hside : (d : ℝ) / 2 < Pw + gamma - (N : ℝ))
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hafin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (η - ξ) : ℂ) * a 0 k ξ))
    {t : ℝ} (ht : 0 ≤ t) (w : MixedCoeffField d d)
    (hw : ∀ k : LatticeVec d,
      AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry w) ≠ ⊤) :
    sobolevNormQ 0
        (mixedCoeffUncurry (commCoeff q0 t (fieldCoeff ε W (a 0) t) w))
      ≤ commConst q0 * (1 + t) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
          * ((d : ℝ) * fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
              * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)))
          * sobolevNormQ q0 (mixedCoeffUncurry w) := by
  classical
  have hmode : ∀ j : Fin d,
      Summable (fun l : LatticeVec d =>
          latticeBracket l ^ (N : ℝ) * ‖fieldCoeff ε W (a 0) t l j‖)
        ∧ ∑' l : LatticeVec d,
            latticeBracket l ^ (N : ℝ) * ‖fieldCoeff ε W (a 0) t l j‖
              ≤ fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
                  * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)) := by
    intro j
    rw [fieldCoeff_eq_bareFieldCoeff]
    exact bareFieldCoeff_mode_sum_le_of_trace hq hCW hgam hside W hW a (Jeps ε (a 0))
      hL2 hafin t j (fun k =>
        trace_bound_Jeps hε hPw hq a hvel hreg hL2 hint t k)
  have hexp : ∀ l : LatticeVec d,
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖fieldCoeff ε W (a 0) t l j‖
        = ∑ j : Fin d,
            latticeBracket l ^ (N : ℝ) * ‖fieldCoeff ε W (a 0) t l j‖ := by
    intro l
    rw [hN, Finset.mul_sum]
  have hEs : Summable fun l : LatticeVec d =>
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖fieldCoeff ε W (a 0) t l j‖ := by
    refine (summable_finsetSum
      (F := fun (j : Fin d) (l : LatticeVec d) =>
        latticeBracket l ^ (N : ℝ) * ‖fieldCoeff ε W (a 0) t l j‖)
      (Finset.univ : Finset (Fin d)) fun j _ => (hmode j).1).congr ?_
    intro l
    exact (hexp l).symm
  have htsum : ∑' l : LatticeVec d,
        latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖fieldCoeff ε W (a 0) t l j‖
      ≤ (d : ℝ) * fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
          * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)) := by
    rw [tsum_congr hexp, Summable.tsum_finsetSum
      (fun j _ => (hmode j).1)]
    calc
      ∑ j : Fin d, ∑' l : LatticeVec d,
          latticeBracket l ^ (N : ℝ) * ‖fieldCoeff ε W (a 0) t l j‖
          ≤ ∑ _j : Fin d, fieldSumConst d (Nat.floor P.m) N Pw C_W gamma
              * xlowNorm P Pw (fun α => mixedCoeffUncurry (a α)) :=
            Finset.sum_le_sum fun j _ => (hmode j).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  refine le_trans (commCoeff_sobolevNormQ_le P hq0 ht _ w hEs hw hwfin) ?_
  have hK0 : 0 ≤ commConst q0 * (1 + t) *
      (Real.sqrt 2 * jbr t) ^ (q0 + 1) := by
    have h1 : 0 ≤ commConst q0 := commConst_nonneg hq0.pos.le
    have h2 : 0 ≤ 1 + t := by linarith
    have h3 : 0 ≤ (Real.sqrt 2 * jbr t) ^ (q0 + 1) :=
      Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos t).le) _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htsum hK0) (sobolevNormQ_nonneg _ _)

end

end Limit

end LandauDamping
