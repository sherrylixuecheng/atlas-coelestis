import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonEnergy
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonFlat
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonPairingTransfer
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonContinuity

/-!
# Closed-horizon uniqueness from single-solution data

This assembler derives the pair licenses, flat RHS bound, energy identity, endpoint continuity
and quadratic estimate. Separate solution/equilibrium envelopes remain membership inputs;
the original-class and limit membership bridges derive them independently.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}

/-- Same-potential, same-equilibrium and same-initial-data uniqueness on the closed horizon.
No pair license, energy identity or endpoint derivative is a hypothesis. -/
theorem unregOn_uniqueness_of_envelopes (P : LDParameters d)
    {q0 T M C_W gamma : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (U U' : UnregProfileSolutionOn P W T)
    (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U')
    (hT : 0 ≤ T) (hf0 : U.f0 = U'.f0) {S Fc : ℝ} (hS : 0 ≤ S) (hFc : 0 ≤ Fc)
    (hU : HasPolynomialEnvelopeOn U.a T (uniqSigma q0 d) S (Nat.floor P.m))
    (hU' : HasPolynomialEnvelopeOn U'.a T (uniqSigma q0 d) S (Nat.floor P.m))
    (hf0env : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k eta,
      mixedBracket k eta ^ (q0 + 1) * ‖U.f0 alpha k eta‖ ≤ Fc)
    (h0 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), U.a 0 alpha = U'.a 0 alpha) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      mixedCoeffUncurry (U.a t alpha) =ᵐ[coeffMeasure d d] mixedCoeffUncurry (U'.a t alpha) := by
  classical
  obtain ⟨B, _, hflat⟩ := exists_flat_bound_unregOnDiffRhs CU CU' hT hS hFc hU hU' hf0env
  let Sd : ℝ → ℝ := fun t => ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) alpha))
      (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha))).re
  let C : ℝ := uniqConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2)
  have hM := CU.M_nonneg hT
  have hUC : 0 ≤ uniqConst d P q0 M C_W gamma N :=
    uniqConst_nonneg d P CU.hq CU.hq0 CU.hN CU.hCW CU.hgam hM
  have hC : 0 ≤ C := mul_nonneg hUC (Real.rpow_nonneg (by linarith) _)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun s => sqXlow P q0 (U.a s - U'.a s)) (Sd t) t := by
    intro t ht
    exact sq_xlowNorm_hasDerivAt P q0 (fun s => U.a s - U'.a s)
      (fun alpha => unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha)
      (fun alpha halpha => unregOn_energy_hasDerivAt_of_envelopes CU CU' hf0
        hS hS hU hU' hflat ht halpha)
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Sd t ≤ cauchyGronRate P C * sqXlow P q0 (U.a t - U'.a t) := by
    intro t ht
    have htcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    have hpair := unregOn_lin_pairing_le P U U' CU CU' hU hU' htcc
    have hpow : (1 + t) ^ (q0 + 2) ≤ (1 + T) ^ (q0 + 2) :=
      Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith [CU.hq0.pos])
    have hcoef : uniqConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2) ≤ C :=
      mul_le_mul_of_nonneg_left hpow hUC
    let X := xlowNorm P q0 (fun alpha => mixedCoeffUncurry ((U.a t - U'.a t) alpha))
    have hX : 0 ≤ X := xlowNorm_nonneg P q0 _
    have hstep : Sd t ≤ 2 * C * X ^ 2 := by
      calc
        Sd t ≤ 2 * X * (uniqConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2) * X) := hpair
        _ ≤ 2 * X * (C * X) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcoef hX) (by positivity)
        _ = _ := by ring
    have hx := xlowNorm_le_card_mul_sqXlow P q0 (U.a t - U'.a t)
    have hcard : 0 ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Nat.cast_nonneg _
    have hsq := sqXlow_nonneg P q0 (U.a t - U'.a t)
    have hsqrtCard := Real.sq_sqrt hcard
    have hsqrtEnergy := Real.sq_sqrt hsq
    have hx2 : X ^ 2 ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) *
        sqXlow P q0 (U.a t - U'.a t) := by
      have hprod : 0 ≤ Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) *
          Real.sqrt (sqXlow P q0 (U.a t - U'.a t)) := by positivity
      have hpow2 := mul_self_le_mul_self hX hx
      simpa only [← pow_two, mul_pow, hsqrtCard, hsqrtEnergy] using hpow2
    calc
      Sd t ≤ 2 * C * X ^ 2 := hstep
      _ ≤ 2 * C * (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) *
          sqXlow P q0 (U.a t - U'.a t)) := mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ ≤ cauchyGronRate P C * sqXlow P q0 (U.a t - U'.a t) := by
        rw [cauchyGronRate_def]
        nlinarith
  have hs0 : sqXlow P q0 (U.a 0 - U'.a 0) = 0 := by
    rw [sqXlow_def]
    apply Finset.sum_eq_zero
    intro alpha halpha
    have hz : mixedCoeffUncurry ((U.a 0 - U'.a 0) alpha) = (0 : CoeffIndex d d → ℂ) := by
      funext p
      simp only [mixedCoeffUncurry, Pi.sub_apply, h0 alpha halpha, sub_self, Pi.zero_apply]
    rw [hz, sobolevNormQ_zero_field]
    ring
  have hzero := sqXlow_eq_zero_on_Icc P (fun t => U.a t - U'.a t) Sd hT
    (continuousOn_sqXlow_unregOn_diff CU CU' hS hS hU hU') hderiv hbound hs0
  intro t ht alpha halpha
  have hxl := xlowNorm_eq_zero_of_sqXlow_eq_zero P q0 (U.a t - U'.a t) (hzero t ht)
  have hnorm0 : sobolevNormQ q0 (mixedCoeffUncurry ((U.a t - U'.a t) alpha)) = 0 := by
    rw [xlowNorm_def] at hxl
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun beta _ => sobolevNormQ_nonneg q0 _)).mp
      hxl alpha halpha
  have hfin := CU.diff_fin0 CU' t ht alpha halpha
  have hfun0 : weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry ((U.a t - U'.a t) alpha)) = 0 := by
    have htoReal : (weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry ((U.a t - U'.a t) alpha))).toReal = 0 := by
      rw [sobolevNormQ] at hnorm0
      exact (Real.sqrt_eq_zero ENNReal.toReal_nonneg).mp hnorm0
    rcases (ENNReal.toReal_eq_zero_iff _).mp htoReal with hz | hz
    · exact hz
    · exact absurd hz hfin
  have hae := ae_eq_zero_of_weightedCoeffSq_eq_zero q0
    (UnregClassOn.diff_meas t ht alpha halpha U U') hfun0
  filter_upwards [hae] with p hp
  exact sub_eq_zero.mp hp

end
end Limit
end LandauDamping
