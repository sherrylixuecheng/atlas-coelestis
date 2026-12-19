import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonPairing

/-!
# Transfer the pairing inequality back from canonical completion

Every coefficient read by the equation and energy is retained. The completion proof therefore
adds no public full-naming or full-measurability hypothesis.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}

/-- The streaming bracket only reads its selected and immediately lower moments. -/
theorem dtMoment_congr_retained {a b : (Fin d → ℕ) → MixedCoeffField d d} {n : ℕ}
    (hab : ∀ alpha ∈ multiIndexLeDeg d n, a alpha = b alpha) (t : ℝ)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d n) :
    dtMoment t a alpha = dtMoment t b alpha := by
  funext j k eta
  simp only [dtMoment_apply, hab alpha halpha,
    hab _ (mem_multiIndexLeDeg_sub_single halpha j)]

/-- The difference RHS is invariant under changes outside the retained range. -/
theorem unregDiffRhs_congr_retained (W : LatticeVec d → ℂ)
    {a b a' b' : (Fin d → ℕ) → MixedCoeffField d d} {n : ℕ}
    (hab : ∀ alpha ∈ multiIndexLeDeg d n, a alpha = b alpha)
    (hab' : ∀ alpha ∈ multiIndexLeDeg d n, a' alpha = b' alpha)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d n) :
    unregDiffRhs W t a a' f0 alpha = unregDiffRhs W t b b' f0 alpha := by
  have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d n := by simp [mem_multiIndexLeDeg]
  have hdiff : ∀ beta ∈ multiIndexLeDeg d n, (a - a') beta = (b - b') beta :=
    fun beta hbeta => by simp only [Pi.sub_apply, hab beta hbeta, hab' beta hbeta]
  have hdt := dtMoment_congr_retained hab t halpha
  have hdtd := dtMoment_congr_retained hdiff t halpha
  simp only [unregDiffRhs, hdt, hdtd, hdiff 0 hz, hab' 0 hz]

/-- A retained coefficient replacement preserves the low norm exactly. -/
theorem xlowNorm_congr_retained (P : LDParameters d) (q : ℝ)
    {a b : (Fin d → ℕ) → MixedCoeffField d d}
    (hab : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), a alpha = b alpha) :
    xlowNorm P q (fun alpha => mixedCoeffUncurry (a alpha)) =
      xlowNorm P q (fun alpha => mixedCoeffUncurry (b alpha)) := by
  rw [xlowNorm_def, xlowNorm_def]
  apply Finset.sum_congr rfl
  intro alpha halpha
  rw [hab alpha halpha]

/-- The pairing inequality from horizon classes and separate solution envelopes only.
Canonical completion discharges the legacy algebraic interface without changing the class. -/
theorem unregOn_lin_pairing_le (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} (U U' : UnregProfileSolutionOn P W T)
    (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') {S S' : ℝ}
    (hU : HasPolynomialEnvelopeOn U.a T (uniqSigma q0 d) S (Nat.floor P.m))
    (hU' : HasPolynomialEnvelopeOn U'.a T (uniqSigma q0 d) S' (Nat.floor P.m))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) alpha))
        (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha))).re
      ≤ 2 * xlowNorm P q0 (fun alpha => mixedCoeffUncurry ((U.a t - U'.a t) alpha))
        * (uniqConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2)
          * xlowNorm P q0 (fun alpha => mixedCoeffUncurry ((U.a t - U'.a t) alpha))) := by
  have hC : HasPolynomialEnvelopeOn U.completeMoments.a T (uniqSigma q0 d) S
      (Nat.floor P.m) := by
    intro s hs alpha halpha k eta
    change mixedBracket k eta ^ _ * ‖U.completedMoments s alpha k eta‖ ≤ S
    rw [U.completedMoments_eq hs halpha]
    exact hU s hs alpha halpha k eta
  have hC' : HasPolynomialEnvelopeOn U'.completeMoments.a T (uniqSigma q0 d) S'
      (Nat.floor P.m) := by
    intro s hs alpha halpha k eta
    change mixedBracket k eta ^ _ * ‖U'.completedMoments s alpha k eta‖ ≤ S'
    rw [U'.completedMoments_eq hs halpha]
    exact hU' s hs alpha halpha k eta
  have L := unregDiffLicenseOn_of_envelopes CU.completeMoments CU'.completeMoments hC hC'
  have hmain := unregOn_lin_pairing_le_of_full_data P U.completeMoments U'.completeMoments
    CU.completeMoments CU'.completeMoments L
    (fun s _ => U'.completedMoments_naming s)
    (fun s hs alpha => CU.completedMoments_meas hs alpha)
    (fun s hs alpha => CU'.completedMoments_meas hs alpha) ht
  have ha : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      U.completeMoments.a t alpha = U.a t alpha := fun _ h => U.completedMoments_eq ht h
  have hb : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      U'.completeMoments.a t alpha = U'.a t alpha := fun _ h => U'.completedMoments_eq ht h
  have hd : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      (U.completeMoments.a t - U'.completeMoments.a t) alpha = (U.a t - U'.a t) alpha :=
    fun alpha halpha => by simp only [Pi.sub_apply, ha alpha halpha, hb alpha halpha]
  have hx := xlowNorm_congr_retained P q0 hd
  rw [hx] at hmain
  convert hmain using 1
  apply Finset.sum_congr rfl
  intro alpha halpha
  -- the completion keeps the equilibrium row, but only definitionally, so it has to be named
  -- before the retained-index congruence can be rewritten
  have hf0 : U.completeMoments.f0 = U.f0 := rfl
  rw [hd alpha halpha, hf0, unregDiffRhs_congr_retained W ha hb U.f0 t halpha]

end
end Limit
end LandauDamping
