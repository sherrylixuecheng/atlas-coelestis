import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonUniqueness

/-!
# Original-competitor horizon uniqueness

This is the bridge from the advertised global class to the closed-horizon comparison theorem.
Both competitors are merely restricted in time and in the finite moment range; their polynomial
envelopes are consequences of the original class. No Gevrey hypothesis is imposed on either.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
noncomputable section
variable {d : ℕ}

/-- Two members of the advertised global class with the same potential, equilibrium and initial
coefficients agree on every retained moment of any admissible reduced range. -/
theorem unreg_uniqueness_on_of_classes (P : LDParameters d)
    {q0 T M C_W gamma : ℝ} {N n q : ℕ} {W : LatticeVec d → ℂ}
    (U U' : UnregProfileSolution P W)
    (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    (hq : d < 2 * q) (hn : (d : ℝ) / 2 < (n : ℝ))
    (hnP : n ≤ Nat.floor P.m) (hbudget : n + q ≤ Nat.floor P.m)
    (hT : 0 ≤ T) (hf0 : U.f0 = U'.f0)
    (h0 : ∀ alpha ∈ multiIndexLeDeg d n, U.a 0 alpha = U'.a 0 alpha) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d n,
      mixedCoeffUncurry (U.a t alpha) =ᵐ[coeffMeasure d d]
        mixedCoeffUncurry (U'.a t alpha) := by
  let P' := momentOrderParameters P n hn
  let V := (U.restrictOn T).reduceMoments n hn hnP
  let V' := (U'.restrictOn T).reduceMoments n hn hnP
  let C := (CU.restrictOn.reduceMoments n hn hnP)
  let C' := (CU'.restrictOn.reduceMoments n hn hnP)
  have henv := CU.hasPolynomialEnvelopeOn hq hbudget
  have henv' := CU'.hasPolynomialEnvelopeOn hq hbudget
  have hf0env : ∀ alpha ∈ multiIndexLeDeg d n, ∀ k eta,
      mixedBracket k eta ^ (q0 + 1) * ‖U.f0 alpha k eta‖
        ≤ Csup d q 0 0 (q0 + 1) * M := by
    intro alpha halpha k eta
    exact CU.envBound_f0_moment hq (by
      rw [mem_multiIndexLeDeg] at halpha
      omega) k eta
  -- the reduced parameter's retained range is `n`, but only propositionally
  -- (`Nat.floor_natCast`), so each hypothesis has to be transported explicitly
  have hfm : Nat.floor P'.m = n := floor_momentOrderParameters_m P n hn
  have henvV : HasPolynomialEnvelopeOn V.a T (uniqSigma q0 d)
      (Csup d q 0 0 (uniqSigma q0 d) * M) (Nat.floor P'.m) := by
    rw [hfm]; exact henv
  have henvV' : HasPolynomialEnvelopeOn V'.a T (uniqSigma q0 d)
      (Csup d q 0 0 (uniqSigma q0 d) * M) (Nat.floor P'.m) := by
    rw [hfm]; exact henv'
  have hf0envV : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P'.m), ∀ k eta,
      mixedBracket k eta ^ (q0 + 1) * ‖V.f0 alpha k eta‖
        ≤ Csup d q 0 0 (q0 + 1) * M := by
    rw [hfm]; exact hf0env
  have h0V : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P'.m), V.a 0 alpha = V'.a 0 alpha := by
    rw [hfm]; exact h0
  have h := unregOn_uniqueness_of_envelopes P' V V' C C' hT hf0
    (S := Csup d q 0 0 (uniqSigma q0 d) * M)
    (Fc := Csup d q 0 0 (q0 + 1) * M)
    (mul_nonneg (Csup_pos d q hq 0 0 (uniqSigma q0 d)).le (C.M_nonneg hT))
    (mul_nonneg (Csup_pos d q hq 0 0 (q0 + 1)).le (C.M_nonneg hT))
    henvV henvV' hf0envV h0V
  intro t ht alpha halpha
  exact h t ht alpha (by rw [hfm]; exact halpha)

end
end Limit
end LandauDamping
