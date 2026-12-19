import LandauDamping.Book.PublicAssembly.UniquenessOn

/-! # Same-data uniqueness on a smaller construction horizon

The constructed class is obtained independently from the Schwartz equilibrium and then
restricted to the comparison interval. The competitor need not exist on the full construction
horizon. All class parameters are synchronized explicitly before comparison.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
noncomputable section
variable {d : ℕ}

/-- Compare the constructed limit with a reduced horizon class on any contained interval.
The analytic equilibrium input constructs the limit class without extending the competitor. -/
theorem EpsilonLimitEquationSetup.unique_against_unregClassOn_subhorizon
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    {q0 T M C_W gamma lam lam0 : ℝ} {N n q Q : ℕ} {W : LatticeVec d → ℂ}
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hQ : (d : ℝ) / 2 < (Q : ℝ))
    (V : UnregProfileSolutionOn (momentOrderParameters P Q hQ) W T)
    (CV : UnregClassOn (momentOrderParameters P Q hQ) W q0 T M C_W gamma N V)
    (hW : D.toEpsilonLimitSetup.W = W) (hq0 : D.toEpsilonLimitSetup.q0 = q0)
    (hCW : D.toEpsilonLimitSetup.C_W = C_W)
    (hgamma : D.toEpsilonLimitSetup.gamma = gamma) (hN : D.toEpsilonLimitSetup.N = N)
    (hT : T ≤ D.toEpsilonLimitSetup.T) (hT0 : 0 ≤ T)
    (hf0 : D.toEpsilonLimitSetup.f0 = V.f0)
    (hq : d < 2 * q) (hnq : n + q ≤ Q) (hbudget : n + 2 + q ≤ Nat.floor P.m)
    (hlam : 0 < lam) (hlt : lam < lam0)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hanalytic : AnalyticProfileL2 (n + 1) lam0 (schwartzProfile g))
    (hg : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz g)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        (starRingEnd ℂ) ((D.toEpsilonLimitSetup.S eps).a t 0 k eta))
    (h0 : ∀ alpha ∈ multiIndexLeDeg d n,
      D.toEpsilonLimitSetup.limitMomentRep alpha 0 = V.a 0 alpha) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d n,
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentRep alpha t)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (V.a t alpha) := by
  subst W
  subst q0
  subst C_W
  subst gamma
  subst N
  obtain ⟨U, ha, hUf0, CU, hUenv⟩ := D.exists_unregClassOn_limit_of_schwartz
    hq hn hbudget hlam hlt g hanalytic hg hconj
  have hnQ : n ≤ Nat.floor (momentOrderParameters P Q hQ).m := by
    rw [floor_momentOrderParameters_m]; omega
  let V' := V.reduceMoments n hn hnQ
  let CV' := CV.reduceMoments n hn hnQ
  let U' := U.restrictHorizon hT0 hT
  let CU' := CU.restrictHorizon hT0 hT
  let B := max
    (max D.toEpsilonLimitSetup.M
      (limitHorizonClassBound P D.toEpsilonLimitSetup.q0 n q D.toEpsilonLimitSetup))
    (xmidNorm (momentOrderParameters P n hn) D.toEpsilonLimitSetup.q0
      (fun a => mixedCoeffUncurry (D.toEpsilonLimitSetup.f0 a)))
  let CU'' := CU'.monoSize (show B ≤ max B M from le_max_left _ _)
  let CV'' := CV'.monoSize (show M ≤ max B M from le_max_right _ _)
  let S := max
    (limitPolynomialEnvelopeConst P q D.toEpsilonLimitSetup.M
      D.toEpsilonLimitSetup.T (uniqSigma D.toEpsilonLimitSetup.q0 d))
    (Csup d q 0 0 (uniqSigma D.toEpsilonLimitSetup.q0 d) * M)
  have henvU : HasPolynomialEnvelopeOn U'.a T
      (uniqSigma D.toEpsilonLimitSetup.q0 d) S n := by
    intro t ht alpha halpha k eta
    exact (hUenv t ⟨ht.1, ht.2.trans hT⟩ alpha halpha k eta).trans (le_max_left _ _)
  have henvV : HasPolynomialEnvelopeOn V'.a T
      (uniqSigma D.toEpsilonLimitSetup.q0 d) S n := by
    exact (CV.hasPolynomialEnvelopeOn hq (by
      rw [floor_momentOrderParameters_m]; exact hnq)).mono (le_max_right _ _)
  have hS : 0 ≤ S := (limitPolynomialEnvelopeConst_pos P hq
    D.toEpsilonLimitSetup.M_nonneg (by
      unfold uniqSigma
      have := CV.hq0.pos
      positivity)).le.trans (le_max_left _ _)
  have hF : 0 ≤ Csup d q 0 0 (D.toEpsilonLimitSetup.q0 + 1) * M :=
    mul_nonneg (Csup_pos d q hq 0 0 _).le (CV.M_nonneg hT0)
  have hfm := floor_momentOrderParameters_m P n hn
  have henvU' : HasPolynomialEnvelopeOn U'.a T
      (uniqSigma D.toEpsilonLimitSetup.q0 d) S
      (Nat.floor (momentOrderParameters P n hn).m) := by rw [hfm]; exact henvU
  have henvV' : HasPolynomialEnvelopeOn V'.a T
      (uniqSigma D.toEpsilonLimitSetup.q0 d) S
      (Nat.floor (momentOrderParameters P n hn).m) := by rw [hfm]; exact henvV
  have hf : U'.f0 = V'.f0 := hUf0.trans hf0
  have hfenv : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m),
      ∀ k eta, mixedBracket k eta ^ (D.toEpsilonLimitSetup.q0 + 1) *
        ‖U'.f0 alpha k eta‖ ≤ Csup d q 0 0 (D.toEpsilonLimitSetup.q0 + 1) * M := by
    rw [hfm]
    intro alpha halpha k eta
    change mixedBracket k eta ^ (D.toEpsilonLimitSetup.q0 + 1) *
      ‖U.f0 alpha k eta‖ ≤ _
    rw [hUf0, hf0]
    exact CV.envBound_f0_moment hq (by
      rw [floor_momentOrderParameters_m]
      rw [mem_multiIndexLeDeg] at halpha
      omega) k eta
  have hz : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m),
      U'.a 0 alpha = V'.a 0 alpha := by
    rw [hfm]
    intro alpha halpha
    change U.a 0 alpha = V.a 0 alpha
    rw [ha]
    exact h0 alpha halpha
  have hu := unregOn_uniqueness_of_envelopes (momentOrderParameters P n hn)
    U' V' CU'' CV'' hT0 hf hS hF henvU' henvV' hfenv hz
  simpa only [U', V', UnregProfileSolutionOn.restrictHorizon,
    UnregProfileSolutionOn.reduceMoments, ha, floor_momentOrderParameters_m] using hu

end
end LandauDamping.Limit
