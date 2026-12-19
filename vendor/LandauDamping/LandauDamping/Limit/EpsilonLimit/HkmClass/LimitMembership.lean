import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonAssembly
import LandauDamping.Limit.EpsilonLimit.HkmClass.DirectEnvelope
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentTimeContinuity
import LandauDamping.Limit.EpsilonLimit.HkmClass.SchwartzEquilibrium
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentEquationSchwartz

/-!
# Uniform horizon-class membership of the epsilon limit

The limiting moments are packaged in the horizon class at an arbitrary retained order covered by
one trace. One explicit bound is chosen before time and moment are quantified. Equilibrium fields
are transported from a same-equilibrium reference member; solution fields come from the limiting
Gevrey estimate and the limiting moment equation. Gevrey is used only to prove membership.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}

/-- A single horizon-wide bound for the limiting class at retained order `n`. -/
def limitHorizonClassBound (P : LDParameters d) (q0 : ℝ) (n q : ℕ)
    (D : EpsilonLimitSetup P) : ℝ :=
  ((multiIndexLeDeg d n).card : ℝ) *
    Real.sqrt (gevreyCoeffBound d (gevreyMomentSupConst d P q 0 D.M)
      (lam P D.T) P.s (pmidOf (uniqSigma q0 d) d))

/-- The limiting bound is nonnegative. -/
theorem limitHorizonClassBound_nonneg (P : LDParameters d) (q0 : ℝ) (n q : ℕ)
    (D : EpsilonLimitSetup P) : 0 ≤ limitHorizonClassBound P q0 n q D := by
  exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The epsilon limit belongs to the same horizon class as a same-equilibrium reference member,
after enlarging their common size to the maximum of the old and explicit limiting bounds. -/
theorem EpsilonLimitEquationSetup.exists_unregClassOn_limit {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q n : ℕ} (hq : d < 2 * q)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hbudget : n + 2 + q ≤ Nat.floor P.m)
    {q0 M C_W gamma : ℝ} {N : ℕ}
    (V : UnregProfileSolutionOn (momentOrderParameters P n hn) D.toEpsilonLimitSetup.W
      D.toEpsilonLimitSetup.T)
    (CV : UnregClassOn (momentOrderParameters P n hn) D.toEpsilonLimitSetup.W q0
      D.toEpsilonLimitSetup.T M C_W gamma N V)
    (hf0 : D.toEpsilonLimitSetup.f0 = V.f0)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        (starRingEnd ℂ) ((D.toEpsilonLimitSetup.S eps).a t 0 k eta))
    {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ n + 1 →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < n + 1 → ∀ (i : Fin d)
      (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.f0 gam mm
          (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * D.toEpsilonLimitSetup.f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau) :
    ∃ U : UnregProfileSolutionOn (momentOrderParameters P n hn) D.toEpsilonLimitSetup.W
        D.toEpsilonLimitSetup.T,
      U.a = (fun t beta => D.toEpsilonLimitSetup.limitMomentRep beta t) ∧
      U.f0 = D.toEpsilonLimitSetup.f0 ∧
      UnregClassOn (momentOrderParameters P n hn) D.toEpsilonLimitSetup.W q0
        D.toEpsilonLimitSetup.T
        (max M (limitHorizonClassBound P q0 n q D.toEpsilonLimitSetup)) C_W gamma N U ∧
      HasPolynomialEnvelopeOn U.a D.toEpsilonLimitSetup.T (uniqSigma q0 d)
        (limitPolynomialEnvelopeConst P q D.toEpsilonLimitSetup.M
          D.toEpsilonLimitSetup.T (uniqSigma q0 d)) n := by
  classical
  obtain ⟨U, ha, hUf0⟩ := D.unregProfileSolutionOn_limit hq hn (by omega) hf0bd hf0line
  let B := limitHorizonClassBound P q0 n q D.toEpsilonLimitSetup
  let C := CV.monoSize (show M ≤ max M B from le_max_left _ _)
  have hdec : ∀ t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      ∀ beta ∈ multiIndexLeDeg d n,
        HasMixedGevreyDecay (D.toEpsilonLimitSetup.limitMomentRep beta t)
          (gevreyMomentSupConst d P q 0 D.toEpsilonLimitSetup.M)
          (lam P D.toEpsilonLimitSetup.T) P.s := by
    intro t ht beta hbeta
    exact D.toEpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep_horizon ht hq (by
      rw [mem_multiIndexLeDeg] at hbeta
      omega)
  have hsig : 0 ≤ uniqSigma q0 d := by
    unfold uniqSigma
    have := C.hq0.pos
    positivity
  have hpmid : 0 ≤ pmidOf (uniqSigma q0 d) d := pmidOf_nonneg hsig
  -- the zeroth limiting moment is the landed pointwise representative, and the reduced
  -- parameter's retained range is `n` -- both only propositionally
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      D.toEpsilonLimitSetup.limitMomentRep 0 t = D.toEpsilonLimitSetup.limitCoeffRep t :=
    fun t ht => D.toEpsilonLimitSetup.limitMomentRep_zero hq (by omega) ht
  have hmemn : ∀ beta : Fin d → ℕ,
      beta ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m) →
      beta ∈ multiIndexLeDeg d n := by
    intro beta hbeta
    simpa only [floor_momentOrderParameters_m] using hbeta
  refine ⟨U, ha, hUf0, ?_, ?_⟩
  · refine {
      hq := C.hq
      hq0 := C.hq0
      hN := C.hN
      hCW := C.hCW
      hgam := C.hgam
      hW := C.hW
      hWconj := C.hWconj
      hbconj := ?_
      hareg := ?_
      hS3 := ?_
      hS3mid := ?_
      hL2 := ?_
      hfin := ?_
      hbound := ?_
      hf0meas := ?_
      hf0fin := ?_
      hf0bound := ?_
      hf0areg := ?_
      hf0L2 := ?_
      htime := ?_ }
    · intro t ht k eta
      simpa only [ha, Pi.zero_apply, hzero t ht] using
        D.toEpsilonLimitSetup.limitCoeffRep_conj hconj t k eta
    · intro t ht k
      simpa only [ha, floor_momentOrderParameters_m, hzero t ht] using
        D.toEpsilonLimitSetup.contDiff_limitCoeffRep hq ht hbudget k
    · intro t ht k
      simpa only [ha, floor_momentOrderParameters_m, hzero t ht] using
        D.toEpsilonLimitSetup.s3RegX_limitCoeffRep ht hq hbudget C.hq0.pos.le k
    · intro t ht k
      simpa only [ha, floor_momentOrderParameters_m, hzero t ht] using
        D.toEpsilonLimitSetup.s3RegX_limitCoeffRep ht hq hbudget
          (pmidOf_nonneg C.hq0.pos.le) k
    · intro t ht k beta hbeta
      simpa only [ha, sobolevGevreyWeight_zero_zero] using
        (hdec t ht beta (hmemn beta hbeta)).integrable_sobolevFibre_sq hpmid k
    · intro t ht beta hbeta
      simpa only [ha] using
        (hdec t ht beta (hmemn beta hbeta)).weightedCoeffSq_ne_top hpmid
    · intro t ht
      have hxl := xlowNorm_le_of_gevreyDecay (momentOrderParameters P n hn) hpmid
        (fun beta hbeta => hdec t ht beta (hmemn beta hbeta))
      rw [floor_momentOrderParameters_m] at hxl
      simpa only [ha, xmidNorm, B, limitHorizonClassBound] using
        hxl.trans (le_max_right M B)
    · intro alpha
      simpa only [hUf0, hf0] using C.hf0meas alpha
    · intro alpha hα
      simpa only [hUf0, hf0] using C.hf0fin alpha hα
    · simpa only [hUf0, hf0] using C.hf0bound
    · intro k
      simpa only [hUf0, hf0] using C.hf0areg k
    · intro k alpha hα
      simpa only [hUf0, hf0] using C.hf0L2 k alpha hα
    · intro beta hbeta k eta
      simpa only [ha] using D.toEpsilonLimitSetup.continuousOn_limitMomentRep_time
        hq (by
          have hb := hmemn beta hbeta
          rw [mem_multiIndexLeDeg] at hb
          omega) k eta
  · intro t ht beta hbeta k eta
    simpa only [ha] using D.toEpsilonLimitSetup.polynomialEnvelope_limitMomentRep hq
      hsig ht (by
        rw [mem_multiIndexLeDeg] at hbeta
        omega) k eta

/-- The epsilon limit belongs to a horizon class using only its own regularized class data and
the public Schwartz equilibrium.  In particular no reference unregularized solution is needed.
The class size is enlarged once to cover the regularized bound, the explicit limiting bound, and
the actual equilibrium's initial norm. -/
theorem EpsilonLimitEquationSetup.exists_unregClassOn_limit_of_schwartz {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q n : ℕ} (hq : d < 2 * q)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hbudget : n + 2 + q ≤ Nat.floor P.m)
    {lam lam0 : ℝ} (hlam : 0 < lam) (hlt : lam < lam0)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hanalytic : AnalyticProfileL2 (n + 1) lam0 (schwartzProfile g))
    (hf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz g)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        (starRingEnd ℂ) ((D.toEpsilonLimitSetup.S eps).a t 0 k eta)) :
    ∃ U : UnregProfileSolutionOn (momentOrderParameters P n hn) D.toEpsilonLimitSetup.W
        D.toEpsilonLimitSetup.T,
      U.a = (fun t beta => D.toEpsilonLimitSetup.limitMomentRep beta t) ∧
      U.f0 = D.toEpsilonLimitSetup.f0 ∧
      UnregClassOn (momentOrderParameters P n hn) D.toEpsilonLimitSetup.W
        D.toEpsilonLimitSetup.q0 D.toEpsilonLimitSetup.T
        (max
          (max D.toEpsilonLimitSetup.M
            (limitHorizonClassBound P D.toEpsilonLimitSetup.q0 n q D.toEpsilonLimitSetup))
          (xmidNorm (momentOrderParameters P n hn) D.toEpsilonLimitSetup.q0
            (fun a => mixedCoeffUncurry (D.toEpsilonLimitSetup.f0 a))))
        D.toEpsilonLimitSetup.C_W D.toEpsilonLimitSetup.gamma D.toEpsilonLimitSetup.N U ∧
      HasPolynomialEnvelopeOn U.a D.toEpsilonLimitSetup.T
        (uniqSigma D.toEpsilonLimitSetup.q0 d)
        (limitPolynomialEnvelopeConst P q D.toEpsilonLimitSetup.M
          D.toEpsilonLimitSetup.T (uniqSigma D.toEpsilonLimitSetup.q0 d)) n := by
  classical
  let AD : AnalyticMomentDatum n lam (analyticMomentFamilyOfSchwartz g) :=
    analyticMomentDatum_of_schwartz n hlam.le hlt g hanalytic
  obtain ⟨U, ha, hUf0⟩ := D.unregProfileSolutionOn_limit_of_schwartz hq hn
    (by omega) g hf0
  let R := D.toEpsilonLimitSetup.C 1 one_pos
  let B := limitHorizonClassBound P D.toEpsilonLimitSetup.q0 n q D.toEpsilonLimitSetup
  let I := xmidNorm (momentOrderParameters P n hn) D.toEpsilonLimitSetup.q0
    (fun a => mixedCoeffUncurry (D.toEpsilonLimitSetup.f0 a))
  let M' := max (max D.toEpsilonLimitSetup.M B) I
  have hdec : ∀ t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      ∀ beta ∈ multiIndexLeDeg d n,
        HasMixedGevreyDecay (D.toEpsilonLimitSetup.limitMomentRep beta t)
          (gevreyMomentSupConst d P q 0 D.toEpsilonLimitSetup.M)
          (LandauDamping.lam P D.toEpsilonLimitSetup.T) P.s := by
    intro t ht beta hbeta
    exact D.toEpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep_horizon ht hq (by
      rw [mem_multiIndexLeDeg] at hbeta
      omega)
  have hsig : 0 ≤ uniqSigma D.toEpsilonLimitSetup.q0 d := by
    unfold uniqSigma
    have := R.hq0.pos
    positivity
  have hpmid : 0 ≤ pmidOf (uniqSigma D.toEpsilonLimitSetup.q0 d) d :=
    pmidOf_nonneg hsig
  have hf0R : (D.toEpsilonLimitSetup.S 1).f0 = D.toEpsilonLimitSetup.f0 :=
    D.toEpsilonLimitSetup.hf0 1 0
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      D.toEpsilonLimitSetup.limitMomentRep 0 t = D.toEpsilonLimitSetup.limitCoeffRep t :=
    fun t ht => D.toEpsilonLimitSetup.limitMomentRep_zero hq (by omega) ht
  have hmemn : ∀ beta : Fin d → ℕ,
      beta ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m) →
      beta ∈ multiIndexLeDeg d n := by
    intro beta hbeta
    simpa only [floor_momentOrderParameters_m] using hbeta
  refine ⟨U, ha, hUf0, ?_, ?_⟩
  · refine {
      hq := ?_
      hq0 := ?_
      hN := R.hN
      hCW := R.hCW
      hgam := R.hgam
      hW := R.hW
      hWconj := R.hWconj
      hbconj := ?_
      hareg := ?_
      hS3 := ?_
      hS3mid := ?_
      hL2 := ?_
      hfin := ?_
      hbound := ?_
      hf0meas := ?_
      hf0fin := ?_
      hf0bound := ?_
      hf0areg := ?_
      hf0L2 := ?_
      htime := ?_ }
    · have hdn : d < 2 * n := by
        have hcast : (d : ℝ) < 2 * (n : ℝ) := by linarith
        exact_mod_cast hcast
      simpa only [floor_momentOrderParameters_m] using hdn
    · exact (q0Admissible_momentOrderParameters P n hn D.toEpsilonLimitSetup.q0).mpr R.hq0
    · intro t ht k eta
      simpa only [ha, Pi.zero_apply, hzero t ht] using
        D.toEpsilonLimitSetup.limitCoeffRep_conj hconj t k eta
    · intro t ht k
      simpa only [ha, floor_momentOrderParameters_m, hzero t ht] using
        D.toEpsilonLimitSetup.contDiff_limitCoeffRep hq ht hbudget k
    · intro t ht k
      simpa only [ha, floor_momentOrderParameters_m, hzero t ht] using
        D.toEpsilonLimitSetup.s3RegX_limitCoeffRep ht hq hbudget R.hq0.pos.le k
    · intro t ht k
      simpa only [ha, floor_momentOrderParameters_m, hzero t ht] using
        D.toEpsilonLimitSetup.s3RegX_limitCoeffRep ht hq hbudget
          (pmidOf_nonneg R.hq0.pos.le) k
    · intro t ht k beta hbeta
      simpa only [ha, sobolevGevreyWeight_zero_zero] using
        (hdec t ht beta (hmemn beta hbeta)).integrable_sobolevFibre_sq hpmid k
    · intro t ht beta hbeta
      simpa only [ha] using
        (hdec t ht beta (hmemn beta hbeta)).weightedCoeffSq_ne_top hpmid
    · intro t ht
      have hxl := xlowNorm_le_of_gevreyDecay (momentOrderParameters P n hn) hpmid
        (fun beta hbeta => hdec t ht beta (hmemn beta hbeta))
      rw [floor_momentOrderParameters_m] at hxl
      simpa only [ha, I, xmidNorm, B, M', limitHorizonClassBound] using
        hxl.trans (le_trans (le_max_right D.toEpsilonLimitSetup.M B) (le_max_left _ I))
    · intro alpha
      simpa only [hUf0, ← hf0R] using R.hf0meas alpha
    · intro alpha hα
      rw [hUf0, hf0]
      exact AD.weightedCoeffSq_polynomial_ne_top hlam
        (pmidOf_nonneg R.hq0.pos.le) (by
          have hb := hmemn alpha hα
          rw [mem_multiIndexLeDeg] at hb ⊢
          omega)
    · simpa only [hUf0, M', I] using (le_max_right (max D.toEpsilonLimitSetup.M B) I)
    · intro k
      rw [hUf0, hf0]
      simpa only [floor_momentOrderParameters_m] using
        AD.contDiff_f0_zero_fibre_of_nat (n + 2) k
    · intro k alpha hα
      rw [hUf0, hf0]
      exact AD.integrable_polynomial_fibre_sq hlam
        (pmidOf_nonneg (by linarith [R.hq0.pos.le]))
        (by
          have hb := hmemn alpha hα
          rw [mem_multiIndexLeDeg] at hb ⊢
          omega) k
    · intro beta hbeta k eta
      simpa only [ha] using D.toEpsilonLimitSetup.continuousOn_limitMomentRep_time
        hq (by
          have hb := hmemn beta hbeta
          rw [mem_multiIndexLeDeg] at hb
          omega) k eta
  · intro t ht beta hbeta k eta
    simpa only [ha] using D.toEpsilonLimitSetup.polynomialEnvelope_limitMomentRep hq
      hsig ht (by rw [mem_multiIndexLeDeg] at hbeta; omega) k eta

end
end Limit
end LandauDamping
