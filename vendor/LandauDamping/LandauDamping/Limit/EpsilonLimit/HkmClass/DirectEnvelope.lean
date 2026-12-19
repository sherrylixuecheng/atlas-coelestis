import LandauDamping.Limit.EpsilonLimit.HkmClass.GevreyDomination
import LandauDamping.Limit.EpsilonLimit.HkmClass.SolutionOnLimit

/-!
# Direct polynomial envelopes of retained limiting moments

The pointwise representative already carries a uniform Gevrey bound. Converting that bound to a
polynomial envelope spends no additional velocity moments. Reconstructing an L2 class and then
applying Sobolev embedding a second time is unnecessary for this membership fact.

This file only constructs single-solution size data. Gevrey is used here on the membership side;
no uniqueness estimate is changed. Source implementation, Lean validation pending.
-/

namespace LandauDamping
namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-- A horizon-uniform positive polynomial-envelope constant. The harmless one allows zero
initial amplitude without introducing a positivity assumption on the datum. -/
def limitPolynomialEnvelopeConst (P : LDParameters d) (q : ℕ) (M T sigma : ℝ) : ℝ :=
  1 + gevreyMomentSupConst d P q 0 M * gevreyTailConst (lam P T) P.s sigma

/-- The direct-envelope constant is positive, including at zero amplitude. -/
theorem limitPolynomialEnvelopeConst_pos (P : LDParameters d) {q : ℕ} (hq : d < 2 * q)
    {M T sigma : ℝ} (hM : 0 ≤ M) (hsigma : 0 ≤ sigma) :
    0 < limitPolynomialEnvelopeConst P q M T sigma := by
  have hA := gevreyMomentSupConst_nonneg d P hq 0 hM
  have hs : 0 < P.s := by have := P.hs_lo; linarith
  have hK := (gevreyTailConst_pos (lam_pos P T) hs hsigma).le
  dsimp [limitPolynomialEnvelopeConst]
  positivity

/-- Every retained moment has a polynomial envelope directly, with only the original trace
budget `|beta|+q<=floor P.m`. The constant is independent of time, mode, frequency, and beta. -/
theorem EpsilonLimitSetup.polynomialEnvelope_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) {sigma : ℝ} (hsigma : 0 ≤ sigma)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ sigma * ‖D.limitMomentRep beta t k eta‖
      ≤ limitPolynomialEnvelopeConst P q D.M D.T sigma := by
  have hA := gevreyMomentSupConst_nonneg d P hq 0 D.M_nonneg
  have hs : 0 < P.s := by have := P.hs_lo; linarith
  have htail : mixedBracket k eta ^ sigma *
      Real.exp (-(lam P D.T * mixedBracket k eta ^ P.s))
        ≤ gevreyTailConst (lam P D.T) P.s sigma :=
    Analysis.rpow_mul_exp_neg_rpow_le hsigma (lam_pos P D.T) hs
      (mixedBracket_nonneg k eta)
  have hbase := D.norm_limitMomentRep_gevrey_le_horizon ht hq hbeta k eta
  have hw : 0 ≤ mixedBracket k eta ^ sigma :=
    Real.rpow_nonneg (mixedBracket_nonneg k eta) sigma
  calc
    mixedBracket k eta ^ sigma * ‖D.limitMomentRep beta t k eta‖
        ≤ mixedBracket k eta ^ sigma * (gevreyMomentSupConst d P q 0 D.M *
            Real.exp (-(lam P D.T * mixedBracket k eta ^ P.s))) :=
      mul_le_mul_of_nonneg_left hbase hw
    _ = gevreyMomentSupConst d P q 0 D.M * (mixedBracket k eta ^ sigma *
          Real.exp (-(lam P D.T * mixedBracket k eta ^ P.s))) := by ring
    _ ≤ gevreyMomentSupConst d P q 0 D.M * gevreyTailConst (lam P D.T) P.s sigma :=
      mul_le_mul_of_nonneg_left htail hA
    _ ≤ limitPolynomialEnvelopeConst P q D.M D.T sigma := by
      dsimp [limitPolynomialEnvelopeConst]
      linarith

/-- The public moment budget covers both zeroth-fibre regularity and direct envelopes at the
minimal uniqueness moment order in every dimension. This is arithmetic, not a new hypothesis
on the public theorem. -/
theorem momentTraceOrder_double_add_two_le {mm : ℕ} (hmm : d + 4 ≤ mm) :
    momentTraceOrder d + 2 + momentTraceOrder d ≤ mm := by
  rw [momentTraceOrder]
  omega

/-- At the minimal uniqueness order, the limit has the regularity and polynomial-envelope
data simultaneously with one trace cost. This does not package the unproved horizon class:
equilibrium data, energy continuity, and the consumer refactor remain separate obligations. -/
theorem EpsilonLimitSetup.regularity_and_envelope_at_traceOrder {P : LDParameters d}
    (D : EpsilonLimitSetup P) (hm : d + 4 ≤ Nat.floor P.m)
    {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    ∀ t ∈ Set.Icc (0 : ℝ) D.T,
      (∀ k : LatticeVec d,
        ContDiff ℝ ((momentTraceOrder d + 2 : ℕ) : WithTop ℕ∞)
          (fun z : X d => D.limitCoeffRep t k (xToEuclidean z))) ∧
      (∀ beta ∈ multiIndexLeDeg d (momentTraceOrder d), ∀ (k : LatticeVec d)
          (eta : EuclideanSpace ℝ (Fin d)),
        mixedBracket k eta ^ sigma * ‖D.limitMomentRep beta t k eta‖
          ≤ limitPolynomialEnvelopeConst P (momentTraceOrder d) D.M D.T sigma) := by
  have hq := lt_two_mul_momentTraceOrder d
  have hb := momentTraceOrder_double_add_two_le hm
  intro t ht
  constructor
  · intro k
    exact D.contDiff_limitCoeffRep hq ht hb k
  · intro beta hbeta k eta
    have hdeg := mem_multiIndexLeDeg.mp hbeta
    exact D.polynomialEnvelope_limitMomentRep hq hsigma ht (by omega) k eta

end
end Limit
end LandauDamping
