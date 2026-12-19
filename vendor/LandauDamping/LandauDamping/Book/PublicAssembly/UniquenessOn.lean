import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitMembership
import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOnEnvelope

/-!
# Public same-data uniqueness bridge, against a horizon-indexed competitor

`Limit.EpsilonLimitEquationSetup.unique_against_unregClass` compares the `ε`-limit solution with a
member of the *untruncated* class `Limit.UnregClass`, and opens by restricting that member to the
horizon and to the tested moment range.  A physical competitor is not produced in that untruncated
shape: what R10's construction builds is a `Limit.UnregProfileSolutionOn` on `[0,T]` together with
a `Limit.UnregClassOn`.  This module states the same bridge directly against that data, so the
restriction step is the caller's rather than a hypothesis the caller cannot meet.

**Which bundle the competitor's class is asserted at, and why there are three statements.**  The
pointwise envelopes `Limit.UnregClassOn.hasPolynomialEnvelopeOn` and
`Limit.UnregClassOn.envBound_f0_moment` each cost `n + q ≤ ⌊P.m⌋` velocity moments, since the
Sobolev sup trace spends `q > d/2` of them — and at the reduced bundle `⌊_.m⌋ = n`, so that budget
reads `q ≤ 0` and is false.  A class asserted at `Limit.momentOrderParameters P n hn` therefore
cannot produce them.

So the **core** statement takes both envelopes as hypotheses
(`unique_against_unregClassOn_of_envelopes`), and two wrappers cover the two ways a caller meets
them: `unique_against_unregClassOn` from a class at the full bundle `P`, and
`unique_against_unregClassOn_reduced` from a class at an intermediate bundle
`Limit.momentOrderParameters P Q hQ` with `n + q ≤ Q`.  The second is the form a **physical**
competitor meets: the retained moment range its velocity-weight budget supports is a function of
`d` alone, while `⌊P.m⌋` is a free parameter of the public theorem.

## Interval and regime

`t ∈ Set.Icc 0 T` with `0 ≤ T`, moment range `|α| ≤ n` with `d/2 < n` and `n + 2 + q ≤ ⌊P.m⌋`,
`d < 2q`; the wrappers add `n ≤ ⌊P.m⌋` respectively `n + q ≤ Q` with `d/2 < Q`.  Equality of
coefficients is `coeffMeasure`-a.e., not pointwise.

Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
noncomputable section
variable {d : ℕ}

/-- **The uniqueness bridge's core, with both pointwise envelopes supplied by the caller.**

`Limit.unregOn_uniqueness_of_envelopes` needs two things the competitor's class does *not*
supply at the reduced bundle `Limit.momentOrderParameters P n hn`: the solution-side polynomial
envelope at the order `σ_𝒰` and the equilibrium-side envelope at `q₀ + 1`.  Both are obtained
from a class through `Limit.sobolevWeight_mul_norm_moment_le_xlowNorm_of_le`, whose Sobolev sup
trace spends `q > d/2` velocity moments, so they cost `n + q ≤ ⌊P.m⌋` — and at the reduced
bundle `⌊_.m⌋ = n`, where that budget reads `q ≤ 0` and is false.

Taking the two envelopes as hypotheses is therefore not a convenience: it is the only shape in
which the bridge can be stated at the reduced bundle at all.  The two wrappers below are the two
ways a caller meets them — from a class at the full bundle `P`, or from a class at any
intermediate bundle with enough retained moments.

`Sv` and `Fv` are bound **outside** every quantifier over `t`, `α`, `k`, `η`
(`AGENTS.md`: constants uniform-by-type).

## Interval and regime

`t ∈ Set.Icc 0 T` with `0 ≤ T`, moment range `|α| ≤ n` with `d/2 < n` and `n + 2 + q ≤ ⌊P.m⌋`,
`d < 2q`.  Equality of coefficients is `coeffMeasure`-a.e., not pointwise.

Faithfulness: weaker: the horizon- and moment-range-truncated form of the landed same-data
uniqueness bridge, with both pointwise envelopes as hypotheses, and it inherits the open
residuals of `MATH-P15a-uniqueness-assembly`. -/
theorem EpsilonLimitEquationSetup.unique_against_unregClassOn_of_envelopes
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P) {q0 T M C_W gamma Sv Fv : ℝ}
    {N n q : ℕ} {W : LatticeVec d → ℂ} (hn : (d : ℝ) / 2 < (n : ℝ))
    (V : UnregProfileSolutionOn (momentOrderParameters P n hn) W T)
    (CV : UnregClassOn (momentOrderParameters P n hn) W q0 T M C_W gamma N V)
    (hVenv : HasPolynomialEnvelopeOn V.a T (uniqSigma q0 d) Sv n)
    (hFv : 0 ≤ Fv)
    (hf0env : ∀ alpha ∈ multiIndexLeDeg d n, ∀ (k : LatticeVec d)
        (eta : EuclideanSpace ℝ (Fin d)),
      mixedBracket k eta ^ (q0 + 1) * ‖V.f0 alpha k eta‖ ≤ Fv)
    (hW : D.toEpsilonLimitSetup.W = W) (hT : D.toEpsilonLimitSetup.T = T)
    (hf0 : D.toEpsilonLimitSetup.f0 = V.f0)
    (hq : d < 2 * q) (hbudget : n + 2 + q ≤ Nat.floor P.m) (hT0 : 0 ≤ T)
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
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    (h0 : ∀ alpha ∈ multiIndexLeDeg d n,
      D.toEpsilonLimitSetup.limitMomentRep alpha 0 = V.a 0 alpha) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d n,
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentRep alpha t)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (V.a t alpha) := by
  subst hW
  subst hT
  obtain ⟨U, ha, hUf0, CU, hUenv⟩ := D.exists_unregClassOn_limit hq hn hbudget V CV hf0
    hconj hf0bd hf0line
  let B := limitHorizonClassBound P q0 n q D.toEpsilonLimitSetup
  let C' := CV.monoSize (show M ≤ max M B from le_max_left _ _)
  let Slim := limitPolynomialEnvelopeConst P q D.toEpsilonLimitSetup.M
    D.toEpsilonLimitSetup.T (uniqSigma q0 d)
  let S := max Slim Sv
  have hUenv' : HasPolynomialEnvelopeOn U.a D.toEpsilonLimitSetup.T
      (uniqSigma q0 d) S n := hUenv.mono (le_max_left _ _)
  have hVenv' : HasPolynomialEnvelopeOn V.a D.toEpsilonLimitSetup.T
      (uniqSigma q0 d) S n := hVenv.mono (le_max_right _ _)
  have hS : 0 ≤ S := le_trans (limitPolynomialEnvelopeConst_pos P hq
    D.toEpsilonLimitSetup.M_nonneg (by
      unfold uniqSigma
      have := CV.hq0.pos
      positivity)).le (le_max_left _ _)
  -- the reduced parameter's retained range is `n` only propositionally, so each hypothesis
  -- has to be transported across `Nat.floor_natCast`
  have hfm : Nat.floor (momentOrderParameters P n hn).m = n :=
    floor_momentOrderParameters_m P n hn
  have hUenvF : HasPolynomialEnvelopeOn U.a D.toEpsilonLimitSetup.T
      (uniqSigma q0 d) S (Nat.floor (momentOrderParameters P n hn).m) := by
    rw [hfm]; exact hUenv'
  have hVenvF : HasPolynomialEnvelopeOn V.a D.toEpsilonLimitSetup.T
      (uniqSigma q0 d) S (Nat.floor (momentOrderParameters P n hn).m) := by
    rw [hfm]; exact hVenv'
  have hf0envF : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m),
      ∀ k eta, mixedBracket k eta ^ (q0 + 1) * ‖U.f0 alpha k eta‖ ≤ Fv := by
    rw [hfm, hUf0, hf0]; exact hf0env
  have hzF : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m),
      U.a 0 alpha = V.a 0 alpha := by
    rw [hfm]
    intro alpha halpha
    simpa only [ha] using h0 alpha halpha
  have H := unregOn_uniqueness_of_envelopes (momentOrderParameters P n hn)
    U V CU C' hT0 (by rw [hUf0]; exact hf0) hS hFv hUenvF hVenvF hf0envF hzF
  simpa only [ha, floor_momentOrderParameters_m] using H

/-- **Same-data uniqueness of the `ε` limit against a horizon-indexed class competitor.**

Equality of the retained moment coefficients at `t = 0` is the antecedent; `coeffMeasure`-a.e.
equality at every `t ∈ [0,T]` and every `|α| ≤ n` is the conclusion.  No competitor Gevrey
hypothesis is present.

This is `Limit.EpsilonLimitEquationSetup.unique_against_unregClass` with its opening
`restrictOn`/`reduceMoments` step removed from the proof and pushed into the statement: the
competitor is a `Limit.UnregProfileSolutionOn` on `[0,T]` carrying a `Limit.UnregClassOn` at the
full bundle `P`, and the reduction to `Limit.momentOrderParameters P n hn` happens inside.  The
landed untruncated theorem is untouched and can be re-derived from this one.

Faithfulness: weaker: the horizon- and moment-range-truncated form of the landed same-data
uniqueness bridge, asserted for a `Limit.UnregProfileSolutionOn`/`Limit.UnregClassOn` competitor on
`Set.Icc 0 T` at `|α| ≤ n` rather than for an untruncated `Limit.UnregProfileSolution`, and it
inherits the open residuals of `MATH-P15a-uniqueness-assembly`. -/
theorem EpsilonLimitEquationSetup.unique_against_unregClassOn {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q0 T M C_W gamma : ℝ} {N n q : ℕ}
    {W : LatticeVec d → ℂ} (hn : (d : ℝ) / 2 < (n : ℝ))
    (V : UnregProfileSolutionOn P W T)
    (CV : UnregClassOn P W q0 T M C_W gamma N V)
    (hW : D.toEpsilonLimitSetup.W = W) (hT : D.toEpsilonLimitSetup.T = T)
    (hf0 : D.toEpsilonLimitSetup.f0 = V.f0)
    (hq : d < 2 * q) (hnP : n ≤ Nat.floor P.m) (hbudget : n + 2 + q ≤ Nat.floor P.m)
    (hT0 : 0 ≤ T)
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
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    (h0 : ∀ alpha ∈ multiIndexLeDeg d n,
      D.toEpsilonLimitSetup.limitMomentRep alpha 0 = V.a 0 alpha) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d n,
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentRep alpha t)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (V.a t alpha) := by
  have hM : 0 ≤ M := CV.M_nonneg hT0
  have hFv : 0 ≤ Csup d q 0 0 (q0 + 1) * M :=
    mul_nonneg (Csup_pos d q hq 0 0 (q0 + 1)).le hM
  exact D.unique_against_unregClassOn_of_envelopes hn (V.reduceMoments n hn hnP)
    (CV.reduceMoments n hn hnP) (CV.hasPolynomialEnvelopeOn hq (by omega)) hFv
    (fun alpha halpha k eta => CV.envBound_f0_moment hq (by
      rw [mem_multiIndexLeDeg] at halpha
      omega) k eta)
    hW hT hf0 hq hbudget hT0 hconj hf0bd hf0line h0

/-- **The same bridge against a competitor built at an intermediate moment bundle.**

This is the wrapper an *inhabitant* of the class meets.  A physical competitor's coefficient
family can only be built up to the moment order its velocity-weight budget supports, which is a
function of `d` alone; it is not built at `⌊P.m⌋`, whose size is a free parameter of the public
theorem.  So the class is asserted at `Limit.momentOrderParameters P Q hQ` for a retained range
`Q` large enough to pay the Sobolev sup trace (`n + q ≤ Q`), and the reduction to
`Limit.momentOrderParameters P n hn` happens here.

The reduction composes on the nose: `momentOrderParameters` only overwrites the `m` field, so
`momentOrderParameters (momentOrderParameters P Q hQ) n hn` *is*
`momentOrderParameters P n hn`.

## Interval and regime

`t ∈ Set.Icc 0 T` with `0 ≤ T`; `d/2 < n`, `d/2 < Q`, `n + q ≤ Q`, `d < 2q`, and the limit
side's own budget `n + 2 + q ≤ ⌊P.m⌋`.  Equality of coefficients is `coeffMeasure`-a.e.

Faithfulness: weaker: as `Limit.EpsilonLimitEquationSetup.unique_against_unregClassOn_of_envelopes`,
of which this is an instance; it inherits the open residuals of
`MATH-P15a-uniqueness-assembly`. -/
theorem EpsilonLimitEquationSetup.unique_against_unregClassOn_reduced {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q0 T M C_W gamma : ℝ} {N n q Q : ℕ}
    {W : LatticeVec d → ℂ} (hn : (d : ℝ) / 2 < (n : ℝ)) (hQ : (d : ℝ) / 2 < (Q : ℝ))
    (V : UnregProfileSolutionOn (momentOrderParameters P Q hQ) W T)
    (CV : UnregClassOn (momentOrderParameters P Q hQ) W q0 T M C_W gamma N V)
    (hW : D.toEpsilonLimitSetup.W = W) (hT : D.toEpsilonLimitSetup.T = T)
    (hf0 : D.toEpsilonLimitSetup.f0 = V.f0)
    (hq : d < 2 * q) (hnq : n + q ≤ Q) (hbudget : n + 2 + q ≤ Nat.floor P.m)
    (hT0 : 0 ≤ T)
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
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    (h0 : ∀ alpha ∈ multiIndexLeDeg d n,
      D.toEpsilonLimitSetup.limitMomentRep alpha 0 = V.a 0 alpha) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d n,
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentRep alpha t)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (V.a t alpha) := by
  have hfmQ : Nat.floor (momentOrderParameters P Q hQ).m = Q :=
    floor_momentOrderParameters_m P Q hQ
  have hnQ : n ≤ Nat.floor (momentOrderParameters P Q hQ).m := by rw [hfmQ]; omega
  have hM : 0 ≤ M := CV.M_nonneg hT0
  have hFv : 0 ≤ Csup d q 0 0 (q0 + 1) * M :=
    mul_nonneg (Csup_pos d q hq 0 0 (q0 + 1)).le hM
  exact D.unique_against_unregClassOn_of_envelopes hn (V.reduceMoments n hn hnQ)
    (CV.reduceMoments n hn hnQ)
    (CV.hasPolynomialEnvelopeOn hq (by rw [hfmQ]; omega)) hFv
    (fun alpha halpha k eta => CV.envBound_f0_moment hq (by
      rw [hfmQ]
      rw [mem_multiIndexLeDeg] at halpha
      omega) k eta)
    hW hT hf0 hq hbudget hT0 hconj hf0bd hf0line h0

end
end Limit
end LandauDamping
