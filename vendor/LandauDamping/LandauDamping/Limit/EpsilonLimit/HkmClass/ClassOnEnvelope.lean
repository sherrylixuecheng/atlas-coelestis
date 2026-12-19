import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOnData
import LandauDamping.Limit.EpsilonLimit.HkmClass.FlatEnvelope

/-!
# Pointwise envelopes for the horizon-indexed uniqueness class

The three landed pointwise-envelope facts of `Limit.UnregClass` — the solution-side Sobolev sup
trace, its equilibrium twin, and the `Limit.HasPolynomialEnvelopeOn` packaging — read at
`Limit.UnregClassOn` instead.  Nothing is re-proved: every hypothesis slot of
`Limit.sobolevWeight_mul_norm_moment_le_xlowNorm_of_le` is a horizon-class field or a
horizon-solution field evaluated at `t ∈ Set.Icc 0 T`, and the untruncated proofs go through
verbatim once that `ht` is threaded.

## Interval and regime

`t ∈ Set.Icc 0 T` wherever a time appears; every retained multi-index `|β| + q ≤ ⌊P.m⌋` with
`d < 2q`; every lattice mode and every velocity frequency.  The envelope constants
`C_sup(d, q, 0, 0, σ_𝒰)·M` and `C_sup(d, q, 0, 0, q₀+1)·M` are bound outside every quantifier over
`t`, `β`, `k`, `η`.

## Source

Transcription of `Limit.UnregClassAtOrder.envBound_moment` / `Limit.UnregClass.atOrder_uniqSigma`
(`HkmClass/PairCancel.lean`), `Limit.UnregClass.envBound_f0_moment`
(`HkmClass/FlatEnvelope.lean`) and `Limit.UnregClass.hasPolynomialEnvelopeOn`
(`HkmClass/ClassOn.lean`) onto the horizon-indexed class.  No source label.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

section Envelope

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U : UnregProfileSolutionOn P W T}

/-- **The uniform pointwise envelope of a horizon-class member's retained moments, at the class's
own enlarged order `σ_𝒰 = 2q₀ + 2d + 3`.**

    ⟨k,η⟩^{σ_𝒰}·‖â_β(t, k, η)‖  ≤  C_sup(d, q, 0, 0, σ_𝒰)·M ,
      |β| + q ≤ ⌊P.m⌋ ,  d < 2q ,  t ∈ [0,T].

Every slot of the Sobolev sup trace is a horizon field read at `ht`: the naming identity is
`Limit.UnregProfileSolutionOn.hvel` (already truncated, so no `isVelocityMomentFamilyOn_of_full`
wrapper), the fibre regularity is `hareg`, the fibre measurability is
`Limit.UnregProfileSolutionOn.measFibre`, and `hL2`/`hfinSigma`/`hboundSigma` are the class's three
order-dependent fields at `σ_𝒰`.

Faithfulness: exact (a horizon-restricted transcription of the landed
`Limit.UnregClassAtOrder.envBound_moment` at `Limit.UnregClass.atOrder_uniqSigma`; no source
label). -/
theorem UnregClassOn.envBound_moment (CU : UnregClassOn P W q0 T M C_W gamma N U)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ (uniqSigma q0 d) * ‖U.a t beta k eta‖
      ≤ Csup d q 0 0 (uniqSigma q0 d) * M := by
  have htrace := sobolevWeight_mul_norm_moment_le_xlowNorm_of_le P (q0 := uniqSigma q0 d) (q := q)
    (N := Nat.floor P.m + 2) hq (U.a t)
    (U.hvel t ht) (CU.hareg t ht) (U.measFibre t ht)
    (fun alpha halpha k' => CU.hL2 t ht k' alpha halpha)
    (fun alpha halpha => CU.hfinSigma t ht alpha halpha) hbeta (by omega) k eta
  rw [sobolevWeight_apply] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_left (CU.hboundSigma t ht)
    (Csup_pos d q hq 0 0 (uniqSigma q0 d)).le)

/-- **The equilibrium datum of a horizon-class member carries the pointwise envelope at order
`q₀ + 1`.**

    ⟨k,η⟩^{q₀+1}·‖f̂⁰_β(k, η)‖  ≤  C_sup(d, q, 0, 0, q₀+1)·M ,   |β| + q ≤ ⌊P.m⌋ ,  d < 2q .

There is no time binder: the equilibrium is a datum, so `hf0vel`/`hf0areg`/`hf0measFibre`/
`hf0L2`/`hf0fin1`/`hf0bound1` are all horizon-free and the untruncated proof transcribes with no
change beyond the class's type.

Faithfulness: exact (a horizon-class transcription of the landed
`Limit.UnregClass.envBound_f0_moment`; no source label). -/
theorem UnregClassOn.envBound_f0_moment (CU : UnregClassOn P W q0 T M C_W gamma N U)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ (q0 + 1) * ‖U.f0 beta k eta‖ ≤ Csup d q 0 0 (q0 + 1) * M := by
  have htrace := sobolevWeight_mul_norm_moment_le_xlowNorm_of_le P (q0 := q0 + 1) (q := q)
    (N := Nat.floor P.m + 2) hq U.f0
    (isVelocityMomentFamilyOn_of_full _ U.hf0vel) CU.hf0areg
    (fun alpha _ => CU.hf0measFibre alpha)
    (fun alpha halpha k' => CU.hf0L2 k' alpha halpha) CU.hf0fin1 hbeta (by omega) k eta
  rw [sobolevWeight_apply] at htrace
  exact htrace.trans
    (mul_le_mul_of_nonneg_left CU.hf0bound1 (Csup_pos d q hq 0 0 (q0 + 1)).le)

/-- **The horizon class supplies `Limit.HasPolynomialEnvelopeOn` on every reduced range
`n + q ≤ ⌊P.m⌋`**, at the order `σ_𝒰` and with the constant `C_sup(d, q, 0, 0, σ_𝒰)·M` bound
outside the `t`, `α`, `k`, `η` quantifiers.

Regime: `t ∈ Set.Icc 0 T`, `|α| ≤ n` with `n + q ≤ ⌊P.m⌋`, `d < 2q`.  No hypothesis `0 ≤ T` is
needed — the envelope is vacuous on an empty horizon.

Faithfulness: exact (a horizon-restricted transcription of the landed
`Limit.UnregClass.hasPolynomialEnvelopeOn`; no source label). -/
theorem UnregClassOn.hasPolynomialEnvelopeOn (CU : UnregClassOn P W q0 T M C_W gamma N U)
    {n q : ℕ} (hq : d < 2 * q) (hbudget : n + q ≤ Nat.floor P.m) :
    HasPolynomialEnvelopeOn U.a T (uniqSigma q0 d)
      (Csup d q 0 0 (uniqSigma q0 d) * M) n := by
  intro t ht alpha halpha k eta
  have hdeg := mem_multiIndexLeDeg.mp halpha
  exact CU.envBound_moment hq (by omega) ht k eta

end Envelope

end

end Limit

end LandauDamping
