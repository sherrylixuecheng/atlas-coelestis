import LandauDamping.Limit.EpsilonLimit.GlobalStream
import LandauDamping.Limit.EpsilonLimit.Bounds
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentL2

/-!
# R11 Part B — the `L²` half of the global carrier's scattering data

`Limit/EpsilonLimit/GlobalStream.lean` supplies the **pointwise** half of
`Limit.ScatteringData` at the global carrier — `hstream` and `hstreamMeas`, which live at the
*pointwise* limit `Limit.EpsilonLimitSetup.limitMomentRep` because they read the coefficient at
one point `(k, tk)` of the kinetic line, where an almost-everywhere statement is worthless.

This file supplies the **`L²`** half at the same family, and the whole content is one bridge.

## The seam, and the one lemma that closes it

The `ε` limit exists in this repository in two selections from the same `L²` class:

* `Limit.EpsilonLimitSetup.limitMomentRep β t` — the **pointwise** limit
  `lim_{ε→0⁺} a^ε_β(t,k,η)`, total and proof-free, which is what every pointwise statement
  (`hstream`, `hdtTrace`, `hvelAll`, `hpolysumm`) is about;
* `Limit.EpsilonLimitSetup.limitMomentReal t β` — the **carrier-point** representative, which is
  what every `L²` statement already landed at (`Limit.EpsilonLimitSetup.limit_enerFun_le_card_mul`,
  `limit_Ener_le_card_mul`, `limitMoment_weightedCoeffSq_ne_top`,
  `limitMoment_aestronglyMeasurable`).

A `Limit.ScatteringData` is one family, so one of the two has to carry both halves.
`Limit.EpsilonLimitSetup.limitMomentRep_ae_eq_limitMoment` below identifies them almost
everywhere on the **retained** range `|β| + q ≤ ⌊P.m⌋`, and every `L²` quantity in the bundle is
almost-everywhere insensitive, so the pointwise family inherits all of them. At `β = 0` this is
the landed `Limit.EpsilonLimitSetup.limitZeroMoment_ae_eq_limitMoment`, and the proof here is
that proof with `Limit.EpsilonLimitSetup.regMoment_tendsto_limitMomentRep` in place of
`regZeroMoment_tendsto`.

**The range restriction is not cosmetic.** The pointwise limit is only known to exist at
`|β| + q ≤ ⌊P.m⌋` with `d < 2q`, because the Sobolev sup trace that produces it costs `q > d/2`
velocity moments. That budget is exactly the one `MATH-R6-scatteringdata-unconstructed` and the
R11 blueprint's GATE S-i record.

## Interval and regime

Every `d`; the closed horizon `t ∈ [0,T]` of the given `Limit.EpsilonLimitSetup`; the retained
range `|β| + q ≤ ⌊P.m⌋` with `d < 2q`. No `ε` survives.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:P15-limit-bounds`, read at the
pointwise representative rather than the carrier point.

## Main declarations

* `Limit.EpsilonLimitSetup.limitMomentRep_ae_eq_limitMoment`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- **The pointwise `β`-th moment representative and the carrier point represent the same `L²`
class**, on the retained range.

This is `Limit.EpsilonLimitSetup.limitZeroMoment_ae_eq_limitMoment` at a general retained
multi-index: the same `L²`-convergence-plus-subsequence argument, with the pointwise convergence
supplied by `Limit.EpsilonLimitSetup.regMoment_tendsto_limitMomentRep` rather than by
`regZeroMoment_tendsto`.

It is the bridge that lets the pointwise family `limitMomentRep` — the one the global carrier's
trace statements are about — inherit every already-landed `L²` bound, all of which are stated at
`limitMoment`/`limitMomentReal` and all of which are almost-everywhere insensitive.

Interval and regime: the closed horizon; the retained range `|β| + q ≤ ⌊P.m⌋`, `d < 2q`.

Faithfulness: exact (a representative identification; no source label). -/
theorem EpsilonLimitSetup.limitMomentRep_ae_eq_limitMoment {P : LDParameters d}
    (D : EpsilonLimitSetup P) {q : ℕ} (hq : d < 2 * q) (t : Set.Icc (0 : ℝ) D.T)
    {beta : Fin d → ℕ} (hmem : beta ∈ multiIndexLeDeg d (Nat.floor P.m))
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) :
    mixedCoeffUncurry (D.limitMomentRep beta t)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (D.limitMoment t beta) := by
  classical
  let alpha : RetainedIndex P := ⟨beta, hmem⟩
  have hLp := D.regMomentLp_tendsto t alpha.property
  have hm := tendstoInMeasure_of_tendsto_Lp hLp
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae'
  have hnpos : ∀ᶠ n : ℕ in atTop, 0 < ns n := hns.eventually self_mem_nhdsWithin
  have hcoe : ∀ n : ℕ, 0 < ns n →
      ((regXlowPoint P D.S D.C t t.property (ns n)) alpha : CoeffIndex d d → ℂ)
        =ᵐ[coeffMeasure d d]
          mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S (ns n)).a t beta)) := by
    intro n hn
    rw [regXlowPoint_of_pos P D.S D.C t t.property hn]
    exact (memLp_two_sobolevMulCoeff D.q0 ((D.S (ns n)).hmeas t beta)
      ((D.C (ns n) hn).hfinXlow t.property alpha.property)).coeFn_toLp
  have hcoe' : ∀ᵐ p ∂coeffMeasure d d, ∀ n, 0 < ns n →
      ((regXlowPoint P D.S D.C t t.property (ns n)) alpha : CoeffIndex d d → ℂ) p =
        mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S (ns n)).a t beta)) p :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun hn => hcoe n hn
  filter_upwards [hae, hcoe'] with p hp hcp
  have hraw := (D.regMoment_tendsto_limitMomentRep hq t.property hbeta p.1 p.2).comp hns
  have hweighted : Tendsto
      (fun n => mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S (ns n)).a t beta)) p)
      atTop
      (𝓝 (mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitMomentRep beta t)) p)) := by
    simpa [sobolevMulCoeff, mixedCoeffUncurry] using
      (tendsto_const_nhds.mul hraw)
  have hseq : Tendsto
      (fun n => ((regXlowPoint P D.S D.C t t.property (ns n)) alpha :
        CoeffIndex d d → ℂ) p) atTop
      (𝓝 (mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitMomentRep beta t)) p)) :=
    hweighted.congr' (hnpos.mono fun n hn => (hcp n hn).symm)
  have htarget :
      ((D.limitCurve t) alpha : CoeffIndex d d → ℂ) p =
        mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitMoment t beta)) p := by
    rw [D.limitMoment_of_mem t alpha.property]
    exact congrFun (sobolevMulCoeff_xlowCoeffRep P D.q0 (D.limitCurve t) alpha) p |>.symm
  have heq := tendsto_nhds_unique hseq hp
  rw [htarget] at heq
  change ((sobolevWeight D.q0 p.1 p.2 : ℝ) : ℂ) * D.limitMomentRep beta t p.1 p.2 =
    ((sobolevWeight D.q0 p.1 p.2 : ℝ) : ℂ) * D.limitMoment t beta p.1 p.2 at heq
  exact mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (sobolevWeight_pos D.q0 p.1 p.2))) heq

end

end Limit

end LandauDamping
