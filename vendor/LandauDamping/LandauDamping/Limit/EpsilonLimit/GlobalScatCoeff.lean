import LandauDamping.Limit.EpsilonLimit.GlobalEnergyLimit
import LandauDamping.Limit.EpsilonLimit.GlobalMomentData

/-!
# R11 Part B — the scattering carrier, and its `L²` fields

`Limit.ScatteringData` is **one** coefficient family `f : ℝ → (Fin d → ℕ) → MixedCoeffField d d`
carrying both *pointwise* fields (`hstream`, `hdtTrace`, `hvelAll`, `hreg`, `hpolysumm`,
`hcurrent`) and *`L²`* fields (`hfin`, `hfinB`, `hmeas`, `enerBound`, `enerPointwise`,
`duhamelIncrement`).  The `ε` limit offers two selections from the same `L²` class and **neither
alone will do**:

* `Limit.GlobalEquationFamily.globalMomentRep` is the pointwise limit
  `lim_{ε → 0⁺} a^ε_α(t,k,η)`.  It is what every pointwise field is about — an
  almost-everywhere statement about a trace at one point of the kinetic line is worthless.  But it
  is only *known to be a limit* on the retained range `|α| + q ≤ ⌊m⌋` with `d < 2q`, because the
  Sobolev sup trace that produces it costs `q` velocity moments; above that range it is
  `Filter.limUnder` of a family with no known limit, i.e. junk.
* `Limit.GlobalEquationFamily.globalMoment` is the `L²`-selected moment.  It is defined and
  controlled at **every** retained index `|α| ≤ ⌊m⌋`, which is the range `EnergyBootstrap.enerFun`
  and `LandauDamping.Ener_eps` sum over — a range fixed by `P`, which no structure parameter can
  truncate.  But its pointwise values are meaningless.

`Limit.GlobalEquationFamily.scatCoeff` is the carrier that works: the pointwise limit where the
pointwise limit exists, the `L²` selection above.  The two agree almost everywhere on the overlap
(`Limit.EpsilonLimitSetup.limitMomentRep_ae_eq_limitMoment`), so the hybrid is almost everywhere
`globalMoment` at **every** index — which is what makes every `L²` field free — while being
*pointwise* `globalMomentRep` on the range every pointwise field is asked on.

## Interval and regime

Every `t`; the split index is `|α| + q ≤ ⌊m⌋` with `d < 2q`. At `t < 0` both branches vanish, so
the carrier does.

## Main results

* `Limit.EpsilonLimitSetup.limitMoment_gevrey_weightedCoeffSq_ne_top` and
  `Limit.GlobalEquationFamily.globalMoment_gevrey_weightedCoeffSq_ne_top` — the Gevrey-weighted
  finiteness `Limit.ScatteringData.hfinB` asks, which the landed `hfin` (a *Sobolev* weight) does
  not give.
* `Limit.GlobalEquationFamily.scatCoeff` and its four identification lemmas.
* `Limit.GlobalEquationFamily.scatCoeff_aestronglyMeasurable`,
  `scatCoeff_weightedCoeffSq_ne_top`, `scatCoeff_gevrey_weightedCoeffSq_ne_top` — the bundle's
  `hmeas`, `hfin` and `hfinB`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## Gevrey-weighted finiteness of the `L²`-selected moment -/

/-- **`Limit.ScatteringData.hfinB` at one horizon's `L²`-selected moment.**

`Limit.EpsilonLimitSetup.limitMoment_weightedCoeffSq_ne_top` gives finiteness at the *Sobolev*
weight `sobolevWeight q₀`; `hfinB` asks it at the **Gevrey** weight
`sobolevGevreyWeight (σ+1) λ†(t) s`, which is strictly more and is not derivable from it (the
docstring of `hfinB` says so). It is however free from the same Fatou step that
`Limit.EpsilonLimitSetup.limitMoment_gevreyNormB_le` runs: the limit's weighted `L²` norm is at
most `ENNReal.ofReal M`, which is finite, so the square is not `⊤`.

Interval and regime: every horizon time; the retained range `|α| ≤ ⌊m⌋`.

Faithfulness: exact (an implication between landed statements; no source label). -/
theorem EpsilonLimitSetup.limitMoment_gevrey_weightedCoeffSq_ne_top {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (D.limitMoment t alpha)) ≠ ⊤ := by
  classical
  set WG : MixedWeight d d := sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s with hWG
  have hraw : eLpNorm (fun p : CoeffIndex d d =>
      ((WG p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry (D.limitMoment t alpha) p)
      2 (coeffMeasure d d) ≤ ENNReal.ofReal D.M := by
    refine D.limitMoment_eLpNorm_weighted_le t halpha WG
      (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) _ ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hsq := weightedCoeffSq_eq_eLpNorm_sq
      (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (fun k eta => (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k eta).le)
      ((D.S eps).hmeas t alpha)
    have hpow : eLpNorm (fun p : CoeffIndex d d =>
        ((WG p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry ((D.S eps).a t alpha) p)
        2 (coeffMeasure d d) ^ 2 ≠ ⊤ := by
      rw [← hsq]
      exact ((D.C eps heps).hfin t (Set.mem_Ici.mpr t.2.1) alpha halpha).2
    have hne : eLpNorm (fun p : CoeffIndex d d =>
        ((WG p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry ((D.S eps).a t alpha) p)
        2 (coeffMeasure d d) ≠ ⊤ := by
      intro htop
      apply hpow
      rw [htop]
      norm_num
    refine (ENNReal.le_ofReal_iff_toReal_le hne D.M_nonneg).2 ?_
    rw [← gevreyNormB_eq_eLpNorm_toReal P t _ ((D.S eps).hmeas t alpha)]
    exact Finset.single_le_sum
      (f := fun beta => gevreyNormB P t (mixedCoeffUncurry ((D.S eps).a t beta)))
      (fun beta _ => gevreyNormB_nonneg P t _) halpha |>.trans
      ((D.C eps heps).hener t t.2)
  have hsqlim := weightedCoeffSq_eq_eLpNorm_sq
    (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
    (fun k eta => (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k eta).le)
    (D.limitMoment_aestronglyMeasurable t alpha)
  rw [hsqlim]
  exact ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hraw)

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-- The global retained moment vanishes outside the retained velocity-moment range, because
`Limit.EpsilonLimitSetup.limitMoment` does. -/
theorem globalMoment_of_not_mem (H : GlobalEquationFamily P) (t : ℝ)
    {alpha : Fin d → ℕ} (halpha : alpha ∉ multiIndexLeDeg d (Nat.floor P.m)) :
    H.globalMoment t alpha = fun _ _ => 0 := by
  by_cases ht : 0 ≤ t
  · rw [H.globalMoment_eq_horizon ht (Nat.ceil t + 1) (H.mem_Icc_horizonCeil ht) alpha,
      EpsilonLimitSetup.limitMomentReal_of_mem _ (H.mem_Icc_horizonCeil ht),
      EpsilonLimitSetup.limitMoment, dif_neg halpha]
    rfl
  · exact H.globalMoment_of_neg ht alpha

/-- **`Limit.ScatteringData.hfinB` at the global `L²`-selected moment**, at every index and every
time: inside the retained range it is the horizon statement above, outside it the moment
vanishes, and at negative times so does the whole family. -/
theorem globalMoment_gevrey_weightedCoeffSq_ne_top (H : GlobalEquationFamily P) (t : ℝ)
    (alpha : Fin d → ℕ) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (H.globalMoment t alpha)) ≠ ⊤ := by
  classical
  by_cases halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)
  · by_cases ht : 0 ≤ t
    · rw [H.globalMoment_eq_horizon ht (Nat.ceil t + 1) (H.mem_Icc_horizonCeil ht) alpha,
        EpsilonLimitSetup.limitMomentReal_of_mem _ (H.mem_Icc_horizonCeil ht)]
      exact EpsilonLimitSetup.limitMoment_gevrey_weightedCoeffSq_ne_top
        (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup
        ⟨t, H.mem_Icc_horizonCeil ht⟩ halpha
    · rw [H.globalMoment_of_neg ht, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
      exact ENNReal.zero_ne_top
  · rw [H.globalMoment_of_not_mem t halpha, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top

/-! ## The carrier -/

/-- **The scattering carrier**: the pointwise `ε`-limit on the range where the pointwise limit
exists, the `L²`-selected moment above it.

The split index `q` is the Sobolev sup-trace budget: `Limit.GlobalEquationFamily.globalMomentRep`
is a genuine limit exactly when `|α| + q ≤ ⌊m⌋` with `d < 2q`.  See the module docstring for why
neither branch alone inhabits `Limit.ScatteringData`. -/
def scatCoeff (H : GlobalEquationFamily P) (q : ℕ) (t : ℝ) (alpha : Fin d → ℕ) :
    MixedCoeffField d d :=
  if (∑ i, alpha i) + q ≤ Nat.floor P.m then H.globalMomentRep alpha t
  else H.globalMoment t alpha

theorem scatCoeff_of_le (H : GlobalEquationFamily P) {q : ℕ} {alpha : Fin d → ℕ}
    (halpha : (∑ i, alpha i) + q ≤ Nat.floor P.m) (t : ℝ) :
    H.scatCoeff q t alpha = H.globalMomentRep alpha t := by
  rw [scatCoeff, if_pos halpha]

theorem scatCoeff_of_not_le (H : GlobalEquationFamily P) {q : ℕ} {alpha : Fin d → ℕ}
    (halpha : ¬ (∑ i, alpha i) + q ≤ Nat.floor P.m) (t : ℝ) :
    H.scatCoeff q t alpha = H.globalMoment t alpha := by
  rw [scatCoeff, if_neg halpha]

/-- The carrier's zeroth moment is the global zeroth coefficient, on the retained budget. -/
theorem scatCoeff_zero (H : GlobalEquationFamily P) {q : ℕ} (hq0 : q ≤ Nat.floor P.m) (t : ℝ) :
    H.scatCoeff q t 0 = H.globalCoeff t := by
  rw [H.scatCoeff_of_le (by simpa using hq0) t]
  rfl

/-- At a negative time the carrier vanishes: both branches do. -/
@[simp] theorem scatCoeff_of_neg (H : GlobalEquationFamily P) {q : ℕ} {t : ℝ} (ht : ¬ 0 ≤ t)
    (alpha : Fin d → ℕ) : H.scatCoeff q t alpha = fun _ _ => 0 := by
  classical
  by_cases halpha : (∑ i, alpha i) + q ≤ Nat.floor P.m
  · rw [H.scatCoeff_of_le halpha t, H.globalMomentRep_of_neg alpha ht]
  · rw [H.scatCoeff_of_not_le halpha t, H.globalMoment_of_neg ht]

/-- **The carrier is the `L²`-selected moment, almost everywhere, at every index.**

On the branch where they differ by definition this is
`Limit.EpsilonLimitSetup.limitMomentRep_ae_eq_limitMoment` read at the covering horizon; on the
other branch it is an equality.  Everything the bundle asks of the carrier in `L²` therefore
transfers from the landed `globalMoment` results. -/
theorem scatCoeff_ae_eq_globalMoment (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    {t : ℝ} (ht : 0 ≤ t) (alpha : Fin d → ℕ) :
    mixedCoeffUncurry (H.scatCoeff q t alpha)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (H.globalMoment t alpha) := by
  classical
  by_cases halpha : (∑ i, alpha i) + q ≤ Nat.floor P.m
  · have hmem : alpha ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg]; omega
    set n : ℕ := Nat.ceil t + 1 with hn
    have htn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T :=
      H.mem_Icc_horizonCeil ht
    rw [H.scatCoeff_of_le halpha t, H.globalMomentRep_eq_horizon alpha ht n,
      H.globalMoment_eq_horizon ht n htn alpha,
      EpsilonLimitSetup.limitMomentReal_of_mem _ htn]
    exact (H.horizon n).toEpsilonLimitSetup.limitMomentRep_ae_eq_limitMoment hq ⟨t, htn⟩
      hmem halpha
  · rw [H.scatCoeff_of_not_le halpha t]

/-! ## The three `L²` fields -/

/-- **`Limit.ScatteringData.hmeas` at the carrier.** -/
theorem scatCoeff_aestronglyMeasurable (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (t : ℝ) (alpha : Fin d → ℕ) :
    AEStronglyMeasurable (mixedCoeffUncurry (H.scatCoeff q t alpha)) (coeffMeasure d d) := by
  by_cases ht : 0 ≤ t
  · exact (H.globalMoment_aestronglyMeasurable t alpha).congr
      (H.scatCoeff_ae_eq_globalMoment hq ht alpha).symm
  · rw [H.scatCoeff_of_neg ht alpha, mixedCoeffUncurry_zero_fun]
    exact aestronglyMeasurable_const

/-- **`Limit.ScatteringData.hfin` at the carrier** — finiteness at the bare Sobolev weight of
order `0`, obtained from the carrier's own order `q₀` by monotonicity. -/
theorem scatCoeff_weightedCoeffSq_ne_top (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : 0 ≤ (H.horizon 0).toEpsilonLimitSetup.q0) (t : ℝ) (alpha : Fin d → ℕ) :
    weightedCoeffSq (sobolevWeight (0 : ℝ))
      (mixedCoeffUncurry (H.scatCoeff q t alpha)) ≠ ⊤ := by
  classical
  by_cases ht : 0 ≤ t
  · rw [weightedCoeffSq_congr_ae _ (H.scatCoeff_ae_eq_globalMoment hq ht alpha)]
    by_cases halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)
    · exact weightedCoeffSq_ne_top_of_exponent_le hq0 _
        (H.globalMoment_weightedCoeffSq_ne_top t halpha 0)
    · rw [H.globalMoment_of_not_mem t halpha, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
      exact ENNReal.zero_ne_top
  · rw [H.scatCoeff_of_neg ht alpha, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top

/-- **`Limit.ScatteringData.hfinB` at the carrier** — finiteness at the Gevrey weight. -/
theorem scatCoeff_gevrey_weightedCoeffSq_ne_top (H : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (t : ℝ) (alpha : Fin d → ℕ) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (H.scatCoeff q t alpha)) ≠ ⊤ := by
  by_cases ht : 0 ≤ t
  · rw [weightedCoeffSq_congr_ae _ (H.scatCoeff_ae_eq_globalMoment hq ht alpha)]
    exact H.globalMoment_gevrey_weightedCoeffSq_ne_top t alpha
  · rw [H.scatCoeff_of_neg ht alpha, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top

end GlobalEquationFamily

end

end Limit

end LandauDamping
