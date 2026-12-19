import LandauDamping.Limit.WeightedScattering.Carrier
import LandauDamping.Gevrey.BootstrapContinuity.Modulus

/-!
# R6 Stage 1 — inheriting a weighted bound through an `L²` limit

The scattering clause of `cleanLD.tex` `thm:MV` (`:142-153`) produces its limit profile as an `L²`
limit of the time slices `u(t)`, and then asserts that the *Gevrey-weighted* bound enjoyed by every
slice is enjoyed by the limit as well. Nothing in `L²` convergence transports a weighted bound
directly — the weight `e^{λ⟨k,η⟩^s}` is unbounded, so the functional
`𝓜(W, ·) = ∑_k ∫ W(k,η)²|a(k,η)|² dη` is **not** `L²`-continuous. It is, however, `L²`-lower
semicontinuous, and that is exactly what the source's inheritance step uses.

This module supplies the two forms of that fact.

## What is actually proved

`weightedCoeffSq_le_of_tendsto_eLpNorm` is Fatou's lemma along an a.e.-convergent subsequence:
`L²`-convergence gives convergence in measure (`tendstoInMeasure_of_tendsto_eLpNorm`), convergence
in measure gives an a.e.-convergent subsequence (`TendstoInMeasure.exists_seq_tendsto_ae`), and
`lintegral_liminf_le'` then dominates the limit's functional by the `liminf` of the subsequence's,
which is `≤ C` termwise. The route through a subsequence is not a weakening: the conclusion
`𝓜(W, glim) ≤ C` mentions no subsequence.

`gevreyNormBAt_le_of_tendsto_eLpNorm` is the project-level corollary at the carrier the packet
actually uses, `gevreyNormBAt P lamHi = √(𝓜(W_{σ+1,λ_hi,s}, ·)).toReal`. Because that carrier is
`toReal`-valued and `ENNReal.toReal ⊤ = 0`, a bound `gevreyNormBAt ≤ M` on the *approximants* says
nothing without a finiteness guard, so `hfin` is a genuine hypothesis on the approximating
sequence — not on the limit, whose finiteness is a *conclusion* (the first conjunct). The
`ℝ≥0∞` conjunct is returned alongside the real one for exactly that reason: consumers need
`weightedCoeffSq … glim ≠ ⊤` downstream and it is not recoverable from the real bound alone.

## Interval and regime

Nothing here constrains `λ`, `s`, `σ` or the dimension: both statements are for an arbitrary
mixed weight (resp. an arbitrary `LDParameters` and an arbitrary radius `lamHi`), on the full
coefficient measure `coeffMeasure d d`, with no positivity or growth hypothesis on the weight
beyond per-`k` measurability. The one regime hypothesis is `0 ≤ M` in Theorem 2, which is what
makes `√(M²) = M`.

## Promotion note

**`weightedCoeffSq_le_of_tendsto_eLpNorm` is general-purpose infrastructure and belongs in
`AnalysisBase`**, next to its two inputs in `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/`
(`CoeffSq.lean` supplies `weightedCoeffSq_eq_lintegral`, and `FrequencySplit.lean` the
a.e.-measurability idiom reused verbatim below). It mentions no Landau-damping object: only
`MixedWeight`, `coeffMeasure` and `eLpNorm`. It is landed here only because this packet needed
it before the sibling repo could take a promotion, and it is flagged for promotion in that
batch. The second theorem is genuinely project-level — it names `LDParameters` and
`gevreyNormBAt` — and stays.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), scattering clause; `_formalization/r6_scoping.md` staged
sketch step 3.

## Main theorems

* `Limit.weightedCoeffSq_le_of_tendsto_eLpNorm` — `L²`-lower semicontinuity of `𝓜(W, ·)`
  (promote to `AnalysisBase`).
* `Limit.gevreyNormBAt_le_of_tendsto_eLpNorm` — the same at the `gevreyNormBAt` carrier, with the
  `ℝ≥0∞` finiteness conclusion returned alongside.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier MeasureTheory MultiIndex

open scoped ENNReal

variable {d : ℕ}

/-! ## `L²`-lower semicontinuity of the weighted coefficient square -/

/-- **The weighted coefficient square is lower semicontinuous along `L²` convergence.**

If `g n → glim` in `L²(coeffMeasure d d)` and `𝓜(W, g n) ≤ C` for every `n`, then
`𝓜(W, glim) ≤ C`.

No regime restriction: `W` is an arbitrary mixed weight with per-`k` measurable slices, `C` is an
arbitrary element of `ℝ≥0∞` (the bound is allowed to be `⊤`, in which case the statement is
vacuous but true), and there is no hypothesis of finiteness on either side — the `ℝ≥0∞` scale is
what makes the statement guard-free, unlike its `toReal` corollary below.

**Promotion note.** General-purpose; belongs in `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/`.
See the module docstring. -/
theorem weightedCoeffSq_le_of_tendsto_eLpNorm {W : MixedWeight d d}
    (hW : ∀ k, Measurable (W k))
    {g : ℕ → CoeffIndex d d → ℂ} {glim : CoeffIndex d d → ℂ} {C : ℝ≥0∞}
    (hg : ∀ n, AEStronglyMeasurable (g n) (coeffMeasure d d))
    (hglim : AEStronglyMeasurable glim (coeffMeasure d d))
    (hconv : Filter.Tendsto (fun n => eLpNorm (g n - glim) 2 (coeffMeasure d d))
      Filter.atTop (nhds 0))
    (hbd : ∀ n, weightedCoeffSq W (g n) ≤ C) :
    weightedCoeffSq W glim ≤ C := by
  -- `L²` convergence ⟹ convergence in measure ⟹ an a.e.-convergent subsequence.
  have hmeas : TendstoInMeasure (coeffMeasure d d) g Filter.atTop glim :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞))
      (by simp) hconv
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae
  -- The integrands of the subsequence, and their a.e.-measurability.
  have hm : ∀ i : ℕ, AEMeasurable
      (fun p : CoeffIndex d d => ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖g (ns i) p‖ₑ ^ 2)
      (coeffMeasure d d) := fun i =>
    ((((measurable_weight_uncurry hW).ennreal_ofReal).pow_const 2).aemeasurable).mul
      ((hg (ns i)).enorm.pow_const 2)
  -- A.e. the limit's integrand is the `liminf` of the subsequence's integrands.
  have hlim : ∀ᵐ p ∂(coeffMeasure d d),
      ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖glim p‖ₑ ^ 2
        = Filter.liminf (fun i => ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖g (ns i) p‖ₑ ^ 2)
            Filter.atTop := by
    filter_upwards [hae] with p hp
    have hnorm : Filter.Tendsto (fun i => ‖g (ns i) p‖ₑ ^ 2) Filter.atTop
        (nhds (‖glim p‖ₑ ^ 2)) := ENNReal.Tendsto.pow hp.enorm
    have hprod : Filter.Tendsto
        (fun i => ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖g (ns i) p‖ₑ ^ 2) Filter.atTop
        (nhds (ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖glim p‖ₑ ^ 2)) :=
      ENNReal.Tendsto.const_mul hnorm (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    exact hprod.liminf_eq.symm
  calc weightedCoeffSq W glim
      = ∫⁻ p, ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖glim p‖ₑ ^ 2 ∂(coeffMeasure d d) :=
        weightedCoeffSq_eq_lintegral hW hglim
    _ = ∫⁻ p, Filter.liminf
          (fun i => ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖g (ns i) p‖ₑ ^ 2) Filter.atTop
          ∂(coeffMeasure d d) := lintegral_congr_ae hlim
    _ ≤ Filter.liminf (fun i => ∫⁻ p,
          ENNReal.ofReal (W p.1 p.2) ^ 2 * ‖g (ns i) p‖ₑ ^ 2 ∂(coeffMeasure d d))
          Filter.atTop := lintegral_liminf_le' hm
    _ ≤ C := by
        refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun i => ?_)
        rw [← weightedCoeffSq_eq_lintegral hW (hg (ns i))]
        exact hbd (ns i)

/-! ## The corollary at the `gevreyNormBAt` carrier -/

/-- **A uniform `gevreyNormBAt` bound passes to an `L²` limit**, together with the finiteness of
the limit's `ℝ≥0∞` functional.

Regime: an arbitrary `LDParameters d`, an arbitrary radius `lamHi`, and a nonnegative real bound
`M`. The weight is the `𝖡`-weight `W_{σ+1,λ_hi,s}` of `gevreyNormBAt`, so `hfin` is the standing
finiteness guard of this repo's `toReal`-valued carriers — imposed on the *approximants* only.
The first conjunct is the `ℝ≥0∞` statement (in particular `weightedCoeffSq … glim ≠ ⊤`, since
`ENNReal.ofReal (M ^ 2) ≠ ⊤`); the second is the real bound the consumers state. -/
theorem gevreyNormBAt_le_of_tendsto_eLpNorm (P : LDParameters d) (lamHi : ℝ)
    {g : ℕ → CoeffIndex d d → ℂ} {glim : CoeffIndex d d → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ n, AEStronglyMeasurable (g n) (coeffMeasure d d))
    (hglim : AEStronglyMeasurable glim (coeffMeasure d d))
    (hconv : Filter.Tendsto (fun n => eLpNorm (g n - glim) 2 (coeffMeasure d d))
      Filter.atTop (nhds 0))
    (hfin : ∀ n, weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n) ≠ ⊤)
    (hbd : ∀ n, gevreyNormBAt P lamHi (g n) ≤ M) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) glim
        ≤ ENNReal.ofReal (M ^ 2)
      ∧ gevreyNormBAt P lamHi glim ≤ M := by
  have hMsq : (0 : ℝ) ≤ M ^ 2 := by positivity
  -- Square the real bound on each approximant, then lift it to `ℝ≥0∞` using `hfin`.
  have hstep : ∀ n, weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)
      ≤ ENNReal.ofReal (M ^ 2) := by
    intro n
    have hnn : 0 ≤ (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)).toReal :=
      ENNReal.toReal_nonneg
    have hsqrt : Real.sqrt
        (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)).toReal ≤ M :=
      hbd n
    have hsq : Real.sqrt
        (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)).toReal ^ 2
        = (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)).toReal :=
      Real.sq_sqrt hnn
    have hsqrtnn : 0 ≤ Real.sqrt
        (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)).toReal :=
      Real.sqrt_nonneg _
    have htoReal : (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)).toReal
        ≤ M ^ 2 := by nlinarith [hsq, hsqrtnn, hsqrt]
    calc weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)
        = ENNReal.ofReal
            (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (g n)).toReal :=
          (ENNReal.ofReal_toReal (hfin n)).symm
      _ ≤ ENNReal.ofReal (M ^ 2) := ENNReal.ofReal_le_ofReal htoReal
  have hlimbd : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) glim
      ≤ ENNReal.ofReal (M ^ 2) :=
    weightedCoeffSq_le_of_tendsto_eLpNorm
      (measurable_sobolevGevreyWeight (P.sigma + 1) lamHi P.s) hg hglim hconv hstep
  refine ⟨hlimbd, ?_⟩
  have hlimtoReal : (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) glim).toReal
      ≤ M ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlimbd
    rwa [ENNReal.toReal_ofReal hMsq] at h
  rw [gevreyNormBAt_def]
  calc Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) glim).toReal
      ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hlimtoReal
    _ = M := Real.sqrt_sq hM

end Limit

end LandauDamping
