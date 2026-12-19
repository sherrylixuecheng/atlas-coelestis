import LandauDamping.Limit.CauchyRepair.Cancellation
import LandauDamping.Gevrey.Nonlinear.Decomposition.ShearSum
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Identities
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice

/-!
# P15a Layer H-B — the coefficient pairing, and its Cauchy–Schwarz

The signed pairing `⟪a, b⟫ = ∑_k ∫_η conj(â_k(η))·b̂_k(η)` on coefficient fields, and the estimate
that turns the packet's two exact statements into the two ends of one Cauchy–Schwarz.

## Why this file exists, and what it names

`CauchyRepair/Cancellation.lean`'s `re_inner_sobolev_shear_eq_re_inner_comm`
(`eq:P15a-exact-cancel`, blueprint item 12) concludes about the real part of
`∑_k ∫_η conj(⟨∇⟩^{q_0}g)·(…)`, written out; `CauchyRepair/Commutator.lean`'s
`commCoeff_sobolevNormQ_le` (blueprint item 25) bounds `sobolevNormQ 0` of the commutator field.
The `0` on the left of that estimate is not a typo: it is the **unweighted** slot of this pairing,
the weight having already been spent on the other factor. `coeffPairing` gives the pairing a name
so that the two read as the two ends of one Cauchy–Schwarz, and
`sobolevNormQ_zero_sobolevMulCoeff` is the bookkeeping that moves the weight between the field and
the functional.

## Nothing here is Landau-damping-specific

`coeffPairing` and its Cauchy–Schwarz mention no field, no potential and no profile: only
coefficient fields and `coeffMeasure`. They belong with blueprint items 17–19 in the
`PROM-P15a-shear` promotion batch.

## Route, and the one hypothesis shape that is not the blueprint's

Both statements pass through the `L²(coeffMeasure)` class:
`CylinderFourier.memLp_coeffMeasure_of_tsum_lintegral_lt_top` turns the standing
`weightedCoeffSq … ≠ ⊤` into `MemLp`, `CylinderFourier.coeffL2_inner_eq_tsum_integral` identifies
the `Lp` inner product with the displayed `∑_k ∫_η`, and Cauchy–Schwarz is then Mathlib's
`norm_inner_le_norm`. That route needs measurability against `coeffMeasure d d = count ⊗ volume`,
not fibrewise measurability in `η`; see `abs_re_coeffPairing_le`'s disclosure.

## Interval and regime

No `t`, no field, no profile: every `d`, every pair of coefficient fields with a.e.-strongly
measurable uncurried form and finite unweighted coefficient square.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex` (`_formalization/p15a_cauchy_repair.blueprint.md`,
Layer H-B, items 33–34): helpers, no source label of their own — they are the naming that lets
`lem:P15a-exact-cancel` and `lem:P15a-commutator` be composed. Register entry `PROM-P15a-shear`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Item 33 — the pairing, and the weight bookkeeping -/

/-- **The signed coefficient pairing**

    ⟪a, b⟫ = ∑_k ∫_η conj(â_k(η))·b̂_k(η) dη ,

conjugate-linear in the **first** slot (the `Lp` convention this repository uses throughout, and
the one `CylinderFourier.coeffL2_inner_eq_tsum_integral` states).

`ℂ`-valued and **total**: written with `tsum` and the Bochner integral, so it takes Mathlib's junk
value where the family fails to be summable or a fibre fails to be integrable. Every statement
about it therefore carries the standing finiteness hypothesis, exactly as `sobolevNormQ` does.

Faithfulness: exact (naming; no source label). -/
def coeffPairing (a b : MixedCoeffField d d) : ℂ :=
  ∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
    (starRingEnd ℂ) (a k η) * b k η

theorem coeffPairing_apply (a b : MixedCoeffField d d) :
    coeffPairing a b
      = ∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (a k η) * b k η := rfl

/-- **The weight moves between the field and the functional.** Multiplying a coefficient field by
the Sobolev symbol `⟨k,η⟩^{q}` and then measuring it at order `0` is the same as measuring the
field itself at order `q`:

    ‖⟨∇⟩^{q}g‖_{L²} = ‖g‖_{H^{q}} .

This is what makes `commCoeff_sobolevNormQ_le`'s left-hand slot — `sobolevNormQ 0` of the
commutator — the unweighted slot of `coeffPairing`, and it is why the pairing needs no weighted
variant.

Faithfulness: exact (helper; no source label). -/
theorem sobolevNormQ_zero_sobolevMulCoeff (q : ℝ) (g : MixedCoeffField d d) :
    sobolevNormQ 0 (mixedCoeffUncurry (sobolevMulCoeff q g))
      = sobolevNormQ q (mixedCoeffUncurry g) := by
  have hsq : weightedCoeffSq (sobolevWeight (0 : ℝ))
        (mixedCoeffUncurry (sobolevMulCoeff q g))
      = weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry g) := by
    rw [weightedCoeffSq, weightedCoeffSq]
    refine tsum_congr fun k => lintegral_congr fun η => ?_
    have hnorm : ‖mixedCoeffUncurry (sobolevMulCoeff q g) (k, η)‖ₑ
        = ENNReal.ofReal (sobolevWeight q k η) * ‖g k η‖ₑ := by
      rw [mixedCoeffUncurry_apply, sobolevMulCoeff_apply, enorm_mul,
        Nonlinear.enorm_ofReal_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k η) q),
        sobolevWeight_apply]
    rw [hnorm, sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_pow, one_mul,
      mixedCoeffUncurry_apply, mul_pow]
  rw [sobolevNormQ, sobolevNormQ, hsq]

/-! ## Item 34 — Cauchy–Schwarz for the pairing -/

/-- **Cauchy–Schwarz on the coefficient carrier**:

    |Re ⟪a, b⟫| ≤ ‖a‖_{L²}·‖b‖_{L²} .

Route: the two finiteness hypotheses put both fields in `L²(coeffMeasure d d)`
(`memLp_coeffMeasure_of_tsum_lintegral_lt_top`), where `coeffL2_inner_eq_tsum_integral` identifies
the inner product with `coeffPairing` — the slicing lemma `ae_slice_of_ae_coeffMeasure` supplies the
fibrewise a.e. identification of the `Lp` representative — and Cauchy–Schwarz is Mathlib's
`norm_inner_le_norm`; `|Re z| ≤ ‖z‖` finishes. The `L²` norm is `sobolevNormQ 0` because
`sobolevWeight 0 = 1`.

Both finiteness hypotheses are genuinely needed and neither can be moved to one side: `coeffPairing`
is a `tsum` of Bochner integrals and takes a junk value without them, while `sobolevNormQ` is a
`toReal` and collapses to `0` on the infinite branch, so the inequality would be false rather than
vacuous.

⚠ **Divergence from the blueprint's displayed signature, disclosed.** The blueprint states the two
measurability hypotheses fibrewise (`∀ k, AEStronglyMeasurable (a k) volume`); the landed form is
`AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d)`, which is what the `MemLp` route
consumes and what every landed `Limit/` carrier states (`UnregProfileSolution.hmeas`,
`RegProfileSolution.hmeas`, `ScatteringData`). No fibrewise-to-product bridge for
`count ⊗ volume` exists in either repository; this is a change of hypothesis shape, not of strength
— the product form is what a consumer here actually holds.

Regime: every `d`, every pair of coefficient fields. Faithfulness: exact (helper; no source
label). -/
theorem abs_re_coeffPairing_le (a b : MixedCoeffField d d)
    (hma : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hmb : AEStronglyMeasurable (mixedCoeffUncurry b) (coeffMeasure d d))
    (hfa : weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry a) ≠ ⊤)
    (hfb : weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry b) ≠ ⊤) :
    |(coeffPairing a b).re|
      ≤ sobolevNormQ 0 (mixedCoeffUncurry a) * sobolevNormQ 0 (mixedCoeffUncurry b) := by
  -- at weight `0` the functional is the plain coefficient square
  have hunw : ∀ c : MixedCoeffField d d,
      weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry c)
        = ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ‖mixedCoeffUncurry c (k, η)‖ₑ ^ 2 := by
    intro c
    rw [weightedCoeffSq]
    refine tsum_congr fun k => lintegral_congr fun η => ?_
    rw [sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_pow, one_mul]
  have hMa : MemLp (mixedCoeffUncurry a) 2 (coeffMeasure d d) :=
    memLp_coeffMeasure_of_tsum_lintegral_lt_top hma (by rw [← hunw a]; exact hfa)
  have hMb : MemLp (mixedCoeffUncurry b) 2 (coeffMeasure d d) :=
    memLp_coeffMeasure_of_tsum_lintegral_lt_top hmb (by rw [← hunw b]; exact hfb)
  -- the `Lp` norm of the representative is `sobolevNormQ 0`
  have hnormeq : ∀ c : MixedCoeffField d d,
      MemLp (mixedCoeffUncurry c) 2 (coeffMeasure d d) →
      (eLpNorm (mixedCoeffUncurry c) 2 (coeffMeasure d d)).toReal
        = sobolevNormQ 0 (mixedCoeffUncurry c) := by
    intro c hc
    have hsq : eLpNorm (mixedCoeffUncurry c) 2 (coeffMeasure d d) ^ 2
        = weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry c) := by
      rw [eLpNorm_two_sq _ _ hc.aestronglyMeasurable, hunw c]
      exact lintegral_coeffMeasure_eq_tsum_lintegral (hc.aestronglyMeasurable.enorm.pow_const 2)
    rw [sobolevNormQ, ← hsq, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]
  -- the pairing is the `Lp` inner product of the two representatives
  have hpair : coeffPairing a b
      = ⟪hMa.toLp (mixedCoeffUncurry a), hMb.toLp (mixedCoeffUncurry b)⟫_ℂ := by
    rw [coeffPairing, coeffL2_inner_eq_tsum_integral]
    refine tsum_congr fun k => ?_
    have hAae : ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ((hMa.toLp (mixedCoeffUncurry a) : CoeffL2 d d) : CoeffIndex d d → ℂ) (k, η)
          = mixedCoeffUncurry a (k, η) :=
      ae_slice_of_ae_coeffMeasure (MemLp.coeFn_toLp hMa) k
    have hBae : ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ((hMb.toLp (mixedCoeffUncurry b) : CoeffL2 d d) : CoeffIndex d d → ℂ) (k, η)
          = mixedCoeffUncurry b (k, η) :=
      ae_slice_of_ae_coeffMeasure (MemLp.coeFn_toLp hMb) k
    refine integral_congr_ae ?_
    filter_upwards [hAae, hBae] with η h1 h2
    rw [h1, h2, mixedCoeffUncurry_apply, mixedCoeffUncurry_apply]
  calc |(coeffPairing a b).re|
      ≤ ‖coeffPairing a b‖ := Complex.abs_re_le_norm _
    _ = ‖⟪hMa.toLp (mixedCoeffUncurry a), hMb.toLp (mixedCoeffUncurry b)⟫_ℂ‖ := by rw [hpair]
    _ ≤ ‖hMa.toLp (mixedCoeffUncurry a)‖ * ‖hMb.toLp (mixedCoeffUncurry b)‖ :=
        norm_inner_le_norm _ _
    _ = sobolevNormQ 0 (mixedCoeffUncurry a) * sobolevNormQ 0 (mixedCoeffUncurry b) := by
        rw [Lp.norm_toLp, Lp.norm_toLp, hnormeq a hMa, hnormeq b hMb]

end

end Limit

end LandauDamping
