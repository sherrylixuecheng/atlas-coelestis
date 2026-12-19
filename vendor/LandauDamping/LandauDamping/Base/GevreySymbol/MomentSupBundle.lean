import LandauDamping.Base.GevreySymbol.MomentSup

/-!
# The `S3` bundle of a Sobolev–Gevrey-weighted fibre, from moment data alone

`FieldTrace.fiber_sup_le_moment_sum_on` (`lem:P11-sup`) takes the order-`q` Sobolev bundle

    hreg : ∀ k, S3RegX q (Ψ_{r,μ,p}(k,·)·â_k)

as a **hypothesis**, and every landed consumer supplies it from a class field
(`RegClass.hS3`/`hS3mid`) — which exists only at the *bare* weight `Ψ_{q₀,0,0}` and at
`Ψ_{p_mid,0,0}`.  No class field carries it at a genuine Gevrey weight `μ = λ(t)`, `p = s`, and
that absence is the whole of the deferral `MATH-R8-limitCoeffRep-pointwise-decay`: without it the
sup embedding can only be run at `μ = p = 0`, where it delivers a flat sup with no decay in `k` or
`η` at all.

**This module removes the need for such a field.**  The bundle is *derivable* from data the classes
already carry, because the pointwise Leibniz bound `norm_iteratedCoordDerivX_weightMul_le_on` —
which needs nothing but `p ≤ 1`, the naming equations, and smoothness of the **bare** fibre —
dominates every coordinate derivative of the weighted fibre by the single `β`-independent envelope

    ‖∂^β(Ψ·â_k)‖ ≤ (iicCard d q · 2^q · symbolDerivConst q μ p r) · ∑_{|α| ≤ q} Ψ·‖â^{(α)}_k‖ .

So `S3RegX` reduces to `L¹` and `L²` control of that envelope, i.e. to the two fibre hypotheses
`hL1` and `hL2` below.  `hL2` is the same hypothesis the sup embedding already asks for; `hL1` is
the genuinely new one, and it is the reason a consumer must run the embedding at a Sobolev order
**strictly below** the order at which it holds `L²` control — the gap is spent on a Cauchy–Schwarz
against `⟨k,η⟩^{-(d+1)}`.

## Interval and regime

One lattice mode `k`, one weight `Ψ_{r,μ,p}` with `p ≤ 1` (no sign condition on `μ` or `r`), one
Sobolev order `q`.  No time variable, no horizon, no regularization scale.  `hL1`/`hL2` range over
the same truncated index set `|α| ≤ q` the embedding does, so the `On`-form naming predicate
suffices.

## Promotion

Nothing here mentions a Landau-damping object; it belongs with `MomentSup.lean` wherever that goes
(`_formalization/analysisbase_promotion_ledger.md`).  Register entry
`PROM-R8-weighted-fibre-general`.
-/

open MeasureTheory
open CylinderFourier
open CoordSobolev
open Geometry
open MultiIndex
open PeriodicBox
open scoped ContDiff

namespace FieldTrace

variable {d : ℕ}

/-- The `β`-independent envelope of the pointwise Leibniz bound: the finite sum of weighted moment
fibres, read in the sup-normed chart `X d`. -/
noncomputable def momentEnvelope (q : ℕ) (mu p r : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (k : LatticeVec d) (ζ : X d) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d q,
    sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖

theorem momentEnvelope_nonneg (q : ℕ) (mu p r : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (k : LatticeVec d) (ζ : X d) : 0 ≤ momentEnvelope q mu p r a k ζ :=
  Finset.sum_nonneg fun _α _ =>
    mul_nonneg (sobolevGevreyWeight_nonneg r mu p k _) (norm_nonneg _)

/-- The envelope is integrable on the sup-normed chart, from the fibre `L¹` data. -/
theorem integrable_momentEnvelope {mu p r : ℝ} (q : ℕ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (k : LatticeVec d)
    (hL1 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖)) :
    Integrable (momentEnvelope q mu p r a k) := by
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have htrans : ∀ α ∈ multiIndexLeDeg d q, Integrable (fun ζ : X d =>
      sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖) :=
    fun α hα => ((xToEuclidean_measurePreserving d).integrable_comp_emb hemb).mpr (hL1 α hα)
  exact integrable_finsetSum (multiIndexLeDeg d q) htrans

/-- The square of the envelope is integrable, from the fibre `L²` data: Chebyshev turns the square
of the finite sum into the sum of squares at the cost of the index count. -/
theorem integrable_momentEnvelope_sq {mu p r : ℝ} (q : ℕ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (k : LatticeVec d)
    (hL1 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖))
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)) :
    Integrable (fun ζ : X d => momentEnvelope q mu p r a k ζ ^ 2) := by
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have htrans2 : ∀ α ∈ multiIndexLeDeg d q, Integrable (fun ζ : X d =>
      (sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖) ^ 2) :=
    fun α hα => ((xToEuclidean_measurePreserving d).integrable_comp_emb hemb).mpr (hL2 α hα)
  have hmaj : Integrable (fun ζ : X d => ((multiIndexLeDeg d q).card : ℝ) *
      ∑ α ∈ multiIndexLeDeg d q,
        (sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖) ^ 2) :=
    (integrable_finsetSum (multiIndexLeDeg d q) htrans2).const_mul _
  have hmeas : AEStronglyMeasurable (fun ζ : X d => momentEnvelope q mu p r a k ζ ^ 2)
      (volume : Measure (X d)) :=
    ((integrable_momentEnvelope q a k hL1).aestronglyMeasurable).pow 2
  refine Integrable.mono' hmaj hmeas ?_
  filter_upwards with ζ
  have hnn : (0 : ℝ) ≤ momentEnvelope q mu p r a k ζ ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, momentEnvelope]
  exact sq_sum_le_card_mul_sum_sq (s := multiIndexLeDeg d q)
    (f := fun α => sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖)

/-- **The `S3` bundle at a Sobolev–Gevrey weight, derived rather than assumed.**

Given the naming equations on `|α| ≤ q`, smoothness of the **bare** zeroth fibre, and `L¹` **and**
`L²` control of the weighted moment fibres, the weighted zeroth fibre carries the order-`q` Sobolev
bundle that `fiber_sup_le_moment_sum_on` consumes.

All three clauses come from the one pointwise Leibniz envelope
`norm_iteratedCoordDerivX_weightMul_le_on`: smoothness of the product is the weight's smoothness
times `hsm`, the `L¹` clause is `hL1` through the envelope, and the `L²` clause is `hL2` through
the envelope and Chebyshev.

No sign condition on `μ` or `r`; only `p ≤ 1`, which is where the weight's own derivative bound
lives. -/
theorem s3RegX_weightMul_of_fibre_bounds {mu p r : ℝ} (hp1 : p ≤ 1) (q : ℕ)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ)) =
        fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
    (k : LatticeVec d)
    (hsm : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    (hL1 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖))
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)) := by
  have hΨc : ContDiff ℝ ∞
      (fun ζ : X d => ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ)) :=
    CoordSobolev.contDiff_comp_toEuclid
      (Complex.ofRealCLM.contDiff.comp ((contDiff_sobolevGevreyWeight mu p r k).of_le le_top))
  have hprod : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)) :=
    (CoordSobolev.contDiff_nat_of_infty hΨc (q + 2)).mul hsm
  set Mc : ℝ := (iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r with hMc
  have hMc0 : (0 : ℝ) ≤ Mc := by
    have : (0 : ℝ) ≤ symbolDerivConst q mu p r := (symbolDerivConst_pos q mu p r).le
    rw [hMc]; positivity
  have hGint : Integrable (momentEnvelope q mu p r a k) := integrable_momentEnvelope q a k hL1
  have hGsq : Integrable (fun ζ : X d => momentEnvelope q mu p r a k ζ ^ 2) :=
    integrable_momentEnvelope_sq q a k hL1 hL2
  have henv : ∀ β : Fin d → ℕ, (∑ i, β i) ≤ q → ∀ ζ : X d,
      ‖iteratedCoordDerivX β (fun z : X d =>
          ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)
            * a 0 k (xToEuclidean z)) ζ‖
        ≤ Mc * momentEnvelope q mu p r a k ζ := by
    intro β hβ ζ
    exact norm_iteratedCoordDerivX_weightMul_le_on hp1 q a hvel k hsm
      (MultiIndex.mem_multiIndexLeDeg.mpr hβ) ζ
  have hsmβ : ∀ β : Fin d → ℕ, (∑ i, β i) ≤ q → AEStronglyMeasurable (iteratedCoordDerivX β
      (fun z : X d => ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)
        * a 0 k (xToEuclidean z))) (volume : Measure (X d)) :=
    fun β hβ => (contDiff_iteratedCoordDerivX_of_le β (n := 0) hprod
      (by omega)).continuous.aestronglyMeasurable
  refine ⟨hprod, ?_, ?_⟩
  · intro β hβ
    refine Integrable.mono' (hGint.const_mul Mc) (hsmβ β hβ) ?_
    filter_upwards with ζ
    exact henv β hβ ζ
  · intro β hβ
    rw [memLp_two_iff_integrable_sq_norm (hsmβ β hβ)]
    refine Integrable.mono' (hGsq.const_mul (Mc ^ 2)) ((hsmβ β hβ).norm.pow 2) ?_
    filter_upwards with ζ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc ‖iteratedCoordDerivX β (fun z : X d =>
            ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)
              * a 0 k (xToEuclidean z)) ζ‖ ^ 2
        ≤ (Mc * momentEnvelope q mu p r a k ζ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (henv β hβ ζ) 2
      _ = Mc ^ 2 * momentEnvelope q mu p r a k ζ ^ 2 := by ring

end FieldTrace
