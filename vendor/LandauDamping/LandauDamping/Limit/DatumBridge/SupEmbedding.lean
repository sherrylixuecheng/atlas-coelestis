import LandauDamping.Base.GevreySymbol.MomentSupBundle
import LandauDamping.Limit.Existence.Gevrey.Envelope
import LandauDamping.Limit.Profile.VolterraIntegrability.Continuity

/-!
# The datum bridge, Layer A — one embedding, both envelopes

This is the engine of `_formalization/r10_datum_physical_bridge.blueprint.md`, and it is a
**composite of two landed statements**, not new analysis:

* `FieldTrace.s3RegX_weightMul_of_fibre_bounds` (`Base/GevreySymbol/MomentSupBundle.lean`) derives
  the order-`q` Sobolev bundle of a `Ψ_{r,μ,p}`-weighted zeroth fibre from `L¹` and `L²` control of
  the weighted moment fibres — at the **same** weight, with no radius spent;
* `FieldTrace.fiber_sup_le_moment_sum` (`lem:P11-sup`) then turns that bundle plus the `L²` fibre
  data into the pointwise bound

      Ψ_{r,μ,p}(k,η)·‖a₀(k,η)‖ ≤ C_sup(d,q,μ,p,r)·∑_{|α| ≤ q}‖Ψ_{r,μ,p}(k,·)·a_α(k,·)‖_{L²} .

`Limit.weightedSup_le_of_fibre_data` is those two in sequence, with the moment sum replaced by a
**mode-uniform** bound `E`. The constant `C_sup d q μ p r` depends on `(d,q,μ,p,r)` alone, so the
whole right-hand side is bound before the mode and the velocity frequency — the
`AGENTS.md` "constants uniform-by-type" shape, and the reason the conclusion is a `GevBound`
(one constant for all modes) rather than a per-mode statement.

## Why one application gives both envelope predicates

The weight is `Ψ_{r,μ,p}(k,η) = ⟨k,η⟩^{r}·e^{μ⟨k,η⟩^{p}}` and `⟨k,η⟩ ≥ 1`, so at `0 ≤ r` and
`0 ≤ μ` it dominates *each* factor separately:

* discarding `⟨k,η⟩^{r} ≥ 1` (`exp_le_sobolevGevreyWeight`) leaves `e^{μ⟨k,η⟩^{p}}·‖a₀‖ ≤ C·E`,
  which is a `Limit.GevBound`;
* discarding `e^{μ⟨k,η⟩^{p}} ≥ 1` and lowering the exponent to any `q₀ ≤ r`
  (`rpow_le_sobolevGevreyWeight`) leaves `⟨k,η⟩^{q₀}·‖a₀‖ ≤ C·E`, which is a `Limit.EnvBound`.

So a single weighted `L²` hypothesis on the datum produces both the Gevrey envelope `GevData`
asks for and the polynomial envelope `MomentData` asks for. Nothing is re-proved for the second:
`Limit.PhysicalInitialDatum.gevBound` and `.envBound` are the same application of
`weightedSup_le_of_fibre_data` followed by one of the two comparisons above.

## The `L¹` clause, and the only place a weight order is spent

`s3RegX_weightMul_of_fibre_bounds` needs the weighted fibres in `L¹` as well as `L²`, and a bare
`L²` bound at one weight does not give `L¹` at that same weight. `integrable_weighted_fibre_of_sq`
buys it by Cauchy–Schwarz against `⟨k,η⟩^{-ρ}`, which costs `ρ` **Sobolev** orders and `0`
radius: `L²` at `Ψ_{r+ρ,μ,p}` gives `L¹` at `Ψ_{r,μ,p}`, whenever `d < 2ρ`. This is why the
datum hypothesis of Layer C is stated at a Sobolev order strictly above the one the embedding is
run at.

## Interval and regime

No time variable, no regularization scale, no Landau-damping object. One weight `Ψ_{r,μ,p}` with
`0 ≤ μ` and `p ≤ 1`, one Sobolev order `q` with `d < 2q`, every lattice mode, every velocity
frequency in `ℝ^d`. Pointwise in `η`, inherited from `sobolev_sup_embedding`.

## Promotion

`weightedSup_le_of_fibre_data` and `integrable_weighted_fibre_of_sq` mention no Landau-damping
object and belong beside `Base/GevreySymbol/MomentSup.lean`; the three weight comparisons belong
with the weight's own API. Register entry `PROM-R10-datum-sup-composite`, which records that the
move is not as cheap as a namespace change: `integrable_weighted_fibre_of_sq` additionally spends
`Limit.integrable_mixedBracket_rpow_neg_order`, a paper-layer lemma.

## Source

`cleanLD.tex` `thm:MV` (`:105-126`), the `h_in` hypothesis, through `lem:P11-sup`. Helpers
throughout; the source label is carried by Layer C, where the datum functional is defined.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

variable {d : ℕ}

/-! ## The two weight comparisons -/

/-- `1 ≤ ⟨k, η⟩`, the fact both envelope extractions spend. -/
theorem one_le_mixedBracket_of_nonneg (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    (1 : ℝ) ≤ mixedBracket k η := by
  have h := one_le_mixedBracket_rpow (zero_le_one (α := ℝ)) k η
  rwa [Real.rpow_one] at h

/-- The Gevrey factor of `Ψ_{r,μ,p}` alone is at most the whole weight, at `0 ≤ r`. -/
theorem exp_le_sobolevGevreyWeight {r : ℝ} (hr : 0 ≤ r) (mu p : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    Real.exp (mu * mixedBracket k η ^ p) ≤ sobolevGevreyWeight r mu p k η := by
  rw [sobolevGevreyWeight]
  have hb : (1 : ℝ) ≤ mixedBracket k η ^ r := one_le_mixedBracket_rpow hr k η
  nlinarith [Real.exp_pos (mu * mixedBracket k η ^ p)]

/-- The Sobolev factor of `Ψ_{r,μ,p}` at any order `q₀ ≤ r` is at most the whole weight, at
`0 ≤ μ`. -/
theorem rpow_le_sobolevGevreyWeight {q0 r mu : ℝ} (hq0 : q0 ≤ r) (hmu : 0 ≤ mu) (p : ℝ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ q0 ≤ sobolevGevreyWeight r mu p k η := by
  rw [sobolevGevreyWeight]
  have hone : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket_of_nonneg k η
  have hmono : mixedBracket k η ^ q0 ≤ mixedBracket k η ^ r :=
    Real.rpow_le_rpow_of_exponent_le hone hq0
  have hexp : (1 : ℝ) ≤ Real.exp (mu * mixedBracket k η ^ p) := by
    refine Real.one_le_exp ?_
    exact mul_nonneg hmu (Real.rpow_nonneg (mixedBracket_nonneg k η) p)
  nlinarith [Real.rpow_nonneg (mixedBracket_nonneg k η) q0]

/-! ## The `L¹` clause from the `L²` one -/

/-- **The Cauchy–Schwarz step that buys the `S3` bundle's `L¹` clause.**

`Ψ_{r,μ,p}(k,ξ) = ⟨k,ξ⟩^{-ρ}·Ψ_{r+ρ,μ,p}(k,ξ)`, the first factor is in `L²_ξ` as soon as
`d < 2ρ` (`Limit.integrable_mixedBracket_rpow_neg_order`), and the second times `‖c‖` is in `L²_ξ`
by hypothesis. So the product is in `L¹` — `ρ` Sobolev orders spent, **no radius**.

Regime: every `d`, `k`, every `μ, p, r`, every `ρ` with `d < 2ρ`. -/
theorem integrable_weighted_fibre_of_sq {mu p r rho : ℝ} (hrho : (d : ℝ) < 2 * rho)
    (k : LatticeVec d) {c : EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : AEStronglyMeasurable c (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsq : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (r + rho) mu p k ξ * ‖c ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ * ‖c ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  -- the `L²` factor coming from the hypothesis
  have hmeasG : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight (r + rho) mu p k ξ * ‖c ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((continuous_sobolevGevreyWeight (r + rho) mu p k).aestronglyMeasurable).mul hc.norm
  have hG : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (r + rho) mu p k ξ * ‖c ξ‖) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [memLp_two_iff_integrable_sq_norm hmeasG]
    refine hsq.congr (Filter.Eventually.of_forall fun ξ => ?_)
    change (sobolevGevreyWeight (r + rho) mu p k ξ * ‖c ξ‖) ^ 2
        = ‖sobolevGevreyWeight (r + rho) mu p k ξ * ‖c ξ‖‖ ^ 2
    have h0 : (0 : ℝ) ≤ sobolevGevreyWeight (r + rho) mu p k ξ * ‖c ξ‖ :=
      mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
    rw [Real.norm_of_nonneg h0]
  -- the `L²` factor coming from the Sobolev slack
  have hwcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => mixedBracket k ξ ^ (-rho)) :=
    (continuous_mixedBracket k).rpow_const fun ξ => Or.inl (mixedBracket_pos k ξ).ne'
  have hwsq : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      ‖mixedBracket k ξ ^ (-rho)‖ ^ 2) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => mixedBracket k ξ ^ (-(2 * rho)))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      integrable_mixedBracket_rpow_neg_order hrho k
    refine hint.congr (Filter.Eventually.of_forall fun ξ => ?_)
    change mixedBracket k ξ ^ (-(2 * rho)) = ‖mixedBracket k ξ ^ (-rho)‖ ^ 2
    have hpos : (0 : ℝ) < mixedBracket k ξ := mixedBracket_pos k ξ
    have h1 : (0 : ℝ) ≤ mixedBracket k ξ ^ (-rho) := Real.rpow_nonneg hpos.le _
    rw [Real.norm_of_nonneg h1, ← Real.rpow_natCast (mixedBracket k ξ ^ (-rho)) 2,
      ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    ring
  have hw : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => mixedBracket k ξ ^ (-rho)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [memLp_two_iff_integrable_sq_norm hwcont.aestronglyMeasurable]
    exact hwsq
  -- Hölder
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hprod : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (r + rho) mu p k ξ * ‖c ξ‖) * mixedBracket k ξ ^ (-rho))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    memLp_one_iff_integrable.mp (hG.fun_mul hw)
  refine hprod.congr (Filter.Eventually.of_forall fun ξ => ?_)
  have hpos : (0 : ℝ) < mixedBracket k ξ := mixedBracket_pos k ξ
  have hsplit : sobolevGevreyWeight (r + rho) mu p k ξ * mixedBracket k ξ ^ (-rho)
      = sobolevGevreyWeight r mu p k ξ := by
    rw [sobolevGevreyWeight, sobolevGevreyWeight]
    have hmul : mixedBracket k ξ ^ (r + rho) * mixedBracket k ξ ^ (-rho)
        = mixedBracket k ξ ^ r := by
      rw [← Real.rpow_add hpos]
      ring_nf
    calc mixedBracket k ξ ^ (r + rho) * Real.exp (mu * mixedBracket k ξ ^ p)
            * mixedBracket k ξ ^ (-rho)
        = (mixedBracket k ξ ^ (r + rho) * mixedBracket k ξ ^ (-rho))
            * Real.exp (mu * mixedBracket k ξ ^ p) := by ring
      _ = mixedBracket k ξ ^ r * Real.exp (mu * mixedBracket k ξ ^ p) := by rw [hmul]
  calc sobolevGevreyWeight (r + rho) mu p k ξ * ‖c ξ‖ * mixedBracket k ξ ^ (-rho)
      = (sobolevGevreyWeight (r + rho) mu p k ξ * mixedBracket k ξ ^ (-rho)) * ‖c ξ‖ := by ring
    _ = sobolevGevreyWeight r mu p k ξ * ‖c ξ‖ := by rw [hsplit]

/-! ## The composite -/

/-- **The datum bridge's engine.**

For a velocity-moment family `a` with smooth bare zeroth fibres and `L¹`/`L²` control of its
`Ψ_{r,μ,p}`-weighted moment fibres up to order `q`, with the weighted `L²` moment sum bounded by a
**single** constant `E` at every mode,

    Ψ_{r,μ,p}(k,η)·‖a₀(k,η)‖  ≤  C_sup(d,q,μ,p,r)·E ,

at every mode and every velocity frequency.

`FieldTrace.s3RegX_weightMul_of_fibre_bounds` supplies `lem:P11-sup`'s `hreg` hypothesis from the
same fibre data, so no `S3` bundle is assumed; the mode-uniformity of the right-hand side is the
whole point and is what makes the two envelope corollaries below `Prop`s with one constant.

Regime: every `d`, every `(μ, p, r)` with `0 ≤ μ`, `p ≤ 1`, every `q` with `d < 2q`; every mode,
every velocity frequency.

Faithfulness: exact (a composite of two landed statements; no source label). -/
theorem weightedSup_le_of_fibre_data {mu p r : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1)
    (q : ℕ) (hq : d < 2 * q) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamily a)
    (hsm : ∀ k : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    (hL1 : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {E : ℝ}
    (hsum : ∀ k : LatticeVec d, ∑ α ∈ multiIndexLeDeg d q,
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2) ≤ E)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu p k η * ‖a 0 k η‖ ≤ Csup d q mu p r * E := by
  have hreg : ∀ k' : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k' (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k' (xToEuclidean ζ)) := by
    intro k'
    exact s3RegX_weightMul_of_fibre_bounds hp1 q a (fun α _ k'' => hvel α k'') k'
      (CoordSobolev.contDiff_nat_of_infty (hsm k') (q + 2))
      (fun α hα => hL1 α hα k') (fun α hα => hL2 α hα k')
  have hemb := fiber_sup_le_moment_sum q hq hmu hp1 a hvel hreg k (fun α hα => hL2 α hα k) η
  exact hemb.trans (mul_le_mul_of_nonneg_left (hsum k) (Csup_pos d q hq mu p r).le)

end Limit

end LandauDamping
