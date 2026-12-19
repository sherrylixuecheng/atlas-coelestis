import LandauDamping.Physical.ClassCoeffSize
import LandauDamping.Physical.CompetitorVelocityFamily
import LandauDamping.Limit.RegLicence.S3Fibre

/-!
# The `UnregClassOn` size fields at a member of the physical class

`Physical/ClassCoeffSize.lean` bounds the weighted coefficient square of `Limit.physMomentCoeff`.
The class's coefficient family is `Limit.physCompetitorFamily`, which is that moment coefficient
times the fixed scalar `ν_d·(−1)^{|α|}`; this module transports the bound across that scalar and
reads off the four field shapes:

* `Limit.integrable_sq_weighted_physCompetitorFamily` — blueprint item 19.21 (`hL2`);
* `Limit.weightedCoeffSq_physCompetitorFamily_ne_top` — item 19.22 (`hfin`);
* `Limit.xmidNorm_physCompetitorFamily_le` — the time-frozen half of item 19.23 (`hbound`);
* `Limit.s3RegX_physCompetitorFamily` — item 19.20 (`hS3` and `hS3mid`, one statement at a
  variable weight order, instantiated twice).

## The `ν_d` cancels, and that is a check

`Limit.physCompetitorFamily` carries `ν_d = (2π)^{-d/2}`, and
`Limit.mixedCoeffSquare_physCoeff`'s Plancherel constant is `(2π)^d`.  Their product is `1`:
`Limit.physFamilySizeConst` is `physCoeffSizeConst` with the `(2π)^d` gone
(`Limit.fourierModeNormalization_sq_mul_physCoeffSizeConst`).  The two normalizations were fixed
for unrelated reasons — `ν_d` so that `Limit.profileReconstruction` inverts the analysis map, the
`(2π)^d` by this repository's unnormalized velocity convention — so their cancelling is evidence
that the family is the Plancherel-normalized object, not bookkeeping.

## `hS3` is free

`FieldTrace.s3RegX_flat_of_fibre_L2` (`Limit/RegLicence/S3Fibre.lean`) already builds the whole
`S3RegX` bundle from four inputs, **all of which are landed at a physical competitor**: the
velocity-moment naming equations (item 19.29,
`Limit.isVelocityMomentFamilyOn_physCompetitorFamily`), smoothness of the bare zeroth fibre
(item 19.19), fibrewise measurability (item 19.17), and fibrewise `L²` control *one
Cauchy–Schwarz order `d + 1` above* — which is what this module's own `hL2` shape supplies.  So
item 19.20 costs no new analysis; it costs one order of the weight, and the class floor pays it.

## Regime

Every `d`, `K`, `L`, `n ≤ K`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`; `u` in the class and
fibrewise `2π`-periodic in position; every real weight order `σ ≤ n` (`σ + d + 1 ≤ n` for the
`S3` bundle, which spends the Cauchy–Schwarz order).

## Fidelity

Helpers; no source label, hence no `alignment:` row.  Blueprint items 19.20–19.23 of
`_formalization/r10_physical_uniqueness.blueprint.md`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

attribute [local instance 101] secondCountableTopologyEither_of_left

noncomputable section

variable {d : ℕ}

/-! ## The scalar the family carries -/

/-- The fixed scalar relating `Limit.physCompetitorFamily` to `Limit.physMomentCoeff`. -/
def physFamilyScale (d : ℕ) (α : Fin d → ℕ) : ℂ :=
  ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i)

theorem norm_physFamilyScale (d : ℕ) (α : Fin d → ℕ) :
    ‖physFamilyScale d α‖ = fourierModeNormalization d := by
  rw [physFamilyScale, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (fourierModeNormalization_nonneg d), norm_neg, norm_one, one_pow, mul_one]

theorem mixedCoeffUncurry_physCompetitorFamily
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ) :
    mixedCoeffUncurry (physCompetitorFamily u α)
      = physFamilyScale d α • mixedCoeffUncurry (physMomentCoeff u α) := by
  funext p
  rw [Pi.smul_apply, smul_eq_mul, mixedCoeffUncurry, mixedCoeffUncurry, physCompetitorFamily,
    physFamilyScale]

/-! ## The size constant of the family -/

/-- The size constant of `Limit.physCompetitorFamily`'s coefficient square: the analysis map's
own constant with the `(2π)^d` of the unnormalized velocity convention cancelled by the family's
`ν_d²`. -/
def physFamilySizeConst (d n : ℕ) : ℝ := ((1 + 2 * d : ℕ) : ℝ) ^ n * (2 * (d : ℝ) + 1)

theorem physFamilySizeConst_nonneg (d n : ℕ) : 0 ≤ physFamilySizeConst d n := by
  rw [physFamilySizeConst]
  positivity

/-- **The cancellation, as a checked identity.** -/
theorem fourierModeNormalization_sq_mul_physCoeffSizeConst (d n : ℕ) :
    fourierModeNormalization d ^ 2 * physCoeffSizeConst d n = physFamilySizeConst d n := by
  have hpow : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hnu : fourierModeNormalization d ^ 2 = ((2 * Real.pi) ^ d)⁻¹ := by
    rw [fourierModeNormalization, div_pow, one_pow, Real.sq_sqrt hpow.le, one_div]
  rw [physCoeffSizeConst, physFamilySizeConst, hnu]
  field_simp

/-! ## The four field shapes -/

/-- The weighted coefficient square of the class's own family. -/
theorem weightedCoeffSq_physCompetitorFamily_le {K L n : ℕ} (hn : n ≤ K) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ)) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    weightedCoeffSq (sobolevWeight σ) (mixedCoeffUncurry (physCompetitorFamily u β))
      ≤ ENNReal.ofReal (physFamilySizeConst d n * physHkEllNorm K L u ^ 2) := by
  have hnu0 : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  have hbase := weightedCoeffSq_physMomentCoeff_le hn hσn hu hper hβ hslack
  rw [mixedCoeffUncurry_physCompetitorFamily, weightedCoeffSq_smul, ← ofReal_norm_eq_enorm,
    norm_physFamilyScale]
  have hstep : ENNReal.ofReal (fourierModeNormalization d) ^ 2
      * weightedCoeffSq (sobolevWeight σ) (mixedCoeffUncurry (physMomentCoeff u β))
      ≤ ENNReal.ofReal (fourierModeNormalization d) ^ 2
        * ENNReal.ofReal (physCoeffSizeConst d n * physHkEllNorm K L u ^ 2) :=
    mul_le_mul' le_rfl hbase
  refine hstep.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow hnu0, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    fourierModeNormalization_sq_mul_physCoeffSizeConst]

/-- **Blueprint item 19.22 — the `hfin` field.** -/
theorem weightedCoeffSq_physCompetitorFamily_ne_top {K L n : ℕ} (hn : n ≤ K) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ)) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    weightedCoeffSq (sobolevWeight σ) (mixedCoeffUncurry (physCompetitorFamily u β)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (weightedCoeffSq_physCompetitorFamily_le hn hσn hu hper hβ hslack)

/-- **Blueprint item 19.21 — the `hL2` field.** -/
theorem integrable_sq_weighted_physCompetitorFamily {K L n : ℕ} (hn : n ≤ K) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ)) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i))
    (k : LatticeVec d) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight σ 0 0 k xi * ‖physCompetitorFamily u β k xi‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hbase := integrable_sq_weighted_physMomentCoeff hn hσn hu hper hβ hslack k
  have hfun : (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight σ 0 0 k xi * ‖physCompetitorFamily u β k xi‖) ^ 2)
      = fun xi : EuclideanSpace ℝ (Fin d) =>
        fourierModeNormalization d ^ 2
          * (sobolevGevreyWeight σ 0 0 k xi * ‖physMomentCoeff u β k xi‖) ^ 2 := by
    funext xi
    have hval : physCompetitorFamily u β k xi
        = physFamilyScale d β * physMomentCoeff u β k xi := by
      rw [physCompetitorFamily, physFamilyScale]
    rw [hval, norm_mul, norm_physFamilyScale]
    ring
  rw [hfun]
  exact hbase.const_mul _

/-- The single-moment `L²` norm of the family. -/
theorem sobolevNormQ_physCompetitorFamily_le {K L n : ℕ} (hn : n ≤ K) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ)) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    sobolevNormQ σ (mixedCoeffUncurry (physCompetitorFamily u β))
      ≤ Real.sqrt (physFamilySizeConst d n) * physHkEllNorm K L u := by
  have hN0 : (0 : ℝ) ≤ physHkEllNorm K L u := physHkEllNorm_nonneg K L u
  have hC0 : (0 : ℝ) ≤ physFamilySizeConst d n := physFamilySizeConst_nonneg d n
  have hle := weightedCoeffSq_physCompetitorFamily_le hn hσn hu hper hβ hslack
  have htoReal : (weightedCoeffSq (sobolevWeight σ)
      (mixedCoeffUncurry (physCompetitorFamily u β))).toReal
      ≤ physFamilySizeConst d n * physHkEllNorm K L u ^ 2 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (le_of_eq ?_)
    exact ENNReal.toReal_ofReal (by positivity)
  rw [sobolevNormQ]
  calc Real.sqrt (weightedCoeffSq (sobolevWeight σ)
        (mixedCoeffUncurry (physCompetitorFamily u β))).toReal
      ≤ Real.sqrt (physFamilySizeConst d n * physHkEllNorm K L u ^ 2) :=
        Real.sqrt_le_sqrt htoReal
    _ = Real.sqrt (physFamilySizeConst d n) * physHkEllNorm K L u := by
        rw [Real.sqrt_mul hC0, Real.sqrt_sq hN0]

/-- **The time-frozen half of blueprint item 19.23 — the `hbound` field at one time.**

    xmidNorm P q₀ (physCompetitorFamily u) ≤ #{|α| ≤ ⌊m⌋}·√(physFamilySizeConst d n)·‖u‖_{H^K_L} .

The constant depends on `d`, `n` and `P` alone; the time enters only through `‖u‖_{H^K_L}`, which
is where the source's continuity-in-time hypothesis is spent by the caller. -/
theorem xmidNorm_physCompetitorFamily_le {K L n : ℕ} (hn : n ≤ K) (P : LDParameters d) {q0 : ℝ}
    (hσn : pmidOf q0 d ≤ (n : ℝ)) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hdeg : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m), (∑ i, β i) ≤ L)
    (hslack : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m), d < 2 * (L - ∑ i, β i)) :
    xmidNorm P q0 (fun β => mixedCoeffUncurry (physCompetitorFamily u β))
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
        * (Real.sqrt (physFamilySizeConst d n) * physHkEllNorm K L u) := by
  classical
  rw [xmidNorm, xlowNorm]
  calc (∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ (pmidOf q0 d) (mixedCoeffUncurry (physCompetitorFamily u β)))
      ≤ ∑ _β ∈ multiIndexLeDeg d (Nat.floor P.m),
          Real.sqrt (physFamilySizeConst d n) * physHkEllNorm K L u :=
        Finset.sum_le_sum fun β hβ =>
          sobolevNormQ_physCompetitorFamily_le hn hσn hu hper (hdeg β hβ) (hslack β hβ)
    _ = ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
          * (Real.sqrt (physFamilySizeConst d n) * physHkEllNorm K L u) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The `S3` bundle — blueprint item 19.20 -/

/-- **Blueprint item 19.20 — `hS3` and `hS3mid`, at a variable weight order.**

    S3RegX q ( ⟨k,·⟩^{σ − (d+1)} · physCompetitorFamily u 0 k (·) ) ,

from the fibrewise `L²` control at the **higher** order `σ`.  The whole bundle is
`FieldTrace.s3RegX_flat_of_fibre_L2`; the four inputs are the landed items 19.29 (`hvel`), 19.19
(`hareg`), 19.17 (`hmeas`) and this module's own `hL2`.  Instantiate at `σ = pmidOf q₀ d` for
`hS3` and at `σ = pmidOf (pmidOf q₀ d) d` for `hS3mid`.

Regime: every `d`, `K`, `L`, `q ≤ n ≤ K` with the two moment budgets; every real `σ ≤ n`. -/
theorem s3RegX_physCompetitorFamily {K L n q : ℕ} (hn : n ≤ K) {σ : ℝ} (hσn : σ ≤ (n : ℝ))
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hqL : q + 1 ≤ L) (hqslack : d < 2 * (L - (q + 1)))
    (k : LatticeVec d)
    (hareg : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞)
      (fun ζ : X d => physCompetitorFamily u 0 k (xToEuclidean ζ)))
    (hdeg : ∀ β ∈ multiIndexLeDeg d q, (∑ i, β i) ≤ L)
    (hslack : ∀ β ∈ multiIndexLeDeg d q, d < 2 * (L - ∑ i, β i)) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (σ - ((d : ℝ) + 1)) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * physCompetitorFamily u 0 k (xToEuclidean ζ)) := by
  classical
  refine s3RegX_flat_of_fibre_L2 (sig := σ) q (physCompetitorFamily u)
    (isVelocityMomentFamilyOn_physCompetitorFamily hu hqL hqslack) k hareg ?_ ?_
  · intro β hβ
    have hmeas := aestronglyMeasurable_physMomentCoeff_fibre (hdeg β hβ) (hslack β hβ) hu k
    have hfun : physCompetitorFamily u β k
        = fun xi : EuclideanSpace ℝ (Fin d) =>
          physFamilyScale d β * physMomentCoeff u β k xi := by
      funext xi
      rw [physCompetitorFamily, physFamilyScale]
    rw [hfun]
    exact hmeas.const_mul _
  · intro β hβ
    exact integrable_sq_weighted_physCompetitorFamily hn hσn hu hper (hdeg β hβ) (hslack β hβ) k

end

end Limit

end LandauDamping
