import LandauDamping.Limit.EpsilonLimit.HkmClass.Shift
import LandauDamping.Limit.EpsilonLimit.Field
import LandauDamping.Limit.RegLicence.S3Fibre

/-!
# R9 Stage 1b — the Sobolev sup trace at a **retained moment**, not only at `α = 0`

`Limit.EpsilonLimitSetup.norm_regZeroMoment_sub_le` bounds the *pointwise* zeroth-moment difference
of two regularized profiles by their `X_low` distance.  It is the estimate the whole `ε`-limit
pointwise layer is built on, and it is stated at `α = 0` only.

This module lifts it to every retained index `β`, at the single arithmetic price
`|β| + q ≤ ⌊m⌋` with `d < 2q`.  The mechanism is `HkmClass/Shift.lean`: the `β`-shifted family
`γ ↦ H (β + γ)` is again a velocity-moment family, of order `q`, and its zeroth member is `H β`, so
`FieldTrace.fiber_sup_le_moment_sum_on` applied to *it* is a pointwise bound on `H β`.

## Why the `S3` bundle is not an obstruction at `β ≠ 0`

`RegClass.hS3` is a class field, and it is stated at `α = 0`; there is no field for `α ≠ 0`.  None
is needed.  `Limit/RegLicence/S3Fibre.lean` already records that `hS3` "costs nothing at all" —
it is `RegClass.hL2` at the intermediate order `p_mid = q_0 + d + 1` plus the naming equations plus
smoothness of the bare fibre, the `L¹` half being bought by one Cauchy–Schwarz against
`⟨k,·⟩^{-(d+1)}`.  Every one of those three inputs is available at a shifted index:
`RegClass.hL2` is quantified over *all* retained `α`, the naming equations shift
(`Limit.isVelocityMomentFamilyOn_shift`), and smoothness of the `β`-fibre is
`Limit.contDiff_moment_fibre`.  So `Limit.s3RegX_moment` below is built, not assumed.

## What this is for

Nothing here mentions `ε`.  The statement is about **one** coefficient family, and its two
instances are (i) the difference of two regularized profiles, where the right-hand side is the
`X_low` distance that `Limit.reg_cauchy_uniform` drives to zero, and (ii) a single profile, where it
is the `X_low` size.  Instance (i) is what makes the regularized `β`-th moments uniformly Cauchy in
the scale, hence what lets `HkmClass/MomentRep.lean` choose a pointwise limit at every retained
`β` — the object the naming identity at the `ε` limit is about.

## Interval and regime

No time and no scale: every statement is at a frozen coefficient family.  The Sobolev order is the
low order `q_0 ≥ 0` throughout; the intermediate order `p_mid` appears only as the order of the
`L²` datum the `L¹` half is bought from.  Every lattice mode, every velocity frequency.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The `S3` bundle at a retained moment -/

/-- **The order-`q` Sobolev bundle of the `β`-th weighted fibre**, built from the intermediate-order
`L²` datum exactly as `RegClass.hS3` is built at `β = 0`.

`FieldTrace.s3RegX_weightMul_of_fibre_bounds` is applied to the shifted family `γ ↦ H (β + γ)`,
whose zeroth member is `H β`. -/
theorem s3RegX_moment {Q q : ℕ} {q0 : ℝ} (H : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) H)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => H 0 m (xToEuclidean ζ)))
    (hmeasfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (H α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2mid : ∀ α ∈ multiIndexLeDeg d Q, ∀ k : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖H α k ξ‖) ^ 2))
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Q) (k : LatticeVec d) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * H β k (xToEuclidean ζ)) := by
  have hβmem : β ∈ multiIndexLeDeg d Q := by
    rw [mem_multiIndexLeDeg]
    omega
  have hsm : ContDiff ℝ ∞ (fun ζ : X d => H β k (xToEuclidean ζ)) :=
    contDiff_moment_fibre hvel hareg hβmem k
  have hbundle := s3RegX_flat_of_fibre_L2 (sig := pmidOf q0 d) q (fun γ => H (β + γ))
    (isVelocityMomentFamilyOn_shift hvel hareg hβ) k
    (by simpa using CoordSobolev.contDiff_nat_of_infty hsm (q + 2))
    (fun γ _ => hmeasfib (β + γ) k)
    (fun γ hγ => hL2mid (β + γ) (add_mem_multiIndexLeDeg hβ hγ) k)
  rw [pmidOf_sub_succ] at hbundle
  simpa using hbundle

/-! ## The pointwise bound at a retained moment -/

/-- **The Sobolev sup trace at a retained moment.**

    ‖H_β(k, η)‖  ≤  C_sup(d, q, 0, 0, q₀) · ‖H‖_{X_low} ,     |β| + q ≤ ⌊m⌋ ,  d < 2q .

`Limit.EpsilonLimitSetup.norm_regZeroMoment_sub_le` is the case `β = 0`, `q = ⌊m⌋`.  The right-hand
side is the **full** retained `X_low` norm in both cases: the embedding pays for a pointwise value
at one index with the `L²` fibres of a whole block of indices above it.

Faithfulness: exact (this is `lem:P11-sup` read at a shifted base index; no source label). -/
theorem norm_moment_le_xlowNorm (P : LDParameters d) {q0 : ℝ} (hq0 : 0 ≤ q0)
    {q : ℕ} (hq : d < 2 * q) (H : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) H)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => H 0 m (xToEuclidean ζ)))
    (hmeasfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (H α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2mid : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖H α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (H α)) ≠ ⊤)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖H β k eta‖ ≤ Csup d q 0 0 q0 * xlowNorm P q0 (fun α => mixedCoeffUncurry (H α)) := by
  have hL2low : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k' : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight q0 k' ξ * ‖H α k' ξ‖) ^ 2) := by
    intro α hα k'
    have h := integrable_gevreyFibre_sq_sub (sig := pmidOf q0 d) (lam := 0) (s := 0) k'
      (H α) (hmeasfib α k') (hL2mid α hα k')
    rw [pmidOf_sub_succ] at h
    simpa only [sobolevGevreyWeight_zero_zero] using h
  have htrace := fiber_sup_le_moment_sum_on (mu := 0) (p := 0) (r := q0) q hq
    (le_refl (0 : ℝ)) zero_le_one (fun γ => H (β + γ))
    (isVelocityMomentFamilyOn_shift hvel hareg hβ)
    (fun k' => by
      simpa using s3RegX_moment (q0 := q0) H hvel hareg hmeasfib hL2mid hβ k')
    k
    (fun γ hγ => by
      simpa only [sobolevGevreyWeight_zero_zero] using
        hL2low (β + γ) (add_mem_multiIndexLeDeg hβ hγ) k)
    eta
  simp only [add_zero, sobolevGevreyWeight_zero_zero] at htrace
  have hinj : Set.InjOn (fun γ : Fin d → ℕ => β + γ) ↑(multiIndexLeDeg d q) :=
    fun _ _ _ _ h => add_left_cancel h
  have himg : (multiIndexLeDeg d q).image (fun γ => β + γ)
      ⊆ multiIndexLeDeg d (Nat.floor P.m) := by
    intro α hα
    rw [Finset.mem_image] at hα
    obtain ⟨γ, hγ, hrfl⟩ := hα
    rw [← hrfl]
    exact add_mem_multiIndexLeDeg hβ hγ
  have hsum : ∑ γ ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq q0 (H (β + γ)) k)
      ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (H α)) := by
    have hstep1 : ∑ γ ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq q0 (H (β + γ)) k)
        = ∑ α ∈ (multiIndexLeDeg d q).image (fun γ => β + γ),
            Real.sqrt (fibreSq q0 (H α) k) := by
      rw [Finset.sum_image hinj]
    have hstep2 : ∑ α ∈ (multiIndexLeDeg d q).image (fun γ => β + γ),
          Real.sqrt (fibreSq q0 (H α) k)
        ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), Real.sqrt (fibreSq q0 (H α) k) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Real.sqrt_nonneg _
    have hstep3 : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), Real.sqrt (fibreSq q0 (H α) k)
        ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (H α)) := by
      rw [xlowNorm_def]
      exact Finset.sum_le_sum fun α hα =>
        sqrt_fibreSq_le_sobolevNormQ q0 (H α) k (fun k' => hL2low α hα k') (hfin α hα)
    calc _ = _ := hstep1
      _ ≤ _ := hstep2
      _ ≤ _ := hstep3
  have hone : 1 ≤ sobolevWeight q0 k eta := one_le_sobolevWeight hq0 k eta
  have htrace' : sobolevWeight q0 k eta * ‖H β k eta‖
      ≤ Csup d q 0 0 q0 * ∑ γ ∈ multiIndexLeDeg d q,
          Real.sqrt (fibreSq q0 (H (β + γ)) k) := htrace
  calc ‖H β k eta‖ ≤ sobolevWeight q0 k eta * ‖H β k eta‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hone
    _ ≤ Csup d q 0 0 q0 * ∑ γ ∈ multiIndexLeDeg d q,
          Real.sqrt (fibreSq q0 (H (β + γ)) k) := htrace'
    _ ≤ Csup d q 0 0 q0 * xlowNorm P q0 (fun α => mixedCoeffUncurry (H α)) :=
        mul_le_mul_of_nonneg_left hsum (Csup_pos d q hq 0 0 q0).le

end

end Limit

end LandauDamping
