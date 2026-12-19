import LandauDamping.Base.GevreySymbol.MomentSupBundle
import LandauDamping.Limit.Domination
import LandauDamping.Limit.EpsilonLimit.PointwiseGevrey.Fibre
import LandauDamping.Limit.Existence.Barrier.L2Class

/-!
# The fibre `S3` bundle from `L²` alone — `RegClass.hS3` and `hS3mid` are not assumptions

`FieldTrace.s3RegX_weightMul_of_fibre_bounds` builds the order-`⌊m⌋` Sobolev bundle of a weighted
zeroth fibre from four inputs: the velocity-moment naming equations, smoothness of the **bare**
fibre, and `L¹` **and** `L²` control of the weighted moment fibres.  Three of the four are already
class data or construction output; only the `L¹` half is new, and on `ℝ^d` it does not follow from
`L²`.

**The gap is exactly one Cauchy–Schwarz order `d + 1`,** and the intermediate order
`p_mid := q_0 + d + 1` (`eq:P15-pmid`) is exactly that far above `q_0`.  Writing

    ⟨k,η⟩^{q₀}·‖a_α(k,η)‖  =  ⟨k,η⟩^{-(d+1)} · ⟨k,η⟩^{p_mid}·‖a_α(k,η)‖ ,

both factors are in `L²_η` — the first because `d < d + 1`
(`Limit.integrable_mixedBracket_rpow_neg`), the second because it is `RegClass.hL2` verbatim.  So

* **`RegClass.hS3` costs nothing at all**: it is `hL2` plus the naming equations plus `hareg`;
* **`RegClass.hS3mid` costs one named side condition**, `Limit.s3Admissible`, because the same
  argument at the weight `⟨k,η⟩^{p_mid}` needs `L²` at order `p_mid + d + 1`, which the Gevrey
  finiteness `RegClass.hfin`'s second conjunct supplies exactly when `p_mid + d + 1 ≤ σ + 1`.

This is correction (3″) of `MATH-R8-epsilonlimitsetup-uniform-regclass`, on the second of the two
routes the register prices — the one that needs **no** `S3RegX` multiplier lemma.

## What moved here

`Limit.sobolevGevreyWeight_sub_eq`, `Limit.memLp_mixedBracket_rpow_neg_succ`,
`Limit.integrable_gevreyFibre_sq_sub`, `Limit.integrable_gevreyFibre_sub` and
`Limit.sqrt_integral_gevreyFibre_sub_le` were stated in
`Limit/EpsilonLimit/PointwiseGevrey/Regularized.lean`, which is downstream of the class layer.
They are unchanged; that module now imports them from here.

## Interval and regime

Nothing here is time-dependent: every statement is at a frozen coefficient family and a frozen
lattice mode.  The weights are the bare Sobolev ones `Ψ_{r,0,0} = ⟨k,η⟩^r`, except in
`Limit.integrable_flatFibre_sq_of_gevrey_ne_top`, whose hypothesis is at the genuine Gevrey weight
`Ψ_{σ+1,λ(t),s}` at a frozen time `t`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Splitting one Cauchy–Schwarz order off a Sobolev–Gevrey weight -/

/-- Splitting one Sobolev order off a Sobolev–Gevrey weight is multiplication by a pure bracket
power: `Ψ_{σ−b,λ,s} = ⟨k,η⟩^{−b}·Ψ_{σ,λ,s}`.  The Gevrey factor is untouched. -/
theorem sobolevGevreyWeight_sub_eq (sig b lam s : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (sig - b) lam s k eta
      = mixedBracket k eta ^ (-b) * sobolevGevreyWeight sig lam s k eta := by
  rw [sobolevGevreyWeight, sobolevGevreyWeight, ← mul_assoc,
    ← Real.rpow_add (mixedBracket_pos k eta)]
  ring_nf

/-- `⟨k,·⟩^{-(d+1)} ∈ L²(ℝ^d)`, at every lattice mode.  This is the factor the `L¹` half of the
`S3` bundle is bought with, and `d < d + 1` is exactly its threshold. -/
theorem memLp_mixedBracket_rpow_neg_succ (k : LatticeVec d) :
    MemLp (fun eta : EuclideanSpace ℝ (Fin d) => mixedBracket k eta ^ (-((d : ℝ) + 1))) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous
      (fun eta : EuclideanSpace ℝ (Fin d) => mixedBracket k eta ^ (-((d : ℝ) + 1))) :=
    (continuous_mixedBracket k).rpow_const fun eta => Or.inl (mixedBracket_pos k eta).ne'
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hEq : ∀ eta : EuclideanSpace ℝ (Fin d),
      ‖mixedBracket k eta ^ (-((d : ℝ) + 1))‖ ^ 2
        = mixedBracket k eta ^ (-(2 * ((d : ℝ) + 1))) := by
    intro eta
    rw [Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast (mixedBracket k eta ^ (-((d : ℝ) + 1))) 2,
      ← Real.rpow_mul (mixedBracket_pos k eta).le]
    congr 1
    push_cast
    ring
  exact (integrable_mixedBracket_rpow_neg (q0 := (d : ℝ) + 1) (by linarith) k).congr
    (Filter.Eventually.of_forall fun eta => (hEq eta).symm)

/-! ## The two fibre transfers, from order `σ` down to order `σ − (d+1)` -/

/-- The weighted fibre at the **reduced** order is in `L²`, because the reduced weight is
pointwise dominated by the full one (`⟨k,η⟩ ≥ 1`). -/
theorem integrable_gevreyFibre_sq_sub {sig lam s : ℝ} (k : LatticeVec d)
    (b : MixedCoeffField d d)
    (hmeas : AEStronglyMeasurable (b k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2 : Integrable
      (fun xi : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight sig lam s k xi * ‖b k xi‖) ^ 2)) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi * ‖b k xi‖) ^ 2) := by
  have hWc : Continuous
      (fun xi : EuclideanSpace ℝ (Fin d) =>
        sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi) :=
    (contDiff_sobolevGevreyWeight lam s (sig - ((d : ℝ) + 1)) k).continuous
  have hmeas2 : AEStronglyMeasurable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi * ‖b k xi‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((hWc.aestronglyMeasurable).mul hmeas.norm).pow 2
  refine Integrable.mono' hL2 hmeas2 ?_
  filter_upwards with xi
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hmono : sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi
      ≤ sobolevGevreyWeight sig lam s k xi :=
    sobolevGevreyWeight_mono_sigma (by linarith) lam s k xi
  have h0 : (0 : ℝ) ≤ sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi :=
    sobolevGevreyWeight_nonneg _ _ _ _ _
  gcongr

/-- **The `L¹` half, bought by Cauchy–Schwarz.**  The weighted fibre at the reduced order
`σ − (d+1)` is integrable, because it is the product of the two `L²` functions
`⟨k,·⟩^{-(d+1)}` and `Ψ_{σ,λ,s}(k,·)·‖b(k,·)‖`.

This is the hypothesis no class field carries directly, and the reason every use of the `S3`
bundle is run one full order `d + 1` below the `L²` datum it is built from. -/
theorem integrable_gevreyFibre_sub {sig lam s : ℝ} (k : LatticeVec d)
    (b : MixedCoeffField d d)
    (hmeas : AEStronglyMeasurable (b k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2 : Integrable
      (fun xi : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight sig lam s k xi * ‖b k xi‖) ^ 2)) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi * ‖b k xi‖) := by
  have hWc : Continuous
      (fun xi : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight sig lam s k xi) :=
    (contDiff_sobolevGevreyWeight lam s sig k).continuous
  have hgmeas : AEStronglyMeasurable
      (fun xi : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight sig lam s k xi * ‖b k xi‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (hWc.aestronglyMeasurable).mul hmeas.norm
  have hg : MemLp (fun xi : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight sig lam s k xi * ‖b k xi‖) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [memLp_two_iff_integrable_sq_norm hgmeas]
    have hEq : ∀ xi : EuclideanSpace ℝ (Fin d),
        ‖sobolevGevreyWeight sig lam s k xi * ‖b k xi‖‖ ^ 2
          = (sobolevGevreyWeight sig lam s k xi * ‖b k xi‖) ^ 2 := by
      intro xi
      rw [Real.norm_eq_abs, sq_abs]
    exact hL2.congr (Filter.Eventually.of_forall fun xi => (hEq xi).symm)
  have hprod := MemLp.integrable_mul (memLp_mixedBracket_rpow_neg_succ (d := d) k) hg
  refine hprod.congr (Filter.Eventually.of_forall fun xi => ?_)
  rw [Pi.mul_apply, ← mul_assoc, ← sobolevGevreyWeight_sub_eq]

/-- The reduced-order fibre `L²` norm is at most the full-order one. -/
theorem sqrt_integral_gevreyFibre_sub_le {sig lam s : ℝ} (k : LatticeVec d)
    (b : MixedCoeffField d d)
    (hmeas : AEStronglyMeasurable (b k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2 : Integrable
      (fun xi : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight sig lam s k xi * ‖b k xi‖) ^ 2)) :
    Real.sqrt (∫ xi : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi * ‖b k xi‖) ^ 2)
      ≤ Real.sqrt (weightedFibreSq (sobolevGevreyWeight sig lam s) b k) := by
  refine Real.sqrt_le_sqrt ?_
  rw [weightedFibreSq]
  refine integral_mono (integrable_gevreyFibre_sq_sub k b hmeas hL2) hL2 fun xi => ?_
  have hmono : sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi
      ≤ sobolevGevreyWeight sig lam s k xi :=
    sobolevGevreyWeight_mono_sigma (by linarith) lam s k xi
  have h0 : (0 : ℝ) ≤ sobolevGevreyWeight (sig - ((d : ℝ) + 1)) lam s k xi :=
    sobolevGevreyWeight_nonneg _ _ _ _ _
  gcongr

/-! ## The `S3` bundle at a bare Sobolev weight, from `L²` one order `d+1` above -/

/-- **The fibre `S3` bundle from `L²` alone.**

At the bare Sobolev weight `Ψ_{σ−(d+1),0,0} = ⟨k,η⟩^{σ−(d+1)}`, the weighted zeroth fibre carries
the order-`q` Sobolev bundle as soon as every weighted moment fibre of order `≤ q` is in `L²` at
the **higher** order `σ`.  Both halves of `FieldTrace.s3RegX_weightMul_of_fibre_bounds`' fibre
input come from that single `L²` datum: the `L²` half by monotonicity of the weight in its Sobolev
order, and the `L¹` half by Cauchy–Schwarz against `⟨k,·⟩^{-(d+1)}`.

Interval and regime: a frozen coefficient family and a frozen lattice mode; every real `σ`; no
sign condition anywhere.

⚠ `hmeas` is asked **only on the retained range** `|α| ≤ q`, where it is spent; it was stated for
every multi-index until 2026-09-05, which no proof needed and which the `ε`-limit family cannot
supply (`Limit.EpsilonLimitSetup.limitMomentRep` is a `Filter.limUnder` and is a junk value outside
the moment budget).  The weakening is a strict generalization: every prior caller passes
`fun α _ => …`. -/
theorem s3RegX_flat_of_fibre_L2 {sig : ℝ} (q : ℕ)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ)) =
        fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
    (k : LatticeVec d)
    (hsm : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    (hmeas : ∀ α ∈ multiIndexLeDeg d q,
      AEStronglyMeasurable (a α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight sig 0 0 k ξ * ‖a α k ξ‖) ^ 2)) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (sig - ((d : ℝ) + 1)) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) *
        a 0 k (xToEuclidean ζ)) :=
  s3RegX_weightMul_of_fibre_bounds (by norm_num) q a hvel k hsm
    (fun α hα => integrable_gevreyFibre_sub k (a α) (hmeas α hα) (hL2 α hα))
    (fun α hα => integrable_gevreyFibre_sq_sub k (a α) (hmeas α hα) (hL2 α hα))

/-! ## The two `RegClass` fields -/

/-- `p_mid − (d+1) = q_0`: the intermediate order sits exactly one Cauchy–Schwarz order above the
estimate order. -/
theorem pmidOf_sub_succ (q0 : ℝ) (d : ℕ) : pmidOf q0 d - ((d : ℝ) + 1) = q0 := by
  rw [pmidOf]; ring

/-- **`Limit.RegClass.hS3` is a consequence of `RegClass.hL2`, and costs nothing else.**

The `S3` bundle at the estimate weight `⟨k,η⟩^{q₀}` follows from the fibrewise `L²` control at the
intermediate weight `⟨k,η⟩^{p_mid}`, because `p_mid = q₀ + d + 1` is exactly one Cauchy–Schwarz
order above `q₀`.  The two remaining inputs are the velocity-moment naming equations
(`RegProfileSolution.hvel`) and smoothness of the bare zeroth fibre (`RegClass.hareg`).

Interval and regime: a frozen coefficient family and a frozen lattice mode; the retained moment
range `|α| ≤ ⌊m⌋`; every real `q₀`.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem s3RegX_low_of_fibre_L2 (P : LDParameters d) (q0 : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k : LatticeVec d,
      iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ)) =
        fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
    (k : LatticeVec d)
    (hsm : ContDiff ℝ ((Nat.floor P.m + 2 : ℕ) : WithTop ℕ∞)
      (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    (hmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (a α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖a α k ξ‖) ^ 2)) :
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)) := by
  simpa only [pmidOf_sub_succ] using
    s3RegX_flat_of_fibre_L2 (sig := pmidOf q0 d) (Nat.floor P.m) a hvel k hsm
      (fun α _ => hmeas α) hL2

/-- Every bare-Sobolev fibre below the Gevrey order is in `L²`, from the total Gevrey finiteness.

This is `RegClass.hfin`'s second conjunct read fibrewise (`coeffMeasure`'s lattice slot carries
counting measure, so *every* mode, not almost every) and then dominated by
`Limit.sobolevWeight_le_sobolevGevreyWeight`.

Interval and regime: a frozen time `t` and a frozen mode; every Sobolev order `ρ ≤ σ + 1`. -/
theorem integrable_flatFibre_sq_of_gevrey_ne_top (P : LDParameters d) (t : ℝ) {rho : ℝ}
    (hrho : rho ≤ P.sigma + 1) (k : LatticeVec d) (b : MixedCoeffField d d)
    (hmeas : AEStronglyMeasurable (b k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry b) ≠ ⊤) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight rho 0 0 k ξ * ‖b k ξ‖) ^ 2) := by
  have hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖b k ξ‖) ^ 2) :=
    integrable_weightedFibre_of_weightedCoeffSq_ne_top
      (fun k' eta => sobolevGevreyWeight_nonneg _ _ _ k' eta)
      (fun k' =>
        (contDiff_sobolevGevreyWeight (lam P t) P.s (P.sigma + 1) k').continuous.measurable)
      k hmeas hfin
  have hm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight rho 0 0 k ξ * ‖b k ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (((contDiff_sobolevGevreyWeight 0 0 rho k).continuous.aestronglyMeasurable).mul
      hmeas.norm).pow 2
  refine Integrable.mono' hG hm ?_
  filter_upwards with ξ
  have hs : (0 : ℝ) ≤ sobolevGevreyWeight rho 0 0 k ξ * ‖b k ξ‖ :=
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  have hw : sobolevGevreyWeight rho 0 0 k ξ
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ := by
    rw [sobolevGevreyWeight_zero_zero]
    exact sobolevWeight_le_sobolevGevreyWeight P t hrho k ξ
  have hle := mul_le_mul_of_nonneg_right hw (norm_nonneg (b k ξ))
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hs]
  nlinarith

/-- **`Limit.RegClass.hS3mid` is a consequence of `RegClass.hfin`'s Gevrey conjunct**, under the
one named side condition `Limit.s3Admissible`.

The same Cauchy–Schwarz argument as `Limit.s3RegX_low_of_fibre_L2`, run one order higher: the `S3`
bundle at the intermediate weight `⟨k,η⟩^{p_mid}` needs fibrewise `L²` at order `p_mid + d + 1`,
and the Gevrey finiteness supplies every order up to `σ + 1`.  `s3Admissible` is exactly the
inequality `p_mid + d + 1 ≤ σ + 1` (together with `q0Admissible`), and
`Limit.s3Admissible_dPlusOne` discharges it at `q₀ = d + 1` for `d ≤ 7`.

Interval and regime: a frozen time `t` and a frozen mode; the retained moment range `|α| ≤ ⌊m⌋`.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem s3RegX_mid_of_gevrey_fin (P : LDParameters d) {q0 : ℝ} (t : ℝ)
    (hs3 : s3Admissible P q0)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k : LatticeVec d,
      iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ)) =
        fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
    (k : LatticeVec d)
    (hsm : ContDiff ℝ ((Nat.floor P.m + 2 : ℕ) : WithTop ℕ∞)
      (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    (hmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (a α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (a α)) ≠ ⊤) :
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) *
        a 0 k (xToEuclidean ζ)) := by
  have hL2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d + ((d : ℝ) + 1)) 0 0 k ξ * ‖a α k ξ‖) ^ 2) :=
    fun α hα => integrable_flatFibre_sq_of_gevrey_ne_top P t hs3.2 k (a α) (hmeas α) (hfin α hα)
  simpa only [add_sub_cancel_right] using
    s3RegX_flat_of_fibre_L2 (sig := pmidOf q0 d + ((d : ℝ) + 1)) (Nat.floor P.m) a hvel k hsm
      (fun α _ => hmeas α) hL2

end

end Limit

end LandauDamping
