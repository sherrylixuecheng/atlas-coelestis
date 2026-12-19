import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentRep
import LandauDamping.Limit.EpsilonLimit.PointwiseGevrey
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Decay

/-!
# R9 Stage 1e — the joint Gevrey decay of **every** retained limiting moment

`Limit/EpsilonLimit/PointwiseGevrey.lean` runs the Sobolev sup embedding at the genuine Gevrey
parameters `(μ, p, r) = (λ(t), s, σ − d)` and gets

    ‖â₀(t, k, η)‖  ≤  C(t)·e^{−λ(t)·⟨k,η⟩^s} ,      C(t) = gevreySupConst d P t M ,

at the `ε`-limit representative — but only at the **zeroth** moment, because
`FieldTrace.fiber_sup_le_moment_sum_on` bounds a family's zeroth member.

`HkmClass/Shift.lean` removes that restriction: the `β`-shifted family `γ ↦ a (β + γ)` is again a
velocity-moment family, of order `q`, and its zeroth member is `a β`.  Running the *same* Gevrey
embedding on the shifted family gives the same joint decay at every retained `β`, at the single
arithmetic price `|β| + q ≤ ⌊m⌋` with `d < 2q` — exactly the budget `HkmClass/MomentTrace.lean`
pays for the flat trace.

## Why this is the piece the "free corollary" intuition is right about

`MATH-R9-limit-class-membership` records that class membership at the `ε` limit is *not* free,
because the naming identity needs `η`-regularity and a decay bound supplies none.  That objection
is about item (i), which had to be proved (`HkmClass/Naming.lean`).  It does **not** apply here:
the `L²`/finiteness data of the class are pure *size* statements, and size is exactly what a
pointwise Gevrey bound gives.  `HkmClass/MomentL2.lean` spends this module's conclusion on them.

## Nothing is lost in the scale

The right-hand side `gevreyMomentSupConst d P q t M` does not mention `ε`, so the bound passes to
the pointwise limit `EpsilonLimitSetup.limitMomentRep` unchanged — the same one-line mechanism as
`EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le`, and for the same reason (a bound holding at every
`ε` at a fixed `(k, η)` holds at the limit at that `(k, η)`).

## Interval and regime

Every horizon time `t ∈ [0, T]`, every scale `ε > 0`, every lattice mode, every velocity frequency,
at every retained multi-index `β` with `|β| + q ≤ ⌊P.m⌋` and `d < 2q`.  The Sobolev order at which
the embedding is run is the reduced `gevreySupOrder d P = σ − d`, one Cauchy–Schwarz order `d + 1`
below the order `σ + 1` at which `RegClass` holds Gevrey `L²` control; the Gevrey rate is `λ(t)` at
the exponent `P.s ∈ (1/3, 1)`, never the analytic endpoint.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox Set

open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-! ## The amplitude at a retained moment -/

/-- **The amplitude of the Gevrey pointwise bound at a retained moment**: the sup-embedding
constant at the genuine Gevrey parameters `(μ, p, r) = (λ(t), s, σ − d)` and at the *trace order*
`q`, times the `ε`-uniform energy budget `M`.

`Limit.gevreySupConst` is the case `q = ⌊P.m⌋`; the trace order is a parameter here because the
moment budget `|β| + q ≤ ⌊P.m⌋` forces `q` down as `|β|` grows. -/
def gevreyMomentSupConst (d : ℕ) (P : LDParameters d) (q : ℕ) (t M : ℝ) : ℝ :=
  Csup d q (lam P t) P.s (gevreySupOrder d P) * M

theorem gevreyMomentSupConst_nonneg (d : ℕ) (P : LDParameters d) {q : ℕ} (hq : d < 2 * q)
    (t : ℝ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ gevreyMomentSupConst d P q t M :=
  mul_nonneg (Csup_pos d q hq (lam P t) P.s (gevreySupOrder d P)).le hM

/-! ## The `S3` bundle at the Gevrey weight, at a retained moment -/

/-- **The Gevrey-weighted `S3` bundle of the `β`-th fibre of a regularized profile.**

`EpsilonLimitSetup.s3RegX_gevrey` is the case `β = 0`, `q = ⌊P.m⌋`.  The proof is the same
`FieldTrace.s3RegX_weightMul_of_fibre_bounds`, applied to the shifted family
`γ ↦ â^ε_{β+γ}` — whose naming equations are `Limit.isVelocityMomentFamilyOn_shift`, whose zeroth
fibre is smooth by `Limit.contDiff_moment_fibre`, and whose `L¹`/`L²` fibre data are
`RegClass.hfin`'s Gevrey conjunct read one Cauchy–Schwarz order down.

Faithfulness: exact (`lem:P15-field` Step 1 read at a shifted base index; no source label). -/
theorem EpsilonLimitSetup.s3RegX_gevrey_moment {P : LDParameters d} (D : EpsilonLimitSetup P)
    {eps : ℝ} (heps : 0 < eps) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) {q : ℕ} {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d) :
    S3RegX q (fun zeta : X d =>
      ((sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k (xToEuclidean zeta) : ℝ) : ℂ)
        * (D.S eps).a t beta k (xToEuclidean zeta)) := by
  have hC := D.C eps heps
  have hs1 : P.s ≤ 1 := le_of_lt (lt_of_lt_of_le P.hs P.hsstar)
  have hbetamem : beta ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg]; omega
  have hsm : ContDiff ℝ ∞ (fun zeta : X d => (D.S eps).a t beta k (xToEuclidean zeta)) :=
    contDiff_moment_fibre ((D.S eps).hvel t) (hC.hareg t ht) hbetamem k
  have hbundle := s3RegX_weightMul_of_fibre_bounds (mu := lam P t) (p := P.s)
    (r := P.sigma + 1 - ((d : ℝ) + 1)) hs1 q (fun gamma => (D.S eps).a t (beta + gamma))
    (isVelocityMomentFamilyOn_shift ((D.S eps).hvel t) (hC.hareg t ht) hbeta)
    k (by simpa using CoordSobolev.contDiff_nat_of_infty hsm (q + 2))
    (fun gamma hgamma => integrable_gevreyFibre_sub k ((D.S eps).a t (beta + gamma))
      (hC.hmeasfib t ht (beta + gamma) k)
      (D.integrable_gevreyFibre_sq heps t ht k (add_mem_multiIndexLeDeg hbeta hgamma)))
    (fun gamma hgamma => integrable_gevreyFibre_sq_sub k ((D.S eps).a t (beta + gamma))
      (hC.hmeasfib t ht (beta + gamma) k)
      (D.integrable_gevreyFibre_sq heps t ht k (add_mem_multiIndexLeDeg hbeta hgamma)))
  rw [gevreySupOrder_eq_sub]
  simpa using hbundle

/-! ## The Gevrey-weighted sup bound at a retained moment -/

/-- **The Gevrey-weighted sup bound at a retained moment of the regularized profiles, uniformly in
the scale.**

    ⟨k,η⟩^{σ−d}·e^{λ(t)⟨k,η⟩^s}·‖â^ε_β(t,k,η)‖  ≤  C_sup(d,q,λ(t),s,σ−d)·M ,
    |β| + q ≤ ⌊m⌋ ,  d < 2q .

`EpsilonLimitSetup.gevreyWeight_mul_norm_regZeroMoment_le` is the case `β = 0`, `q = ⌊P.m⌋`.  The
right-hand side does not mention `ε` — the uniformity the passage to the limit needs.

Faithfulness: exact (the landed Gevrey sup embedding read at a shifted base index; no source
label). -/
theorem EpsilonLimitSetup.gevreyWeight_mul_norm_regMoment_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k eta
        * ‖(D.S eps).a t beta k eta‖
      ≤ gevreyMomentSupConst d P q t D.M := by
  classical
  have hC := D.C eps heps
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hs1 : P.s ≤ 1 := le_of_lt (lt_of_lt_of_le P.hs P.hsstar)
  have hsub := gevreySupOrder_eq_sub P
  have hL2gev : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k xi
          * ‖(D.S eps).a t alpha k xi‖) ^ 2) := by
    intro alpha halpha
    rw [hsub]
    exact integrable_gevreyFibre_sq_sub k ((D.S eps).a t alpha) (hC.hmeasfib t htI alpha k)
      (D.integrable_gevreyFibre_sq heps t htI k halpha)
  have hemb := fiber_sup_le_moment_sum_on (mu := lam P t) (p := P.s)
    (r := gevreySupOrder d P) q hq (lam_pos P t).le hs1
    (fun gamma => (D.S eps).a t (beta + gamma))
    (isVelocityMomentFamilyOn_shift ((D.S eps).hvel t) (hC.hareg t htI) hbeta)
    (fun k' => by simpa using D.s3RegX_gevrey_moment heps t htI hbeta k')
    k
    (fun gamma hgamma => hL2gev (beta + gamma) (add_mem_multiIndexLeDeg hbeta hgamma))
    eta
  simp only [add_zero] at hemb
  have hinj : Set.InjOn (fun gamma : Fin d → ℕ => beta + gamma) ↑(multiIndexLeDeg d q) :=
    fun _ _ _ _ h => add_left_cancel h
  have himg : (multiIndexLeDeg d q).image (fun gamma => beta + gamma)
      ⊆ multiIndexLeDeg d (Nat.floor P.m) := by
    intro alpha halpha
    rw [Finset.mem_image] at halpha
    obtain ⟨gamma, hgamma, hrfl⟩ := halpha
    rw [← hrfl]
    exact add_mem_multiIndexLeDeg hbeta hgamma
  have hsum : ∑ gamma ∈ multiIndexLeDeg d q, Real.sqrt (∫ xi : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k xi
          * ‖(D.S eps).a t (beta + gamma) k xi‖) ^ 2) ≤ D.M := by
    have hstep1 : ∑ gamma ∈ multiIndexLeDeg d q, Real.sqrt (∫ xi : EuclideanSpace ℝ (Fin d),
          (sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k xi
            * ‖(D.S eps).a t (beta + gamma) k xi‖) ^ 2)
        = ∑ alpha ∈ (multiIndexLeDeg d q).image (fun gamma => beta + gamma),
            Real.sqrt (∫ xi : EuclideanSpace ℝ (Fin d),
              (sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k xi
                * ‖(D.S eps).a t alpha k xi‖) ^ 2) := by
      rw [Finset.sum_image hinj]
    rw [hstep1]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg himg
      fun _ _ _ => Real.sqrt_nonneg _) ?_
    refine le_trans (Finset.sum_le_sum fun alpha halpha => ?_) (hC.hener t ht)
    rw [hsub]
    exact (sqrt_integral_gevreyFibre_sub_le k ((D.S eps).a t alpha) (hC.hmeasfib t htI alpha k)
      (D.integrable_gevreyFibre_sq heps t htI k halpha)).trans
      (D.sqrt_gevreyFibreSq_le heps t htI k halpha)
  refine hemb.trans ?_
  exact mul_le_mul_of_nonneg_left hsum
    (Csup_pos d q hq (lam P t) P.s (gevreySupOrder d P)).le

/-- **The Gevrey pointwise decay of the regularized `β`-th moments, uniformly in the scale.**

    ‖â^ε_β(t,k,η)‖  ≤  C·e^{−λ(t)⟨k,η⟩^s} ,     C = gevreyMomentSupConst d P q t M .

The polynomial factor `⟨k,η⟩^{−(σ−d)}` is discarded against `1`, exactly as at `β = 0`.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitSetup.norm_regMoment_gevrey_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ}
    (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(D.S eps).a t beta k eta‖
      ≤ gevreyMomentSupConst d P q t D.M
          * Real.exp (-(lam P t * mixedBracket k eta ^ P.s)) := by
  have hbr : (1 : ℝ) ≤ mixedBracket k eta ^ gevreySupOrder d P :=
    one_le_mixedBracket_rpow (gevreySupOrder_pos P).le k eta
  have hexp : (0 : ℝ) < Real.exp (lam P t * mixedBracket k eta ^ P.s) := Real.exp_pos _
  have hkey : Real.exp (lam P t * mixedBracket k eta ^ P.s) * ‖(D.S eps).a t beta k eta‖
      ≤ gevreyMomentSupConst d P q t D.M := by
    refine le_trans ?_ (D.gevreyWeight_mul_norm_regMoment_le heps ht hq hbeta k eta)
    rw [sobolevGevreyWeight]
    have hpos : (0 : ℝ) ≤ Real.exp (lam P t * mixedBracket k eta ^ P.s)
        * ‖(D.S eps).a t beta k eta‖ := by positivity
    calc Real.exp (lam P t * mixedBracket k eta ^ P.s) * ‖(D.S eps).a t beta k eta‖
        = 1 * (Real.exp (lam P t * mixedBracket k eta ^ P.s)
            * ‖(D.S eps).a t beta k eta‖) := (one_mul _).symm
      _ ≤ mixedBracket k eta ^ gevreySupOrder d P
            * (Real.exp (lam P t * mixedBracket k eta ^ P.s)
              * ‖(D.S eps).a t beta k eta‖) := mul_le_mul_of_nonneg_right hbr hpos
      _ = mixedBracket k eta ^ gevreySupOrder d P
            * Real.exp (lam P t * mixedBracket k eta ^ P.s)
            * ‖(D.S eps).a t beta k eta‖ := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
  calc ‖(D.S eps).a t beta k eta‖ * Real.exp (lam P t * mixedBracket k eta ^ P.s)
      = Real.exp (lam P t * mixedBracket k eta ^ P.s) * ‖(D.S eps).a t beta k eta‖ :=
        mul_comm _ _
    _ ≤ gevreyMomentSupConst d P q t D.M := hkey

/-! ## Passing to the `ε` limit -/

/-- **The Gevrey-weighted sup bound at the limiting `β`-th moment.**  The `ε`-uniform bound passed
through the pointwise convergence `EpsilonLimitSetup.regMoment_tendsto_limitMomentRep`; the weight
is a constant in the scale, so nothing is lost.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitSetup.gevreyWeight_mul_norm_limitMomentRep_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k eta
        * ‖D.limitMomentRep beta t k eta‖
      ≤ gevreyMomentSupConst d P q t D.M := by
  have htend : Tendsto (fun eps => sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k eta
      * ‖(D.S eps).a t beta k eta‖) (𝓝[Set.Ioi 0] 0)
      (𝓝 (sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k eta
        * ‖D.limitMomentRep beta t k eta‖)) :=
    tendsto_const_nhds.mul (D.regMoment_tendsto_limitMomentRep hq ht hbeta k eta).norm
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact D.gevreyWeight_mul_norm_regMoment_le heps ht hq hbeta k eta

/-- **The joint Gevrey decay of every retained limiting moment.**

    ‖â_β(t, k, η)‖  ≤  C·e^{−λ(t)·⟨k,η⟩^s} ,     C = gevreyMomentSupConst d P q t M ,

at every horizon time, every lattice mode and every velocity frequency, for every retained `β` with
`|β| + q ≤ ⌊P.m⌋` and `d < 2q`.

`EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le` is the case `β = 0` (with `q = ⌊P.m⌋`, where the
constant is the landed `gevreySupConst`).  Since `⟨k,η⟩` is **joint**, this single inequality
carries both the lattice summability and the velocity integrability that the class's `L²` and
finiteness data need.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitSetup.norm_limitMomentRep_gevrey_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖D.limitMomentRep beta t k eta‖
      ≤ gevreyMomentSupConst d P q t D.M
          * Real.exp (-(lam P t * mixedBracket k eta ^ P.s)) := by
  refine le_of_tendsto (D.regMoment_tendsto_limitMomentRep hq ht hbeta k eta).norm ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact D.norm_regMoment_gevrey_le heps ht hq hbeta k eta

/-- **Every retained limiting moment is a member of the joint Gevrey decay class.**

`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep` at a retained base index: the three analytic
fields are `Limit.lam_pos`, `LDParameters.hs_lo`, the fibre continuity
`EpsilonLimitSetup.continuous_limitMomentRep_freq` and the bound above.

Faithfulness: exact (an implication between landed statements; no source label). -/
theorem EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) :
    HasMixedGevreyDecay (D.limitMomentRep beta t) (gevreyMomentSupConst d P q t D.M)
      (lam P t) P.s where
  lam_pos := lam_pos P t
  s_pos := by have := P.hs_lo; linarith
  fiber_cont := fun k => D.continuous_limitMomentRep_freq hq ht hbeta k
  norm_le := fun k eta => D.norm_limitMomentRep_gevrey_le ht hq hbeta k eta

end

end Limit

end LandauDamping
