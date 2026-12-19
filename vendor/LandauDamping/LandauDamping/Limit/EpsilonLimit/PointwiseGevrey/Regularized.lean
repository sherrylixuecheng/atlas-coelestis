import LandauDamping.Base.GevreySymbol.MomentSupBundle
import LandauDamping.Limit.EpsilonLimit.PointwiseGevrey.Fibre
import LandauDamping.Limit.EpsilonLimit.PointwiseRep
import LandauDamping.Limit.RegLicence.S3Fibre

/-!
# R8 Stage 1b — the Gevrey-weighted sup embedding at the regularized profiles

This module runs `FieldTrace.fiber_sup_le_moment_sum_on` at the **genuine Gevrey parameters**

    μ = λ(t),   p = s,   r = σ − d

on the `ε`-indexed regularized zeroth velocity moments, uniformly in the scale.  The landed use of
that embedding in this subtree (`EpsilonLimitSetup.norm_regZeroMoment_le`,
`Limit/EpsilonLimit/PointwiseShear.lean`) is at `μ = p = 0`, where the weight is `⟨k,η⟩^{q₀}` on
both sides and dividing out leaves a **flat** sup with no decay in `k` or `η`.  Here the weight is
the project's own Gevrey weight, so dividing out leaves genuine joint decay — the content of the
deferral `MATH-R8-limitCoeffRep-pointwise-decay`.

## Why the Sobolev order drops by `d + 1`

`RegClass` carries Gevrey control at order `σ + 1` and nowhere else: `hfin`'s second conjunct
(finiteness of `weightedCoeffSq Ψ_{σ+1,λ(t),s}`) and `hener` (the `ε`-uniform energy budget
`∑_{|α| ≤ ⌊m⌋} gevreyNormB ≤ M`).  Both are `L²` statements.  The `S3` bundle the embedding needs
also wants each weighted moment fibre in **`L¹`** (`FieldTrace.s3RegX_weightMul_of_fibre_bounds`),
and `L²` does not give `L¹` on `ℝ^d`.  The gap is paid by Cauchy–Schwarz against
`⟨k,η⟩^{-(d+1)}`, which is square-integrable exactly because `d < d + 1`
(`Limit.integrable_mixedBracket_rpow_neg`).  So the embedding is run one full order `d + 1` below
the energy's own, at

    gevreySupOrder d P = σ − d ,

which is still positive by a wide margin (`LDParameters.hsigma` puts `σ` above `b + d + 10` and
`LDParameters.hb` puts `b` above `6`, so `σ − d > 16`).  Nothing downstream needs the polynomial
factor `⟨k,η⟩^{-(σ-d)}`; it is discarded against `1` to leave the exponential, which is what the
reconstruction consumes.

## Interval and regime

Every horizon time `t ∈ [0, T]`, every scale `ε > 0`, every lattice mode `k`, every velocity
frequency `η`.  The constant `gevreySupConst d P t M` depends on the time only through the Gevrey
radius `λ(t)` inside `C_sup`, and **not** on the scale — the uniformity the passage to the limit
needs.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

noncomputable section

variable {d : ℕ}

/-! ## The reduced Sobolev order, and the weight factorization -/

/-- **The Sobolev order at which the Gevrey sup embedding is run**: `σ − d`, one Cauchy–Schwarz
order `d + 1` below the order `σ + 1` at which `RegClass` holds Gevrey `L²` control. -/
def gevreySupOrder (d : ℕ) (P : LDParameters d) : ℝ := P.sigma - (d : ℝ)

theorem gevreySupOrder_pos (P : LDParameters d) : 0 < gevreySupOrder d P := by
  have h1 := P.hsigma
  have h2 := P.hb
  rw [gevreySupOrder]
  linarith

theorem gevreySupOrder_eq_sub (P : LDParameters d) :
    gevreySupOrder d P = (P.sigma + 1) - ((d : ℝ) + 1) := by
  rw [gevreySupOrder]; ring

/-! ## The class-level fibre data at the Gevrey weight

The order-descent machinery this section runs on — `Limit.sobolevGevreyWeight_sub_eq`,
`Limit.memLp_mixedBracket_rpow_neg_succ`, `Limit.integrable_gevreyFibre_sq_sub`,
`Limit.integrable_gevreyFibre_sub` and `Limit.sqrt_integral_gevreyFibre_sub_le` — now lives in
`Limit/RegLicence/S3Fibre.lean`, where the class layer can reach it. -/

/-- The Gevrey weight of a `LDParameters` at a time is nonnegative-weighted and measurable — the
two side conditions `Limit.integrable_weightedFibre_of_weightedCoeffSq_ne_top` asks for. -/
theorem measurable_gevreyWeight (sig lam s : ℝ) (k : LatticeVec d) :
    Measurable (sobolevGevreyWeight (d := d) (n := d) sig lam s k) :=
  (contDiff_sobolevGevreyWeight lam s sig k).continuous.measurable

/-- **The Gevrey fibre `L²` data of a regularized profile, at every mode.**  `RegClass.hfin`'s
second conjunct is a *total* finiteness statement; this is its fibrewise consequence, and it is
fibrewise at **every** mode (not almost every) because the lattice carries counting measure. -/
theorem EpsilonLimitSetup.integrable_gevreyFibre_sq {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) (t : ℝ)
    (ht : t ∈ Set.Ici (0 : ℝ)) (k : LatticeVec d)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k xi
        * ‖(D.S eps).a t alpha k xi‖) ^ 2) :=
  integrable_weightedFibre_of_weightedCoeffSq_ne_top
    (fun k' eta => sobolevGevreyWeight_nonneg _ _ _ k' eta)
    (fun k' => measurable_gevreyWeight (P.sigma + 1) (lam P t) P.s k') k
    ((D.C eps heps).hmeasfib t ht alpha k) ((D.C eps heps).hfin t ht alpha halpha).2

/-- Each Gevrey fibre `L²` mass of a regularized profile is at most its `gevreyNormB`.  One
summand of `weightedCoeffSq` cannot exceed the whole. -/
theorem EpsilonLimitSetup.sqrt_gevreyFibreSq_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) (t : ℝ)
    (ht : t ∈ Set.Ici (0 : ℝ)) (k : LatticeVec d)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Real.sqrt (weightedFibreSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        ((D.S eps).a t alpha) k)
      ≤ gevreyNormB P t (mixedCoeffUncurry ((D.S eps).a t alpha)) :=
  sqrt_weightedFibreSq_le (fun k' eta => sobolevGevreyWeight_nonneg _ _ _ k' eta) k
    (D.integrable_gevreyFibre_sq heps t ht k halpha)
    ((D.C eps heps).hfin t ht alpha halpha).2

/-! ## The `S3` bundle at the Gevrey weight, and the embedding -/

/-- **The bundle no class field carries.**  At the reduced order `σ − d`, the Gevrey-weighted
zeroth fibre of a regularized profile carries the order-`⌊m⌋` Sobolev bundle.

`FieldTrace.s3RegX_weightMul_of_fibre_bounds` reduces this to `L¹` and `L²` fibre control; the
`L²` half is `RegClass.hfin`'s Gevrey conjunct read fibrewise, and the `L¹` half is the same datum
after Cauchy–Schwarz against `⟨k,·⟩^{-(d+1)}` — which is where the order drops. -/
theorem EpsilonLimitSetup.s3RegX_gevrey {P : LDParameters d} (D : EpsilonLimitSetup P)
    {eps : ℝ} (heps : 0 < eps) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) (k : LatticeVec d) :
    S3RegX (Nat.floor P.m) (fun zeta : X d =>
      ((sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k (xToEuclidean zeta) : ℝ) : ℂ)
        * (D.S eps).a t 0 k (xToEuclidean zeta)) := by
  have hs1 : P.s ≤ 1 := le_of_lt (lt_of_lt_of_le P.hs P.hsstar)
  rw [gevreySupOrder_eq_sub]
  refine s3RegX_weightMul_of_fibre_bounds hs1 (Nat.floor P.m) ((D.S eps).a t)
    (fun alpha halpha => (D.S eps).hvel t alpha halpha) k
    (CoordSobolev.contDiff_nat_of_infty ((D.C eps heps).hareg t ht k) (Nat.floor P.m + 2))
    (fun alpha halpha => ?_) (fun alpha halpha => ?_)
  · exact integrable_gevreyFibre_sub k ((D.S eps).a t alpha)
      ((D.C eps heps).hmeasfib t ht alpha k) (D.integrable_gevreyFibre_sq heps t ht k halpha)
  · exact integrable_gevreyFibre_sq_sub k ((D.S eps).a t alpha)
      ((D.C eps heps).hmeasfib t ht alpha k) (D.integrable_gevreyFibre_sq heps t ht k halpha)

/-- The amplitude of the Gevrey pointwise bound: the sup-embedding constant at the genuine Gevrey
parameters `(μ, p, r) = (λ(t), s, σ − d)`, times the `ε`-uniform energy budget `M`. -/
def gevreySupConst (d : ℕ) (P : LDParameters d) (t M : ℝ) : ℝ :=
  Csup d (Nat.floor P.m) (lam P t) P.s (gevreySupOrder d P) * M

theorem gevreySupConst_nonneg (d : ℕ) (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    (t : ℝ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ gevreySupConst d P t M :=
  mul_nonneg (Csup_pos d (Nat.floor P.m) hq (lam P t) P.s (gevreySupOrder d P)).le hM

/-- **The Gevrey-weighted sup bound at the regularized profiles, uniformly in the scale.**

    ⟨k,η⟩^{σ−d}·e^{λ(t)⟨k,η⟩^s}·‖â₀^ε(t,k,η)‖  ≤  C_sup(d,⌊m⌋,λ(t),s,σ−d)·M .

This is `FieldTrace.fiber_sup_le_moment_sum_on` at the genuine Gevrey parameters, with its `hreg`
slot supplied by `s3RegX_gevrey` and its moment sum capped by the `ε`-uniform energy budget
`RegClass.hener`.

Interval and regime: every `t ∈ [0,T]`, every `ε > 0`, every `k`, every `η`.  The right-hand side
does not mention `ε`. -/
theorem EpsilonLimitSetup.gevreyWeight_mul_norm_regZeroMoment_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k eta * ‖(D.S eps).a t 0 k eta‖
      ≤ gevreySupConst d P t D.M := by
  have hC := D.C eps heps
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hs1 : P.s ≤ 1 := le_of_lt (lt_of_lt_of_le P.hs P.hsstar)
  have hsub := gevreySupOrder_eq_sub P
  have hemb := fiber_sup_le_moment_sum_on (mu := lam P t) (p := P.s)
    (r := gevreySupOrder d P) (Nat.floor P.m) hC.hq (lam_pos P t).le hs1 ((D.S eps).a t)
    (fun alpha halpha => (D.S eps).hvel t alpha halpha)
    (fun k' => D.s3RegX_gevrey heps t htI k')
    k
    (fun alpha halpha => by
      rw [hsub]
      exact integrable_gevreyFibre_sq_sub k ((D.S eps).a t alpha) (hC.hmeasfib t htI alpha k)
        (D.integrable_gevreyFibre_sq heps t htI k halpha))
    eta
  refine hemb.trans ?_
  have hstep : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Real.sqrt (∫ xi : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight (gevreySupOrder d P) (lam P t) P.s k xi
          * ‖(D.S eps).a t alpha k xi‖) ^ 2) ≤ D.M := by
    refine le_trans (Finset.sum_le_sum fun alpha halpha => ?_) (hC.hener t ht)
    rw [hsub]
    exact (sqrt_integral_gevreyFibre_sub_le k ((D.S eps).a t alpha) (hC.hmeasfib t htI alpha k)
      (D.integrable_gevreyFibre_sq heps t htI k halpha)).trans
      (D.sqrt_gevreyFibreSq_le heps t htI k halpha)
  exact mul_le_mul_of_nonneg_left hstep
    (Csup_pos d (Nat.floor P.m) hC.hq (lam P t) P.s (gevreySupOrder d P)).le

/-- **The Gevrey pointwise decay of the regularized zeroth moments, uniformly in the scale.**

    ‖â₀^ε(t,k,η)‖  ≤  C·e^{−λ(t)⟨k,η⟩^s} ,     C = gevreySupConst d P t M .

The polynomial factor `⟨k,η⟩^{−(σ−d)}` of the weighted form is discarded against `1`
(`⟨k,η⟩ ≥ 1` and `σ − d > 0`): nothing downstream uses it, and the exponential is what carries the
reconstruction. -/
theorem EpsilonLimitSetup.norm_regZeroMoment_gevrey_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(D.S eps).a t 0 k eta‖
      ≤ gevreySupConst d P t D.M * Real.exp (-(lam P t * mixedBracket k eta ^ P.s)) := by
  have hbr : (1 : ℝ) ≤ mixedBracket k eta ^ gevreySupOrder d P :=
    one_le_mixedBracket_rpow (gevreySupOrder_pos P).le k eta
  have hexp : (0 : ℝ) < Real.exp (lam P t * mixedBracket k eta ^ P.s) := Real.exp_pos _
  have hkey : Real.exp (lam P t * mixedBracket k eta ^ P.s) * ‖(D.S eps).a t 0 k eta‖
      ≤ gevreySupConst d P t D.M := by
    refine le_trans ?_ (D.gevreyWeight_mul_norm_regZeroMoment_le heps ht k eta)
    rw [sobolevGevreyWeight]
    have hpos : (0 : ℝ) ≤ Real.exp (lam P t * mixedBracket k eta ^ P.s)
        * ‖(D.S eps).a t 0 k eta‖ := by positivity
    calc Real.exp (lam P t * mixedBracket k eta ^ P.s) * ‖(D.S eps).a t 0 k eta‖
        = 1 * (Real.exp (lam P t * mixedBracket k eta ^ P.s)
            * ‖(D.S eps).a t 0 k eta‖) := (one_mul _).symm
      _ ≤ mixedBracket k eta ^ gevreySupOrder d P
            * (Real.exp (lam P t * mixedBracket k eta ^ P.s)
              * ‖(D.S eps).a t 0 k eta‖) := mul_le_mul_of_nonneg_right hbr hpos
      _ = mixedBracket k eta ^ gevreySupOrder d P
            * Real.exp (lam P t * mixedBracket k eta ^ P.s)
            * ‖(D.S eps).a t 0 k eta‖ := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
  calc ‖(D.S eps).a t 0 k eta‖ * Real.exp (lam P t * mixedBracket k eta ^ P.s)
      = Real.exp (lam P t * mixedBracket k eta ^ P.s) * ‖(D.S eps).a t 0 k eta‖ := mul_comm _ _
    _ ≤ gevreySupConst d P t D.M := hkey

end

end Limit

end LandauDamping
