import LandauDamping.Limit.EpsilonLimit.GlobalSolution
import LandauDamping.Limit.EpsilonLimit.HkmClass.NamingShift
import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitData
import LandauDamping.Limit.EpsilonLimit.HkmClass.SolutionOnLimit
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Density
import LandauDamping.Limit.EpsilonLimit.JointRegularity.ProfileDeriv

/-!
# R10 item 10 — the retained moment identities at the global carrier

Every identity `Limit.ScatteringData` asks of a retained velocity moment is already a
*fixed-horizon* statement about `Limit.EpsilonLimitSetup.limitMomentRep`, and the global family
`Limit.GlobalEquationFamily.globalMomentRep` is that representative at the horizon `⌈t⌉ + 1`.
Since the representative does not depend on the horizon
(`Limit.GlobalEquationFamily.limitMomentRep_eq_horizon`), each identity transports by a rewrite.

Two things here are not transport.

* **The polynomial-weighted field summability.**  `ScatteringData.hpolysumm` asks
  `∑_k ‖Ê(t,k)_j‖·|k|^m < ∞` at *every* order `m`, where the landed `ε`-limit statement
  (`Limit.EpsilonLimitSetup.summable_norm_bareFieldCoeff_limit`) is the case `m = 0`.  The Gevrey
  factor pays for any polynomial, so the general case costs one lattice summability lemma
  (`Limit.summable_latticeNorm_pow_mul_exp_neg_mul_latticeBracket_rpow`, the `m`-th-power sibling
  of `Limit.summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`) and its transport through
  `Limit.norm_bareFieldCoeff_le_of_gevrey`.

* **The budget.**  The fixed-horizon identities are stated on the *retained* range `|β| ≤ m` with
  `m + 1 + q ≤ ⌊P.m⌋` (naming) or `m + 2 + q ≤ ⌊P.m⌋` (regularity) and `d < 2q`, not on
  `⌊P.m⌋` itself; that budget is carried here verbatim and is the disclosed narrowing of
  `def:P15-Xscat` (`MATH-R10-scatteringdata-untruncated-fields`).

## Interval and regime

Nonnegative times; the retained range stated by each theorem's own budget; every frequency.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## A lattice sum with an arbitrary polynomial factor -/

/-- **`∑_{k ∈ ℤ^d} |k|^m·e^{-c⟨k⟩^s} < ∞`, at every polynomial order `m`.**

The `m`-th-power sibling of `Limit.summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`:
`m` polynomial factors cost `m` extra orders in the comparison, so
`Limit.exp_neg_mul_rpow_le_rpow_neg` is applied at `q = d + 1 + m`, leaving `⟨k⟩^{-(d+1)}` after
the factor `⟨k⟩^m ≥ |k|^m` is spent.

Interval and regime: the full lattice `ℤ^d`; every `c > 0`, every Gevrey order `s > 0`, every
`m : ℕ`.

Faithfulness: exact (helper; no source label). -/
theorem summable_latticeNorm_pow_mul_exp_neg_mul_latticeBracket_rpow {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) (m : ℕ) :
    Summable (fun k : LatticeVec d =>
      latticeNorm k ^ m * Real.exp (-(c * latticeBracket k ^ s))) := by
  have hd : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hq : (0 : ℝ) ≤ (d : ℝ) + 1 + (m : ℝ) := by positivity
  have hsum : Summable (fun k : LatticeVec d =>
      gevreyTailConst c s ((d : ℝ) + 1 + (m : ℝ)) * latticeBracket k ^ (-((d : ℝ) + 1))) :=
    (summable_latticeBracket_rpow_neg_of_lt (d := d) hd).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (latticeNorm_nonneg k) m) (Real.exp_pos _).le)
    (fun k => ?_) hsum
  have hbr : (0 : ℝ) < latticeBracket k :=
    lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
  have hexp := exp_neg_mul_rpow_le_rpow_neg hc hs hq hbr
  have hle : latticeNorm k ^ m ≤ latticeBracket k ^ (m : ℝ) := by
    have h1 : latticeNorm k ^ m ≤ latticeBracket k ^ m :=
      pow_le_pow_left₀ (latticeNorm_nonneg k) (latticeNorm_le_latticeBracket k) m
    rwa [← Real.rpow_natCast (latticeBracket k) m] at h1
  have hpow : latticeBracket k ^ (m : ℝ) * latticeBracket k ^ (-((d : ℝ) + 1 + (m : ℝ)))
      = latticeBracket k ^ (-((d : ℝ) + 1)) := by
    rw [← Real.rpow_add hbr]
    ring_nf
  calc latticeNorm k ^ m * Real.exp (-(c * latticeBracket k ^ s))
      ≤ latticeBracket k ^ (m : ℝ) * (gevreyTailConst c s ((d : ℝ) + 1 + (m : ℝ))
          * latticeBracket k ^ (-((d : ℝ) + 1 + (m : ℝ)))) :=
        mul_le_mul hle hexp (Real.exp_pos _).le (Real.rpow_nonneg hbr.le _)
    _ = gevreyTailConst c s ((d : ℝ) + 1 + (m : ℝ))
          * (latticeBracket k ^ (m : ℝ)
              * latticeBracket k ^ (-((d : ℝ) + 1 + (m : ℝ)))) := by ring
    _ = gevreyTailConst c s ((d : ℝ) + 1 + (m : ℝ))
          * latticeBracket k ^ (-((d : ℝ) + 1)) := by rw [hpow]

/-- **The field coefficients are polynomially-weighted `ℓ¹`**, at every order, from the joint
Gevrey decay of the coefficient field and the kernel bound.

The `m`-th-order form of `Limit.summable_norm_bareFieldCoeff`: the field symbol contributes one
factor `|k|`, so the majorant is the lattice sum at order `m + 1`.

Interval and regime: every time `t`, every component `j`, every order `m`.

Faithfulness: exact (helper; no source label). -/
theorem summable_norm_bareFieldCoeff_pow {W : LatticeVec d → ℂ} {C_W gamma : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} {Ca lam s : ℝ} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs : 0 < s)
    (hb : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ‖b k eta‖ ≤ Ca * Real.exp (-(lam * mixedBracket k eta ^ s)))
    (t : ℝ) (j : Fin d) (m : ℕ) :
    Summable (fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖ * latticeNorm l ^ m) := by
  have hmaj : Summable (fun l : LatticeVec d =>
      C_W * Ca * (latticeNorm l ^ (m + 1) * Real.exp (-(lam * latticeBracket l ^ s)))) :=
    (summable_latticeNorm_pow_mul_exp_neg_mul_latticeBracket_rpow (d := d) hlam hs
      (m + 1)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun l => mul_nonneg (norm_nonneg _) (pow_nonneg (latticeNorm_nonneg l) m))
    (fun l => ?_) hmaj
  have hbase := norm_bareFieldCoeff_le_of_gevrey hgam hCW0 hW hCa hb t l j
  have hline : latticeBracket l
      ≤ mixedBracket l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) :=
    latticeBracket_le_mixedBracket_onLine t l
  have hbr0 : (0 : ℝ) ≤ latticeBracket l := le_trans zero_le_one (one_le_latticeBracket l)
  have hrpow : latticeBracket l ^ s
      ≤ mixedBracket l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ s :=
    Real.rpow_le_rpow hbr0 hline hs.le
  have hexp : Real.exp (-(lam * mixedBracket l
        (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ s))
      ≤ Real.exp (-(lam * latticeBracket l ^ s)) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hcoef : (0 : ℝ) ≤ C_W * Ca := mul_nonneg hCW0 hCa
  have hnn : (0 : ℝ) ≤ latticeNorm l := latticeNorm_nonneg l
  have hstep : ‖bareFieldCoeff W b t l j‖ * latticeNorm l ^ m
      ≤ C_W * Ca * (latticeNorm l
          * Real.exp (-(lam * latticeBracket l ^ s))) * latticeNorm l ^ m := by
    refine mul_le_mul_of_nonneg_right (hbase.trans ?_) (pow_nonneg hnn m)
    refine mul_le_mul_of_nonneg_left ?_ hcoef
    exact mul_le_mul_of_nonneg_left hexp hnn
  refine hstep.trans (le_of_eq ?_)
  have hpow : latticeNorm l * latticeNorm l ^ m = latticeNorm l ^ (m + 1) := by ring
  calc C_W * Ca * (latticeNorm l * Real.exp (-(lam * latticeBracket l ^ s)))
        * latticeNorm l ^ m
      = C_W * Ca * ((latticeNorm l * latticeNorm l ^ m)
          * Real.exp (-(lam * latticeBracket l ^ s))) := by ring
    _ = C_W * Ca * (latticeNorm l ^ (m + 1)
          * Real.exp (-(lam * latticeBracket l ^ s))) := by rw [hpow]

/-- The polynomially-weighted `ℓ¹` field bound at a fixed-horizon `ε`-limit, unconditionally. -/
theorem EpsilonLimitSetup.summable_norm_bareFieldCoeff_pow_limit {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (j : Fin d) (m : ℕ) :
    Summable (fun l : LatticeVec d =>
      ‖bareFieldCoeff D.W (D.limitCoeffRep t) t l j‖ * latticeNorm l ^ m) := by
  have hC := D.C 1 one_pos
  exact summable_norm_bareFieldCoeff_pow hC.hgam hC.hCW.le hC.hW
    (gevreySupConst_nonneg d P hC.hq 0 D.M_nonneg) (lam_pos P D.T) (s_pos P)
    (fun l xi => D.norm_limitCoeffRep_gevrey_le_horizon ht l xi) t j m

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-! ## R10 item 10 — the retained identities, globalized -/

/-- **`def:P15-Xscat`, naming — the two-index velocity-moment identity at the global family.**

`∂_η^β (v^α f)^ = i^{|β|}(v^{α+β} f)^`, on the retained two-index range `|α| + |β| ≤ mrange`
with `mrange + 1 + q ≤ ⌊m⌋` and `d < 2q`.

Interval and regime: `t ≥ 0`; the budgeted two-index range; every lattice mode.

Faithfulness: exact on the retained range. -/
theorem globalMomentNaming (H : GlobalEquationFamily P) {q mrange : ℕ} (hq : d < 2 * q)
    (hbudget : mrange + 1 + q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 ≤ t)
    {alpha beta : Fin d → ℕ} (hab : (∑ i, alpha i) + (∑ i, beta i) ≤ mrange)
    (k : LatticeVec d) :
    iteratedCoordDerivX beta
        (fun zeta : X d => H.globalMomentRep alpha t k (xToEuclidean zeta))
      = fun zeta : X d =>
          Complex.I ^ (∑ i, beta i) * H.globalMomentRep (alpha + beta) t k (xToEuclidean zeta) := by
  set n : ℕ := Nat.ceil t + 1 with hn
  rw [H.globalMomentRep_eq_horizon alpha ht n, H.globalMomentRep_eq_horizon (alpha + beta) ht n]
  exact (H.horizon n).toEpsilonLimitSetup.iteratedCoordDerivX_limitMomentRep hq
    (H.mem_Icc_horizonCeil ht) hbudget hab k

/-- **`def:P15-Xscat`, measurability — every global retained moment is measurable.** -/
theorem globalMomentMeasurable (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    {t : ℝ} (ht : 0 ≤ t) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) :
    AEStronglyMeasurable (mixedCoeffUncurry (H.globalMomentRep beta t)) (coeffMeasure d d) := by
  set n : ℕ := Nat.ceil t + 1 with hn
  rw [H.globalMomentRep_eq_horizon beta ht n]
  exact (H.horizon n).toEpsilonLimitSetup.aestronglyMeasurable_limitMomentRep hq
    (H.mem_Icc_horizonCeil ht) hbeta

/-- **`def:P15-Xscat`, finiteness — every global retained moment has finite weighted
coefficient square, at every nonnegative Sobolev order.** -/
theorem globalMomentFinite (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    {t : ℝ} (ht : 0 ≤ t) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    {rho : ℝ} (hrho : 0 ≤ rho) :
    weightedCoeffSq (sobolevWeight rho)
      (mixedCoeffUncurry (H.globalMomentRep beta t)) ≠ ⊤ := by
  set n : ℕ := Nat.ceil t + 1 with hn
  rw [H.globalMomentRep_eq_horizon beta ht n]
  exact (H.horizon n).toEpsilonLimitSetup.weightedCoeffSq_limitMomentRep_ne_top
    (H.mem_Icc_horizonCeil ht) hq hbeta hrho

/-- **Every global retained moment carries the joint Gevrey decay**, at the horizon-uniform
constant of `Limit.gevreyMomentSupConst` and the shared class constant. -/
theorem globalMomentGevrey (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    {t : ℝ} (ht : 0 ≤ t) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) :
    HasMixedGevreyDecay (H.globalMomentRep beta t)
      (gevreyMomentSupConst d P q t H.classConst) (lam P t) P.s := by
  set n : ℕ := Nat.ceil t + 1 with hn
  rw [H.globalMomentRep_eq_horizon beta ht n, ← H.classConst_eq n]
  exact (H.horizon n).toEpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep
    (H.mem_Icc_horizonCeil ht) hq hbeta

/-- **`def:P15-Xscat`, regularity — the global zeroth fibre carries the `S3` bundle**, at every
nonnegative Sobolev weight order and on the budgeted range. -/
theorem globalMomentRegularity (H : GlobalEquationFamily P) {q mrange : ℕ} (hq : d < 2 * q)
    (hbudget : mrange + 2 + q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 ≤ t)
    {rho : ℝ} (hrho : 0 ≤ rho) (k : LatticeVec d) :
    S3RegX mrange (fun zeta : X d =>
      ((sobolevGevreyWeight rho 0 0 k (xToEuclidean zeta) : ℝ) : ℂ)
        * H.globalCoeff t k (xToEuclidean zeta)) := by
  set n : ℕ := Nat.ceil t + 1 with hn
  rw [H.globalCoeff_eq_horizon ht n]
  exact (H.horizon n).toEpsilonLimitSetup.s3RegX_limitMomentRep
    (H.mem_Icc_horizonCeil ht) hq hbudget hrho k

/-- **`def:P15-Xscat`, field summability — the global field's Fourier coefficients are
polynomially-weighted `ℓ¹` at every order.**

This is `ScatteringData.hpolysumm` at the global carrier: exactly what termwise differentiation
of the field's Fourier series needs.

Interval and regime: `t ≥ 0`; every component `j` and every polynomial order `mpow`.

Faithfulness: exact. -/
theorem globalFieldPolynomialSummable (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 ≤ t) (j : Fin d) (mpow : ℕ) :
    Summable (fun k : LatticeVec d =>
      ‖bareFieldCoeff H.kernel (H.globalCoeff t) t k j‖ * latticeNorm k ^ mpow) := by
  set n : ℕ := Nat.ceil t + 1 with hn
  have hmem : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T :=
    H.mem_Icc_horizonCeil ht
  rw [H.globalCoeff_eq_limitCoeffRep hq hq0 n ht hmem, ← H.kernel_eq n]
  exact (H.horizon n).toEpsilonLimitSetup.summable_norm_bareFieldCoeff_pow_limit hmem j mpow

end GlobalEquationFamily

end

end Limit

end LandauDamping
