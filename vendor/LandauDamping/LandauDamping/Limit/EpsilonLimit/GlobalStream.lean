import LandauDamping.Limit.ScatteringData
import LandauDamping.Limit.Existence.Gevrey.WeightedAbstract
import LandauDamping.Limit.EpsilonLimit.GlobalContinuity
import LandauDamping.Limit.GlobalData.Integrability

/-!
# R11 Part B, items B1–B5 — `ScatteringData.hstream` and `hstreamMeas` at the global carrier

`Limit.ScatteringData.hstream` asks that

    k ↦ (Ψ_{σ,λ(t),s}(k, tk) · ‖ρ̂(t,k)‖)²

be summable, where `ρ̂(t,k) = bareTrace (a 0) t k = a 0 (k, tk)` is the density trace read on the
kinetic line `η = tk`. This file proves the **quantitative, finite-subsum** form of that bound
from the velocity-moment `L²` energy alone.

## Why the pointwise Gevrey route is the wrong one, and this one is right

At radius exactly `λ(t)` the weight `e^{λ(t)⟨k,tk⟩^{s}}` cancels the ε-limit's own Gevrey decay
`e^{-λ(t)⟨k,tk⟩^{s}}` and what is left is the bare polynomial `⟨k,tk⟩^{σ}`, which is not
`ℓ²(ℤ^d)` — and the sharper weighted form
(`Limit.EpsilonLimitSetup.gevreyWeight_mul_norm_limitMomentRep_le`) still leaves a
polynomial.
The deficit is **polynomial**, and it is spurious: `FieldTrace.tsum_fiber_sup_le` delivers the
`ℓ²_k` bound on the weighted fibre **supremum** at the *same* weight order on both sides, from
the velocity-moment `L²` energy. The value at `η = tk` is at most that supremum, and the weight
at order `σ` is at most the weight at order `σ+1` because `⟨k,η⟩ ≥ 1`. No polynomial is lost.

That is the whole content of `Limit.tsum_weighted_trace_sq_le_of_globalData`, and the reason
`hstream` is cheap once the energy is available ε-uniformly.

## Why a `Finset`

The bound is stated over an arbitrary **finite** `F ⊆ ℤ^d` on purpose: finite sums commute with
limits, so the transfer from the regularized family to the `ε → 0` limit is termwise and needs no
Fatou machinery. `Summable` then follows from uniformly bounded partial sums of nonnegative terms.

## Interval and regime

Every `d`; every `t` with `0 ≤ lam P t` (which is every `t`, `Limit.lam_pos`); the truncated
velocity-moment range `multiIndexLeDeg d q` with `d < 2q` and `q ≤ ⌊P.m⌋`. No `ε`.

## Source

`prop:P15-scattering`'s `ℓ²_k` half; `lem:P15-current-bound`'s embedding.

## Main declarations

* `Limit.tsum_weighted_trace_sq_le_of_globalData` (B1)
* `Limit.tsum_weighted_trace_sq_le_reg` (B2)
* `Limit.GlobalEquationFamily.tsum_weighted_trace_sq_le` (B3)
* `Limit.GlobalEquationFamily.summable_weighted_globalTrace_sq` (B4)
* `Limit.GlobalEquationFamily.measurable_streamDensityNorm` (B5)
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **R11 item B1 — the `ℓ²_k` bound on the weighted density trace, over a finite mode set.**

    ∑_{k ∈ F} (Ψ_{σ,λ(t),s}(k, tk)·‖a_0(k, tk)‖)² ≤ (C_sup · E)² ,

for every finite `F`, from the velocity-moment `L²` energy `E` at weight order `σ+1` and radius
`λ(t)` — the exact triple `LandauDamping.GlobalData13.hreg`/`hL2`/`hfinA` supply at the
regularized family.

Three steps, all of them `ℝ≥0∞` monotonicity:

1. `Ψ_σ ≤ Ψ_{σ+1}` pointwise (`CylinderFourier.sobolevGevreyWeight_mono_sigma`, at `⟨k,η⟩ ≥ 1`);
2. the value at `η = t·k` is at most the fibre supremum (`le_iSup`);
3. a finite subsum is at most the `tsum`, which `FieldTrace.tsum_fiber_sup_le` bounds.

Faithfulness: exact (helper; the `ℓ²_k` half of `lem:P15-current-bound`'s embedding). -/
theorem tsum_weighted_trace_sq_le_of_globalData {P : LDParameters d} {t : ℝ} {q : ℕ}
    (hq : d < 2 * q) (hp1 : P.s ≤ 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖a α k ξ‖) ^ 2))
    (E : ℝ≥0∞)
    (hE : ∑ α ∈ multiIndexLeDeg d q,
        weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
          (mixedCoeffUncurry (a α)) ^ ((1 : ℝ) / 2) ≤ E)
    (F : Finset (LatticeVec d)) :
    ∑ k ∈ F, ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
          (t • latticeToEuclidean k) * ‖bareTrace (a 0) t k‖) ^ 2)
      ≤ (ENNReal.ofReal (Csup d q (lam P t) P.s (P.sigma + 1)) * E) ^ 2 := by
  classical
  have hmu : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  set Ksup : LatticeVec d → ℝ≥0∞ := fun k => ⨆ η : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖a 0 k η‖) with hKsup
  -- step 1+2: the value at `η = t·k`, at order `σ`, is under the order-`σ+1` fibre supremum
  have hterm : ∀ k : LatticeVec d,
      ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
          (t • latticeToEuclidean k) * ‖bareTrace (a 0) t k‖) ^ 2) ≤ Ksup k ^ 2 := by
    intro k
    set η : EuclideanSpace ℝ (Fin d) := t • latticeToEuclidean k with hη
    have hw : sobolevGevreyWeight P.sigma (lam P t) P.s k η
        ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η :=
      sobolevGevreyWeight_mono_sigma (by linarith) (lam P t) P.s k η
    have hnn : (0 : ℝ) ≤ sobolevGevreyWeight P.sigma (lam P t) P.s k η :=
      (sobolevGevreyWeight_pos _ _ _ k η).le
    have hbare : bareTrace (a 0) t k = a 0 k η := rfl
    have hle : sobolevGevreyWeight P.sigma (lam P t) P.s k η * ‖bareTrace (a 0) t k‖
        ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖a 0 k η‖ := by
      rw [hbare]
      exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    have hsq : ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k η
          * ‖bareTrace (a 0) t k‖) ^ 2)
        = (ENNReal.ofReal (sobolevGevreyWeight P.sigma (lam P t) P.s k η
            * ‖bareTrace (a 0) t k‖)) ^ 2 :=
      (ENNReal.ofReal_pow (mul_nonneg hnn (norm_nonneg _)) 2)
    rw [hsq]
    refine pow_le_pow_left' ?_ 2
    refine le_trans (ENNReal.ofReal_le_ofReal hle) ?_
    rw [hKsup]
    exact le_iSup (fun η' : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η' * ‖a 0 k η'‖)) η
  -- step 3: a finite subsum is at most the `tsum`, which item 11b bounds
  have h11b := FieldTrace.tsum_fiber_sup_le (d := d) q hq hmu hp1 a hvel hreg hL2
  have hroot : (∑' k : LatticeVec d, Ksup k ^ 2) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (Csup d q (lam P t) P.s (P.sigma + 1)) * E :=
    le_trans h11b (mul_le_mul' le_rfl hE)
  have hid : ((∑' k : LatticeVec d, Ksup k ^ 2) ^ ((1 : ℝ) / 2)) ^ 2
      = ∑' k : LatticeVec d, Ksup k ^ 2 := by
    rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hsq2 : (∑' k : LatticeVec d, Ksup k ^ 2)
      ≤ (ENNReal.ofReal (Csup d q (lam P t) P.s (P.sigma + 1)) * E) ^ 2 := by
    have h := pow_le_pow_left' hroot 2
    rwa [hid] at h
  calc ∑ k ∈ F, ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
          (t • latticeToEuclidean k) * ‖bareTrace (a 0) t k‖) ^ 2)
      ≤ ∑ k ∈ F, Ksup k ^ 2 := Finset.sum_le_sum fun k _ => hterm k
    _ ≤ ∑' k : LatticeVec d, Ksup k ^ 2 := ENNReal.sum_le_tsum F
    _ ≤ (ENNReal.ofReal (Csup d q (lam P t) P.s (P.sigma + 1)) * E) ^ 2 := hsq2

/-- **`Summable` from uniformly bounded finite partial sums** — the real-valued shape B4 needs.

The terms are squares, hence nonnegative, and every finite partial sum is bounded by one
constant; that is exactly `summable_of_sum_le`'s hypothesis. Stated here because both the
regularized and the limiting family use it. -/
theorem summable_of_finset_sum_ofReal_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (h : ∀ F : Finset ι, ∑ i ∈ F, ENNReal.ofReal (f i) ≤ B) : Summable f := by
  refine summable_of_sum_le hf (c := B.toReal) fun F => ?_
  have hsum : ENNReal.ofReal (∑ i ∈ F, f i) = ∑ i ∈ F, ENNReal.ofReal (f i) :=
    ENNReal.ofReal_sum_of_nonneg fun i _ => hf i
  have hle : ENNReal.ofReal (∑ i ∈ F, f i) ≤ B := by rw [hsum]; exact h F
  have := ENNReal.toReal_mono hB hle
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hf i)] at this

/-! ## The weight on the kinetic line -/

/-- **The Sobolev–Gevrey weight read on the kinetic line is continuous in time.**

`⟨k, tk⟩` is continuous and bounded below by `1`, so its `rpow` at a fixed exponent is
continuous with no sign hypothesis, and the Gevrey radius `λ†` is continuous
(`LandauDamping.differentiable_lam`). This is the same computation as
`Volterra.Resolvent.continuous_streamSymbolA`, at the spelling `hstreamMeas` is stated in. -/
theorem continuous_sobolevGevreyWeight_onLine (P : LDParameters d) (k : LatticeVec d) :
    Continuous fun t : ℝ =>
      sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k) := by
  have hmb : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) :=
    (continuous_mixedBracket k).comp (continuous_id.smul continuous_const)
  have hmbne : ∀ t : ℝ, mixedBracket k (t • latticeToEuclidean k) ≠ 0 := fun t =>
    ne_of_gt (mixedBracket_pos k _)
  have hlam : Continuous (lam P) := (differentiable_lam P).continuous
  have hfun : (fun t : ℝ =>
        sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k))
      = fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) ^ P.sigma
          * Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s) := rfl
  rw [hfun]
  exact (hmb.rpow_const fun t => Or.inl (hmbne t)).mul
    (Real.continuous_exp.comp (hlam.mul (hmb.rpow_const fun t => Or.inl (hmbne t))))

/-! ## B2 — the bound at the regularized family, `ε`-uniformly -/

/-- **R11 item B2 — `Limit.tsum_weighted_trace_sq_le_of_globalData` at the regularized family.**

Every input is available inside an `Limit.EpsilonLimitSetup`, and the **only** one that has to be
`ε`-uniform is the energy, which is `Limit.RegClass.hener` at the carrier's own class constant
`D.M` — bound before `ε` by construction.

The other two inputs are *qualitative* and may therefore be read at each `ε` separately:

* `hreg`, the `S3RegX` of the Gevrey-weighted zeroth fibre at the solution weight
  `(σ+1, λ†(t), s)`, is `Limit.S3RegX_gevrey_of_gevBound_abstract` at the **window** envelope
  `hgev`, whose radius `lwin` is strictly above `λ†(0) ≥ λ†(t)`. That strict surplus is exactly
  what R11 Part A's abstraction was built to spend, and it is why this item needs no new
  estimate;
* `hL2` is `Limit.integrable_weighted_sq_of_gevBound` at the same envelope.

Faithfulness: exact. -/
theorem tsum_weighted_trace_sq_le_reg {P : LDParameters d} (D : EpsilonLimitSetup P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {eps : ℝ} (heps : 0 < eps)
    (hsm : ∀ k : LatticeVec d,
      ContDiff ℝ ∞ fun ζ : X d => (D.S eps).a t 0 k (xToEuclidean ζ))
    (hvel : IsVelocityMomentFamily ((D.S eps).a t))
    {lwin Gwin : ℝ} (hlwin : lam P 0 < lwin)
    (hgev : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound lwin P.s Gwin ((D.S eps).a t α))
    (F : Finset (LatticeVec d)) :
    ∑ k ∈ F, ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
          (t • latticeToEuclidean k)
        * ‖(D.S eps).a t 0 k (t • latticeToEuclidean k)‖) ^ 2)
      ≤ (ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1))
          * ENNReal.ofReal D.M) ^ 2 := by
  classical
  have hC := D.C eps heps
  have hq : d < 2 * Nat.floor P.m := hC.hq
  have hp0 : (0 : ℝ) < P.s := s_pos P
  have hp1 : P.s ≤ 1 := s_le_one P
  have hr : (0 : ℝ) ≤ P.sigma + 1 := by
    have h1 := P.hsigma
    have h2 := P.hb
    have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hmu : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have hgap : lam P t < lwin := lt_of_le_of_lt (lam_le_lam_zero P ht.1) hlwin
  -- the moments of the constant-in-time field are the family itself
  have hmom : ∀ β : Fin d → ℕ, momentOf (fun _ : ℝ => (D.S eps).a t 0) t β = (D.S eps).a t β :=
    fun β => momentOf_const_of_isVelocityMomentFamily hvel t β
  -- `hreg`: the Gevrey-weighted `S3RegX` at the solution weight
  have hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * (D.S eps).a t 0 k (xToEuclidean ζ)) := by
    intro k
    have habs := S3RegX_gevrey_of_gevBound_abstract
      (r := P.sigma + 1) (mu := lam P t) (lamBig := lwin) (p := P.s) (Ghat := Gwin)
      (C := fun _ : ℝ => (D.S eps).a t 0) (t := t) (q := Nat.floor P.m)
      hr hp0 hp1 hmu hgap k (hsm k) (fun α hα => by rw [hmom α]; exact hgev α hα)
    rwa [hmom 0] at habs
  -- `hL2`: the squared weighted moment is integrable on every fibre
  have hL2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ
          * ‖(D.S eps).a t α k ξ‖) ^ 2) := by
    intro k α hα
    have hcont : Continuous ((D.S eps).a t α k) :=
      continuous_of_contDiff_chart (contDiff_of_isVelocityMomentFamily hvel hsm α k)
    exact integrable_weighted_sq_of_gevBound hr hp0 hmu hgap k hcont (hgev α hα)
  -- `hE`: the class's own `ε`-uniform Gevrey energy, read in `ℝ≥0∞`
  have hE : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry ((D.S eps).a t α)) ^ ((1 : ℝ) / 2) ≤ ENNReal.ofReal D.M := by
    have hnn : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        0 ≤ gevreyNormB P t (mixedCoeffUncurry ((D.S eps).a t α)) :=
      fun α _ => Real.sqrt_nonneg _
    have hrw : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
            (mixedCoeffUncurry ((D.S eps).a t α)) ^ ((1 : ℝ) / 2)
        = ENNReal.ofReal (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            gevreyNormB P t (mixedCoeffUncurry ((D.S eps).a t α))) := by
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      exact Finset.sum_congr rfl fun α hα =>
        (FieldTrace.ofReal_sqrt_toReal _ ((hC.hfin t (Set.mem_Ici.mpr ht.1) α hα).2)).symm
    rw [hrw]
    exact ENNReal.ofReal_le_ofReal (hC.hener t ht)
  exact tsum_weighted_trace_sq_le_of_globalData hq hp1 ((D.S eps).a t) hvel hreg hL2
    (ENNReal.ofReal D.M) hE F

/-! ## B3 — the same bound at the `ε → 0` limit -/

/-- **R11 item B3 — the finite-subsum bound passes to the `ε → 0` limit, termwise.**

Each summand is a continuous function of `a^ε(t, 0, k, tk)`, which converges to
`bareTrace (H.globalCoeff t) t k` along `𝓝[>] 0`
(`Limit.EpsilonLimitSetup.regZeroMoment_tendsto_limitCoeffRep`, plus the carrier's
horizon-agreement `Limit.GlobalEquationFamily.globalCoeff_eq_limitCoeffRep`). A **finite** sum of
convergent nets converges to the sum of the limits, so `le_of_tendsto` against the ε-uniform
bound gives the same bound in the limit. This is the step that needs no Fatou machinery, and it
is why B1 is stated over a `Finset`.

Faithfulness: exact. -/
theorem GlobalEquationFamily.tsum_weighted_trace_sq_le {P : LDParameters d}
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (htn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T) {B : ℝ≥0∞}
    (hunif : ∀ F : Finset (LatticeVec d), ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∑ k ∈ F, ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
            (t • latticeToEuclidean k)
          * ‖((H.horizon n).toEpsilonLimitSetup.S eps).a t 0 k (t • latticeToEuclidean k)‖) ^ 2)
        ≤ B)
    (F : Finset (LatticeVec d)) :
    ∑ k ∈ F, ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
          (t • latticeToEuclidean k) * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2)
      ≤ B := by
  classical
  set D : EpsilonLimitSetup P := (H.horizon n).toEpsilonLimitSetup with hD
  have hcoeff : H.globalCoeff t = D.limitCoeffRep t :=
    H.globalCoeff_eq_limitCoeffRep hq hq0 n ht htn
  -- each summand converges
  have hterm : ∀ k : LatticeVec d,
      Filter.Tendsto (fun eps : ℝ =>
          ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
              (t • latticeToEuclidean k) * ‖(D.S eps).a t 0 k (t • latticeToEuclidean k)‖) ^ 2))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
            (t • latticeToEuclidean k) * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2))) := by
    intro k
    have hlim := D.regZeroMoment_tendsto_limitCoeffRep htn k (t • latticeToEuclidean k)
    have hbare : bareTrace (H.globalCoeff t) t k
        = D.limitCoeffRep t k (t • latticeToEuclidean k) := by
      rw [bareTrace, hcoeff]
    rw [hbare]
    have hreal : Filter.Tendsto (fun eps : ℝ =>
        (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
          * ‖(D.S eps).a t 0 k (t • latticeToEuclidean k)‖) ^ 2)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
          * ‖D.limitCoeffRep t k (t • latticeToEuclidean k)‖) ^ 2)) :=
      ((tendsto_const_nhds.mul hlim.norm).pow 2)
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  -- a finite sum of convergent nets converges to the sum of the limits
  have hsum := tendsto_finsetSum F fun k _ => hterm k
  exact le_of_tendsto hsum (hunif F)

/-- **R11 item B4 — `Limit.ScatteringData.hstream` at the global carrier.**

The summands are squares, hence nonnegative, and
`Limit.GlobalEquationFamily.tsum_weighted_trace_sq_le` bounds every finite partial sum by one
finite constant.

**This is the single binding obstruction `MATH-R10-global-scatteringdata` records.**

Faithfulness: exact. -/
theorem GlobalEquationFamily.summable_weighted_trace_sq {P : LDParameters d}
    (H : GlobalEquationFamily P) {t : ℝ} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ F : Finset (LatticeVec d),
      ∑ k ∈ F, ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
            (t • latticeToEuclidean k) * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2) ≤ B) :
    Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
        * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2 :=
  summable_of_finset_sum_ofReal_le (fun _ => sq_nonneg _) hB hbound

/-! ## B4 — `Limit.ScatteringData.hstream` at the global carrier -/

/-- **R11 item B4 — the `ℓ²_k` summability of the weighted density trace at the global
carrier**, i.e. `Limit.ScatteringData.hstream` at `f := H.globalMomentRep`.

The three hypotheses about the regularized family are exactly the three conjuncts
`Limit.exists_globalEquationFamily_of_residual` returns about its own family `S`, transported to
the carrier's horizon `n` by the pin it also returns; the constant is the carrier's own class
constant, which the residual route pins to the residual's `M`.

**This is the single binding obstruction `MATH-R10-global-scatteringdata` records**, and the
route is the one the R11 blueprint's math-check finding 2 identifies: the `ℓ²_k` bound comes from
the velocity-moment `L²` energy through `FieldTrace.tsum_fiber_sup_le`, *not* from a pointwise
Gevrey bound at the limit — at radius exactly `λ†(t)` the weight cancels the decay and leaves a
non-summable polynomial.

Faithfulness: exact. -/
theorem GlobalEquationFamily.summable_weighted_globalTrace_sq {P : LDParameters d}
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    {t : ℝ} (ht : 0 ≤ t) {M : ℝ}
    (hM : (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.M = M)
    (hsm : ∀ eps : ℝ, 0 < eps → ∀ k : LatticeVec d, ContDiff ℝ ∞ fun ζ : X d =>
      ((H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.S eps).a t 0 k (xToEuclidean ζ))
    (hvel : ∀ eps : ℝ, 0 < eps →
      IsVelocityMomentFamily (((H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.S eps).a t))
    (hgev : ∀ eps : ℝ, 0 < eps → ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin
          (((H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.S eps).a t α)) :
    Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
        * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2 := by
  classical
  set n : ℕ := Nat.ceil t + 1 with hn
  set D : EpsilonLimitSetup P := (H.horizon n).toEpsilonLimitSetup with hD
  have htn : t ∈ Set.Icc (0 : ℝ) D.T := H.mem_Icc_horizonCeil ht
  set B : ℝ≥0∞ :=
    (ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1))
      * ENNReal.ofReal M) ^ 2 with hB
  have hBtop : B ≠ ⊤ := by
    rw [hB]
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  -- the `ε`-uniform bound at the regularized family
  have hunif : ∀ F : Finset (LatticeVec d),
      ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∑ k ∈ F, ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
              (t • latticeToEuclidean k)
            * ‖(D.S eps).a t 0 k (t • latticeToEuclidean k)‖) ^ 2) ≤ B := by
    intro F
    filter_upwards [self_mem_nhdsWithin] with eps heps
    obtain ⟨lwin, Gwin, hlwin, hg⟩ := hgev eps heps
    have := tsum_weighted_trace_sq_le_reg D htn heps (hsm eps heps) (hvel eps heps) hlwin hg F
    rwa [hM] at this
  exact H.summable_weighted_trace_sq hBtop
    (H.tsum_weighted_trace_sq_le hq hq0 ht n htn hunif)

/-! ## B5 — `Limit.ScatteringData.hstreamMeas` at the global carrier -/

/-- **The global density trace is measurable in time**, at every mode.

Three measurable pieces: on `(0,∞)` the trace is differentiable
(`Limit.GlobalEquationFamily.hasDerivAt_globalTrace`) hence continuous; on `(−∞,0)` the carrier
vanishes by construction; and `{0}` is a single point. The middle two are why the statement is
about all of `ℝ` rather than a half-line, which is what `Limit.ScatteringData.hstreamMeas` asks
and what keeps that field's consumers untouched. -/
theorem GlobalEquationFamily.measurable_globalTrace {P : LDParameters d}
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q) (hq1 : 1 + q ≤ Nat.floor P.m)
    (k : LatticeVec d) :
    Measurable fun τ : ℝ => bareTrace (H.globalCoeff τ) τ k := by
  classical
  have hcont : ContinuousOn (fun τ : ℝ => bareTrace (H.globalCoeff τ) τ k) ({(0 : ℝ)}ᶜ) := by
    intro τ hτ
    have hne : τ ≠ 0 := by simpa using hτ
    have hat : ContinuousAt (fun τ : ℝ => bareTrace (H.globalCoeff τ) τ k) τ := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · -- below the origin the carrier vanishes, so the trace is locally constant
        have hzero : ∀ σ : ℝ, σ < 0 → bareTrace (H.globalCoeff σ) σ k = 0 := by
          intro σ hσ
          rw [bareTrace, H.globalCoeff_of_neg (not_le.mpr hσ)]
        have heq : (fun σ : ℝ => bareTrace (H.globalCoeff σ) σ k) =ᶠ[nhds τ]
            fun _ : ℝ => (0 : ℂ) :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun σ hσ => hzero σ hσ
        exact (continuousAt_const (y := (0 : ℂ))).congr heq.symm
      · exact (H.hasDerivAt_globalTrace hq hq1 hpos k).continuousAt
    exact hat.continuousWithinAt
  have hsub : Subsingleton ({(0 : ℝ)} : Set ℝ) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : (a : ℝ) = 0 := a.2
    have hb : (b : ℝ) = 0 := b.2
    rw [ha, hb]
  refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton (0 : ℝ)).compl ?_ ?_
  · exact (continuousOn_iff_continuous_restrict.mp hcont).measurable
  · rw [compl_compl]
    haveI : Subsingleton ({(0 : ℝ)} : Set ℝ) := hsub
    exact Subsingleton.measurable

/-- **R11 item B5 — `Limit.ScatteringData.hstreamMeas` at the global carrier.**

`streamDensityNorm` is `√` of a mode sum of squares; each summand is measurable in time because
the weight on the kinetic line is continuous
(`Limit.continuous_sobolevGevreyWeight_onLine`) and the trace is measurable
(`Limit.GlobalEquationFamily.measurable_globalTrace`), and the sum is measurable through
`Measurable.ennreal_tsum` after `Limit.tsum_eq_toReal_tsum_ofReal`.

Faithfulness: exact. -/
theorem GlobalEquationFamily.measurable_streamDensityNorm {P : LDParameters d}
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q) (hq1 : 1 + q ≤ Nat.floor P.m) :
    Measurable fun τ : ℝ => streamDensityNorm P (H.globalCoeff τ) τ := by
  classical
  have hterm : ∀ k : LatticeVec d, Measurable fun τ : ℝ =>
      ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P τ) P.s k (τ • latticeToEuclidean k)
        * ‖bareTrace (H.globalCoeff τ) τ k‖) ^ 2) := by
    intro k
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((continuous_sobolevGevreyWeight_onLine P k).measurable.mul
      (H.measurable_globalTrace hq hq1 k).norm).pow_const 2
  have hsum : Measurable fun τ : ℝ =>
      ∑' k : LatticeVec d,
        ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P τ) P.s k
          (τ • latticeToEuclidean k) * ‖bareTrace (H.globalCoeff τ) τ k‖) ^ 2) :=
    Measurable.tsum hterm
  have hfun : (fun τ : ℝ => streamDensityNorm P (H.globalCoeff τ) τ)
      = fun τ : ℝ => Real.sqrt
          ((∑' k : LatticeVec d,
            ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P τ) P.s k
              (τ • latticeToEuclidean k)
                * ‖bareTrace (H.globalCoeff τ) τ k‖) ^ 2)).toReal) := by
    funext τ
    rw [streamDensityNorm, Background.streamNormA]
    congr 1
    exact tsum_eq_toReal_tsum_ofReal fun _ => sq_nonneg _
  rw [hfun]
  exact Real.continuous_sqrt.measurable.comp hsum.ennreal_toReal

end

end Limit

end LandauDamping
