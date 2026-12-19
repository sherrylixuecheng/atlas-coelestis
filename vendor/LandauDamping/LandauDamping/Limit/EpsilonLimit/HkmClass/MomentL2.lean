import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentGevrey

/-!
# R9 Stage 1f — the class's `L²` and finiteness data **from a joint Gevrey bound**

`MATH-R9-limit-class-membership` records one half of `_formalization/r9_hk_m_uniqueness_class`'s
"free corollary" prediction as correct: the *size* data of `Limit.UnregClass` — fibrewise weighted
`L²` integrability, finiteness of the weighted coefficient square, and the numerical Sobolev bound
— follow from a pointwise joint Gevrey bound by domination alone, because an exponential beats
every polynomial.  (The other half, the naming identity, does **not**; that needed
`HkmClass/Naming.lean`.)

This module is that domination, done once and generically.  Its input is membership in
`Limit.HasMixedGevreyDecay` — the class `ClassicalReconstruction/Decay.lean` already isolates —
and its outputs are, in order, the three shapes `UnregClass.hL2`, `UnregClass.hfin` and
`UnregClass.hbound` ask for, at **every** Sobolev order `ρ ≥ 0` simultaneously.

## The mechanism, in one line

    ⟨k,η⟩^{2ρ}·e^{-2λ⟨k,η⟩^s}  ≤  K(λ,s,2ρ+d+1) · ⟨η⟩^{-(d+1)} · e^{-λ⟨k⟩^s} ,

the first factor integrable in `η` (`Limit.integrable_jbr_rpow_neg`, threshold `d < d+1`) and the
second summable in `k` (`Limit.summable_exp_neg_mul_latticeBracket_rpow`).  One Gevrey-tail
constant pays for the whole polynomial weight and still leaves the two convergence factors; that is
`Limit.exp_neg_mul_rpow_le_rpow_neg` spent once.  No `L²` hypothesis and no measurability
hypothesis enter beyond the fibre continuity `HasMixedGevreyDecay` already carries.

## What this does *not* give

`S3RegX` — hence `UnregClass.hS3`/`hS3mid` — is **not** among the outputs, and cannot be: its first
conjunct is `ContDiff ℝ ∞` of the weighted fibre, which is regularity, not size.  See the register
entry `MATH-R9-limit-class-membership` for what that costs at the `ε` limit.

## Interval and regime

Every Sobolev order `ρ ≥ 0`, every lattice mode, every velocity frequency; the Gevrey rate `λ > 0`
and order `s > 0` are the class's own, with no upper restriction on `s` (in particular the
project's `P.s ∈ (1/3, 1)` is covered, and so is the analytic endpoint).  The final section
instantiates at the `ε`-limit family, where the moment range is the **budgeted** one
`|β| + q ≤ ⌊P.m⌋`, `d < 2q`, and not the full retained range.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The two named constants -/

/-- **The fibre constant of the domination**: the square of the Gevrey amplitude times the
Gevrey-tail constant that pays for the polynomial weight `⟨k,η⟩^{2ρ}` *and* leaves `⟨η⟩^{-(d+1)}`
over.  A named constant, never evaluated. -/
def gevreyFibreConst (d : ℕ) (C lam s rho : ℝ) : ℝ :=
  C ^ 2 * gevreyTailConst lam s (2 * rho + ((d : ℝ) + 1))

theorem gevreyFibreConst_nonneg (d : ℕ) {C lam s rho : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hrho : 0 ≤ rho) : 0 ≤ gevreyFibreConst d C lam s rho :=
  mul_nonneg (sq_nonneg C)
    (gevreyTailConst_pos hlam hs (by positivity)).le

/-- **The total constant of the domination**: the fibre constant times the velocity-fibre mass
`∫⟨η⟩^{-(d+1)}dη` times the lattice tail `∑_k e^{-λ⟨k⟩^s}`.  This is the majorant of
`weightedCoeffSq` at the bare Sobolev weight of order `ρ`.  A named constant, never evaluated. -/
def gevreyCoeffBound (d : ℕ) (C lam s rho : ℝ) : ℝ :=
  gevreyFibreConst d C lam s rho * velBracketMass d ((d : ℝ) + 1)
    * ∑' k : LatticeVec d, Real.exp (-(lam * latticeBracket k ^ s))

/-! ## The pointwise domination -/

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- **The pointwise domination.**

    (⟨k,η⟩^ρ·‖a(k,η)‖)²  ≤  gevreyFibreConst · e^{-λ⟨k⟩^s} · ⟨η⟩^{-(d+1)} .

Three steps, each spending one landed fact: the decay bound squared, then
`Limit.exp_neg_mul_rpow_le_rpow_neg` at the order `2ρ + d + 1` against *one* of the two
exponential factors, then the joint-bracket splits `⟨η⟩ ≤ ⟨k,η⟩` and `⟨k⟩ ≤ ⟨k,η⟩` against the
other.

Faithfulness: exact (helper; no source label). -/
theorem sq_sobolevWeight_mul_norm_le (h : HasMixedGevreyDecay a C lam s) {rho : ℝ}
    (hrho : 0 ≤ rho) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    (sobolevWeight rho k xi * ‖a k xi‖) ^ 2
      ≤ gevreyFibreConst d C lam s rho * Real.exp (-(lam * latticeBracket k ^ s))
          * jbr xi ^ (-((d : ℝ) + 1)) := by
  have hx : (0 : ℝ) < mixedBracket k xi := mixedBracket_pos k xi
  have hEpos : (0 : ℝ) < Real.exp (-(lam * mixedBracket k xi ^ s)) := Real.exp_pos _
  have hq0 : (0 : ℝ) ≤ 2 * rho + ((d : ℝ) + 1) := by positivity
  have hK0 : (0 : ℝ) ≤ gevreyTailConst lam s (2 * rho + ((d : ℝ) + 1)) :=
    (gevreyTailConst_pos h.lam_pos h.s_pos hq0).le
  have hxr : (0 : ℝ) ≤ mixedBracket k xi ^ (2 * rho) := Real.rpow_nonneg hx.le _
  have hw : (sobolevWeight rho k xi) ^ 2 = mixedBracket k xi ^ (2 * rho) := by
    rw [sobolevWeight_apply, ← Real.rpow_natCast (mixedBracket k xi ^ rho) 2,
      ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  have hnorm2 : ‖a k xi‖ ^ 2
      ≤ C ^ 2 * (Real.exp (-(lam * mixedBracket k xi ^ s))
          * Real.exp (-(lam * mixedBracket k xi ^ s))) := by
    have h1 : ‖a k xi‖ ≤ C * Real.exp (-(lam * mixedBracket k xi ^ s)) := h.norm_le k xi
    calc ‖a k xi‖ ^ 2 ≤ (C * Real.exp (-(lam * mixedBracket k xi ^ s))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * (Real.exp (-(lam * mixedBracket k xi ^ s))
            * Real.exp (-(lam * mixedBracket k xi ^ s))) := by ring
  have hA : mixedBracket k xi ^ (2 * rho) * Real.exp (-(lam * mixedBracket k xi ^ s))
      ≤ gevreyTailConst lam s (2 * rho + ((d : ℝ) + 1))
          * mixedBracket k xi ^ (-((d : ℝ) + 1)) := by
    have hstep := exp_neg_mul_rpow_le_rpow_neg h.lam_pos h.s_pos hq0 hx
    have hmul := mul_le_mul_of_nonneg_left hstep hxr
    refine hmul.trans_eq ?_
    rw [← mul_assoc, mul_comm (mixedBracket k xi ^ (2 * rho))
      (gevreyTailConst lam s (2 * rho + ((d : ℝ) + 1))), mul_assoc, ← Real.rpow_add hx]
    congr 2
    ring
  have hB : mixedBracket k xi ^ (-((d : ℝ) + 1)) ≤ jbr xi ^ (-((d : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_nonpos (jbr_pos xi) (jbr_le_mixedBracket k xi)
      (neg_nonpos.mpr (by positivity))
  have hCle : Real.exp (-(lam * mixedBracket k xi ^ s))
      ≤ Real.exp (-(lam * latticeBracket k ^ s)) := by
    refine Real.exp_le_exp.2 ?_
    have hlb : latticeBracket k ^ s ≤ mixedBracket k xi ^ s :=
      Real.rpow_le_rpow (le_trans zero_le_one (one_le_latticeBracket k))
        (Background.latticeBracket_le_mixedBracket k xi) h.s_pos.le
    have := mul_le_mul_of_nonneg_left hlb h.lam_pos.le
    linarith
  calc (sobolevWeight rho k xi * ‖a k xi‖) ^ 2
      = mixedBracket k xi ^ (2 * rho) * ‖a k xi‖ ^ 2 := by rw [mul_pow, hw]
    _ ≤ mixedBracket k xi ^ (2 * rho)
          * (C ^ 2 * (Real.exp (-(lam * mixedBracket k xi ^ s))
              * Real.exp (-(lam * mixedBracket k xi ^ s)))) :=
        mul_le_mul_of_nonneg_left hnorm2 hxr
    _ = C ^ 2 * ((mixedBracket k xi ^ (2 * rho)
          * Real.exp (-(lam * mixedBracket k xi ^ s)))
            * Real.exp (-(lam * mixedBracket k xi ^ s))) := by ring
    _ ≤ C ^ 2 * ((gevreyTailConst lam s (2 * rho + ((d : ℝ) + 1))
          * mixedBracket k xi ^ (-((d : ℝ) + 1)))
            * Real.exp (-(lam * latticeBracket k ^ s))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        exact mul_le_mul hA hCle hEpos.le
          (mul_nonneg hK0 (Real.rpow_nonneg hx.le _))
    _ ≤ C ^ 2 * ((gevreyTailConst lam s (2 * rho + ((d : ℝ) + 1))
          * jbr xi ^ (-((d : ℝ) + 1)))
            * Real.exp (-(lam * latticeBracket k ^ s))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hB hK0
    _ = gevreyFibreConst d C lam s rho * Real.exp (-(lam * latticeBracket k ^ s))
          * jbr xi ^ (-((d : ℝ) + 1)) := by rw [gevreyFibreConst]; ring

/-! ## The fibre -/

/-- **The `hL2` shape.**  Every weighted moment fibre is in `L²`, at every Sobolev order `ρ ≥ 0`.

Faithfulness: exact (`UnregClass.hL2`'s shape, derived; no source label). -/
theorem integrable_sobolevFibre_sq (h : HasMixedGevreyDecay a C lam s) {rho : ℝ}
    (hrho : 0 ≤ rho) (k : LatticeVec d) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) => (sobolevWeight rho k xi * ‖a k xi‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hmeas : AEStronglyMeasurable
      (fun xi : EuclideanSpace ℝ (Fin d) => (sobolevWeight rho k xi * ‖a k xi‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (((measurable_sobolevWeight rho k).aestronglyMeasurable).mul (h.fiber_meas k).norm).pow 2
  have hmajor : Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      gevreyFibreConst d C lam s rho * Real.exp (-(lam * latticeBracket k ^ s))
        * jbr xi ^ (-((d : ℝ) + 1))) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_jbr_rpow_neg (d := d) hd1).const_mul _
  refine Integrable.mono' hmajor hmeas ?_
  filter_upwards with xi
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact h.sq_sobolevWeight_mul_norm_le hrho k xi

/-- The fibre `L²` mass obeys the lattice-Gevrey majorant, at every Sobolev order `ρ ≥ 0`. -/
theorem fibreSq_le (h : HasMixedGevreyDecay a C lam s) {rho : ℝ} (hrho : 0 ≤ rho)
    (k : LatticeVec d) :
    fibreSq rho a k
      ≤ gevreyFibreConst d C lam s rho * velBracketMass d ((d : ℝ) + 1)
          * Real.exp (-(lam * latticeBracket k ^ s)) := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hV : velBracketMass d ((d : ℝ) + 1)
      = ∫ eta : EuclideanSpace ℝ (Fin d), jbr eta ^ (-((d : ℝ) + 1)) := rfl
  have hmajor : Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      gevreyFibreConst d C lam s rho * Real.exp (-(lam * latticeBracket k ^ s))
        * jbr xi ^ (-((d : ℝ) + 1))) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_jbr_rpow_neg (d := d) hd1).const_mul _
  have hle := integral_mono (h.integrable_sobolevFibre_sq hrho k) hmajor
    (fun xi => h.sq_sobolevWeight_mul_norm_le hrho k xi)
  rw [fibreSq]
  refine hle.trans_eq ?_
  rw [integral_const_mul, hV]
  ring

/-- The fibre `L²` masses are summable over the lattice: the majorant is the Gevrey lattice tail. -/
theorem summable_fibreSq (h : HasMixedGevreyDecay a C lam s) {rho : ℝ} (hrho : 0 ≤ rho) :
    Summable (fun k : LatticeVec d => fibreSq rho a k) := by
  have hsum : Summable (fun k : LatticeVec d =>
      gevreyFibreConst d C lam s rho * velBracketMass d ((d : ℝ) + 1)
        * Real.exp (-(lam * latticeBracket k ^ s))) :=
    (summable_exp_neg_mul_latticeBracket_rpow (d := d) h.lam_pos h.s_pos).mul_left _
  exact Summable.of_nonneg_of_le (fun k => fibreSq_nonneg rho a k)
    (fun k => h.fibreSq_le hrho k) hsum

/-- The total fibre mass is at most the named constant. -/
theorem tsum_fibreSq_le (h : HasMixedGevreyDecay a C lam s) {rho : ℝ} (hrho : 0 ≤ rho) :
    ∑' k : LatticeVec d, fibreSq rho a k ≤ gevreyCoeffBound d C lam s rho := by
  have hmaj : Summable (fun k : LatticeVec d =>
      gevreyFibreConst d C lam s rho * velBracketMass d ((d : ℝ) + 1)
        * Real.exp (-(lam * latticeBracket k ^ s))) :=
    (summable_exp_neg_mul_latticeBracket_rpow (d := d) h.lam_pos h.s_pos).mul_left _
  calc ∑' k : LatticeVec d, fibreSq rho a k
      ≤ ∑' k : LatticeVec d, gevreyFibreConst d C lam s rho
          * velBracketMass d ((d : ℝ) + 1) * Real.exp (-(lam * latticeBracket k ^ s)) :=
        (h.summable_fibreSq hrho).tsum_le_tsum (fun k => h.fibreSq_le hrho k) hmaj
    _ = gevreyCoeffBound d C lam s rho := by
        rw [gevreyCoeffBound, tsum_mul_left]

/-! ## The total functional -/

/-- The weighted coefficient square **is** `ENNReal.ofReal` of the summed fibre masses. -/
theorem weightedCoeffSq_eq (h : HasMixedGevreyDecay a C lam s) {rho : ℝ} (hrho : 0 ≤ rho) :
    weightedCoeffSq (sobolevWeight rho) (mixedCoeffUncurry a)
      = ENNReal.ofReal (∑' k : LatticeVec d, fibreSq rho a k) := by
  have hint : ∀ k : LatticeVec d,
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) => (sobolevWeight rho k xi * ‖a k xi‖) ^ 2)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun k => h.integrable_sobolevFibre_sq hrho k
  have hstep : weightedCoeffSq (sobolevWeight rho) (mixedCoeffUncurry a)
      = ∑' k : LatticeVec d, ENNReal.ofReal (fibreSq rho a k) := by
    rw [weightedCoeffSq]
    exact tsum_congr fun k => lintegral_fibre_eq rho a k (hint k)
  rw [hstep, ENNReal.ofReal_tsum_of_nonneg (fun k => fibreSq_nonneg rho a k)
    (h.summable_fibreSq hrho)]

/-- **The `hfin` shape.**  The weighted coefficient square is finite, at every Sobolev order
`ρ ≥ 0`.

Faithfulness: exact (`UnregClass.hfin`'s shape, derived; no source label). -/
theorem weightedCoeffSq_ne_top (h : HasMixedGevreyDecay a C lam s) {rho : ℝ} (hrho : 0 ≤ rho) :
    weightedCoeffSq (sobolevWeight rho) (mixedCoeffUncurry a) ≠ ⊤ := by
  rw [h.weightedCoeffSq_eq hrho]
  exact ENNReal.ofReal_ne_top

/-- **The `hbound` shape, at one multi-index.**  The bare Sobolev norm of order `ρ` is at most the
square root of the named constant.

Faithfulness: exact (`UnregClass.hbound`'s per-index shape, derived; no source label). -/
theorem sobolevNormQ_le (h : HasMixedGevreyDecay a C lam s) {rho : ℝ} (hrho : 0 ≤ rho) :
    sobolevNormQ rho (mixedCoeffUncurry a) ≤ Real.sqrt (gevreyCoeffBound d C lam s rho) := by
  rw [sobolevNormQ, h.weightedCoeffSq_eq hrho,
    ENNReal.toReal_ofReal (tsum_nonneg fun k => fibreSq_nonneg rho a k)]
  exact Real.sqrt_le_sqrt (h.tsum_fibreSq_le hrho)

end HasMixedGevreyDecay

/-! ## The family level -/

/-- **The `hbound` shape, summed.**  A finite family of coefficient fields with a *common* Gevrey
amplitude has its sum-of-norms bounded by the cardinality times the single-index bound.

Stated over an arbitrary `Finset` because the `ε`-limit family satisfies the hypothesis on the
budgeted moment range `|β| + q ≤ ⌊m⌋`, not on the full retained range.

Faithfulness: exact (helper; no source label). -/
theorem sum_sobolevNormQ_le_of_gevreyDecay {A : (Fin d → ℕ) → MixedCoeffField d d}
    {C lam s rho : ℝ} (hrho : 0 ≤ rho) (S : Finset (Fin d → ℕ))
    (hdec : ∀ alpha ∈ S, HasMixedGevreyDecay (A alpha) C lam s) :
    ∑ alpha ∈ S, sobolevNormQ rho (mixedCoeffUncurry (A alpha))
      ≤ (S.card : ℝ) * Real.sqrt (gevreyCoeffBound d C lam s rho) := by
  calc ∑ alpha ∈ S, sobolevNormQ rho (mixedCoeffUncurry (A alpha))
      ≤ ∑ _alpha ∈ S, Real.sqrt (gevreyCoeffBound d C lam s rho) :=
        Finset.sum_le_sum fun alpha halpha => (hdec alpha halpha).sobolevNormQ_le hrho
    _ = (S.card : ℝ) * Real.sqrt (gevreyCoeffBound d C lam s rho) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **`UnregClass.hbound`'s exact shape**, whenever the joint Gevrey bound is available at *every*
retained multi-index with one common amplitude.

Faithfulness: exact (`UnregClass.hbound`'s shape at the order `ρ`, derived; no source label). -/
theorem xlowNorm_le_of_gevreyDecay (P : LDParameters d)
    {A : (Fin d → ℕ) → MixedCoeffField d d} {C lam s rho : ℝ} (hrho : 0 ≤ rho)
    (hdec : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), HasMixedGevreyDecay (A alpha) C lam s) :
    xlowNorm P rho (fun alpha => mixedCoeffUncurry (A alpha))
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
          * Real.sqrt (gevreyCoeffBound d C lam s rho) := by
  rw [xlowNorm_def]
  exact sum_sobolevNormQ_le_of_gevreyDecay hrho _ hdec

/-! ## At the `ε`-limit family -/

/-- **`UnregClass.hL2` at the `ε`-limit family**, at every Sobolev order `ρ ≥ 0` and every retained
moment inside the trace budget.

Faithfulness: exact (the class field's shape at the limit family; no source label). -/
theorem EpsilonLimitSetup.integrable_limitMomentRep_fibre_sq {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) {rho : ℝ} (hrho : 0 ≤ rho)
    (k : LatticeVec d) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight rho 0 0 k xi * ‖D.limitMomentRep beta t k xi‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  simp only [sobolevGevreyWeight_zero_zero]
  exact (D.hasMixedGevreyDecay_limitMomentRep ht hq hbeta).integrable_sobolevFibre_sq hrho k

/-- **`UnregClass.hfin` at the `ε`-limit family**, at every Sobolev order `ρ ≥ 0` and every
retained moment inside the trace budget.

Faithfulness: exact (the class field's shape at the limit family; no source label). -/
theorem EpsilonLimitSetup.weightedCoeffSq_limitMomentRep_ne_top {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) {rho : ℝ} (hrho : 0 ≤ rho) :
    weightedCoeffSq (sobolevWeight rho) (mixedCoeffUncurry (D.limitMomentRep beta t)) ≠ ⊤ :=
  (D.hasMixedGevreyDecay_limitMomentRep ht hq hbeta).weightedCoeffSq_ne_top hrho

/-- **`UnregClass.hbound` at the `ε`-limit family, on the budgeted moment range.**

    ∑_{|β| ≤ m'} ‖â_β(t)‖_{H^ρ}  ≤  #{|β| ≤ m'}·√(gevreyCoeffBound …) ,     m' + q ≤ ⌊P.m⌋ .

⚠ The index range is `m'`, **not** `⌊P.m⌋`: the Sobolev sup trace that produces the limit costs
`q > d/2` velocity moments, so the `ε` limit is controlled on a moment range shorter by exactly the
trace order.  `Limit.xmidNorm` sums over the full retained range, so this is *not* literally
`UnregClass.hbound` — see the register entry `MATH-R9-limit-class-membership`.

Faithfulness: weaker: `UnregClass.hbound`'s shape summed over the budgeted range
`|β| ≤ m'` with `m' + q ≤ ⌊P.m⌋`, rather than over the full retained range `|β| ≤ ⌊P.m⌋`, and with
the explicit constant `√(gevreyCoeffBound …)` in place of the class parameter `M`. -/
theorem EpsilonLimitSetup.sum_sobolevNormQ_limitMomentRep_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q m : ℕ} (hq : d < 2 * q)
    (hbudget : m + q ≤ Nat.floor P.m) {rho : ℝ} (hrho : 0 ≤ rho) :
    ∑ beta ∈ multiIndexLeDeg d m,
        sobolevNormQ rho (mixedCoeffUncurry (D.limitMomentRep beta t))
      ≤ ((multiIndexLeDeg d m).card : ℝ)
          * Real.sqrt (gevreyCoeffBound d (gevreyMomentSupConst d P q t D.M)
              (lam P t) P.s rho) := by
  refine sum_sobolevNormQ_le_of_gevreyDecay (A := fun beta => D.limitMomentRep beta t) hrho _ ?_
  intro beta hbetamem
  rw [mem_multiIndexLeDeg] at hbetamem
  exact D.hasMixedGevreyDecay_limitMomentRep ht hq (by omega)

end

end Limit

end LandauDamping
