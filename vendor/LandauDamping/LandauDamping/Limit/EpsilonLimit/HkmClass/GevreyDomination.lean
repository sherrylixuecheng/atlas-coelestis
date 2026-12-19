import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentL2
import LandauDamping.Limit.EpsilonLimit.JointRegularity.Uniform
import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitEquation

/-!
# R9 item (b3), Stage 0 — the two verification checks the scoping pass flagged

`_formalization/r9_pairlevel_licenses.blueprint.md`'s Stage 0 asks two questions *before* any
pair-level licence is attempted, because `_formalization/r9_pairlevel_licenses_scoping.md` flags
them as the two places a surprise could still hide.  Both are answered here **constructively**,
each by a theorem rather than by an appeal to plausibility.

## Check 1 — is the `ε`-limit Gevrey amplitude uniform in `t` on the horizon?

Yes, and at *both* ends of the bound.  `Limit.gevreySupConst_le_zero`
(`EpsilonLimit/JointRegularity/Uniform.lean`) settles the amplitude at the zeroth moment and
`Limit.gevreyMomentSupConst_le_zero` (`HkmClass/LimitEquation.lean`) settles it at every retained
one, so that half of the check was **already landed**.  What was missing is the statement that
keeps the *exponential*, which is what a majorant argument needs.  The mechanism is entirely
structural:

* the amplitude `C_sup(d, q, λ†(t), s, σ−d)·M` is **nondecreasing in the Gevrey radius**
  (`Limit.Csup_mono_mu`) and `λ†` is **antitone** (`Limit.lam_le_lam_of_le`), so `λ†(t) ≤ λ†(0)`
  puts every horizon amplitude below its value at the initial time — that half is the landed
  `Limit.gevreyMomentSupConst_le_zero` (`HkmClass/LimitEquation.lean`), and needed nothing new;
* the *rate* moves the other way — `λ†(T) ≤ λ†(t)` for `t ≤ T` — so replacing `λ†(t)` by `λ†(T)`
  only weakens the exponential, and weakening is the direction a majorant needs.

So `EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep_horizon` exhibits **one** pair
`(C, λ) = (gevreyMomentSupConst d P q 0 M, λ†(T))` serving every `t ∈ [0,T]` and every retained
moment inside the trace budget.  Nothing grows with `t`.

## Check 2 — does residual (b)'s `q₀ > d` threshold survive a Gevrey weight?

**No — the threshold is an artefact of the polynomial majorant and disappears entirely.**  The
comparison is exact and is worth stating as such, since the register entry
`MATH-P15a-uniqueness-assembly` records the threshold as "not negotiable":

* `Limit.integrable_mixedBracket_rpow_neg_coeffMeasure` (`Barrier/EnergyDeriv.lean`) integrates
  `⟨k,η⟩^{−2q₀}` against `count ⊗ volume` and is **false at `q₀ ≤ d`** — that is the threshold
  `Limit.integrable_energyDomFun` inherits;
* `Limit.integrable_gevreyMajorant_coeffMeasure` below integrates `⟨k,η⟩^{ρ}·e^{−λ⟨k,η⟩^{s}}`
  against the same measure **at every `ρ ≥ 0`, with no relation between `ρ` and `d`**.

The proof is the one-line Gevrey split, done once: halve the exponential, spend the first half on
the whole polynomial weight *plus* the two convergence factors
(`Limit.exp_neg_mul_rpow_le_rpow_neg` at the order `ρ + d + 1`), and keep the second half for the
lattice sum.  What is left is `⟨η⟩^{−(d+1)}` in the fibre (`Limit.integrable_jbr_rpow_neg`,
threshold `d < d+1`, always true) times `e^{−(λ/2)⟨k⟩^{s}}` on the lattice
(`Limit.summable_exp_neg_mul_latticeBracket_rpow`).  Neither factor is a threshold on `ρ`; the
polynomial has already been paid for.

⚠ **What this does and does not license.**  It says the *frequency-space integrability* half of
residual (b) is free once both slots of the energy derivative carry a Gevrey majorant.  It says
nothing about a slot carrying only an `Limit.EnvBound` at a finite order — there the threshold is
real, and the margin has to come from the class's own spare orders
(`Limit.pmidOf q0 d = q₀ + d + 1`) instead.

## Interval and regime

Check 1: every `t ∈ [0,T]`, every retained `β` with `|β| + q ≤ ⌊P.m⌋` and `d < 2q`; the amplitude
is read at `t = 0` and the rate at `t = T`.  Check 2: every Gevrey rate `λ > 0`, every Gevrey
exponent `s > 0`, every polynomial order `ρ ≥ 0`, every dimension `d` — no threshold anywhere.

## Source

No source label: both statements are internal verification checks of
`_formalization/r9_pairlevel_licenses.blueprint.md` Stage 0.  Register entry
`MATH-P15a-uniqueness-assembly` (residuals (b) and (c)).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## Check 1 — the horizon-uniform Gevrey pair at every retained moment -/

/-- **The Gevrey decay of every retained limiting moment, at a single horizon-wide pair of
constants.**

    ‖â_β(t, k, η)‖  ≤  gevreyMomentSupConst d P q 0 M · e^{−λ†(T)·⟨k,η⟩^{P.s}} ,   t ∈ [0,T] .

`EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon` is the case `β = 0`, `q = ⌊P.m⌋`.  The
right-hand side no longer mentions `t`, which is **Stage 0 check 1** of
`_formalization/r9_pairlevel_licenses.blueprint.md`: the amplitude is read at the initial time
(`gevreyMomentSupConst_le_zero`) and the rate at the final time (`Limit.lam_le_lam_of_le`), and
neither extreme depends on the time at which the bound is applied.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitSetup.norm_limitMomentRep_gevrey_le_horizon {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖D.limitMomentRep beta t k eta‖
      ≤ gevreyMomentSupConst d P q 0 D.M
          * Real.exp (-(lam P D.T * mixedBracket k eta ^ P.s)) := by
  have hbase := D.norm_limitMomentRep_gevrey_le ht hq hbeta k eta
  have hbr : (0 : ℝ) ≤ mixedBracket k eta ^ P.s :=
    (Real.rpow_pos_of_pos (mixedBracket_pos k eta) P.s).le
  have hamp : gevreyMomentSupConst d P q t D.M ≤ gevreyMomentSupConst d P q 0 D.M :=
    gevreyMomentSupConst_le_zero P ht.1 D.M_nonneg
  have hrate : lam P D.T ≤ lam P t := lam_le_lam_of_le P ht.2
  have hexp : Real.exp (-(lam P t * mixedBracket k eta ^ P.s))
      ≤ Real.exp (-(lam P D.T * mixedBracket k eta ^ P.s)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hrate hbr
    linarith
  refine hbase.trans ?_
  refine mul_le_mul hamp hexp (Real.exp_pos _).le ?_
  exact gevreyMomentSupConst_nonneg d P hq 0 D.M_nonneg

/-- **The horizon-uniform decay class at every retained moment.**

`D.limitMomentRep β t` belongs to `Limit.HasMixedGevreyDecay` at the pair
`(gevreyMomentSupConst d P q 0 M, λ†(T))` — *the same pair for every* `t ∈ [0,T]` and every
retained `β` inside the trace budget.  This is the object every uniform-in-`t` argument downstream
consumes, and it is what `EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep` cannot supply.

Faithfulness: exact (an implication between landed statements; no source label). -/
theorem EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep_horizon {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) :
    HasMixedGevreyDecay (D.limitMomentRep beta t) (gevreyMomentSupConst d P q 0 D.M)
      (lam P D.T) P.s where
  lam_pos := lam_pos P D.T
  s_pos := by have := P.hs_lo; linarith
  fiber_cont := fun k => D.continuous_limitMomentRep_freq hq ht hbeta k
  norm_le := fun k eta => D.norm_limitMomentRep_gevrey_le_horizon ht hq hbeta k eta

/-! ## Check 2 — the Gevrey majorant on the product measure carries no threshold -/

/-- **The Gevrey majorant profile** `⟨k,η⟩^{ρ}·e^{−λ⟨k,η⟩^{s}}`, as a function of the coefficient
index.  A named function, never evaluated; the point of the module is that it is integrable at
*every* `ρ ≥ 0`. -/
def gevreyMajorant (d : ℕ) (lam s rho : ℝ) : CoeffIndex d d → ℝ :=
  fun p => mixedBracket p.1 p.2 ^ rho * Real.exp (-(lam * mixedBracket p.1 p.2 ^ s))

theorem gevreyMajorant_nonneg (d : ℕ) (lam s rho : ℝ) (p : CoeffIndex d d) :
    0 ≤ gevreyMajorant d lam s rho p :=
  mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (Real.exp_pos _).le

theorem measurable_gevreyMajorant (d : ℕ) (lam s rho : ℝ) :
    Measurable (gevreyMajorant d lam s rho) := by
  refine measurable_weight_uncurry (W := fun k eta =>
    mixedBracket k eta ^ rho * Real.exp (-(lam * mixedBracket k eta ^ s))) ?_
  intro k
  exact (measurable_sobolevWeight rho k).mul
    (Real.measurable_exp.comp (((measurable_sobolevWeight s k).const_mul lam).neg))

/-- **The Gevrey split**, pointwise: one half of the exponential pays for the whole polynomial
weight *and* leaves `⟨η⟩^{−(d+1)}`; the other half survives as the lattice tail.

    ⟨k,η⟩^{ρ}·e^{−λ⟨k,η⟩^{s}}
        ≤  K(λ/2, s, ρ+d+1) · ⟨η⟩^{−(d+1)} · e^{−(λ/2)·⟨k⟩^{s}} .

Faithfulness: exact (helper; no source label). -/
theorem gevreyMajorant_le {lam s rho : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hrho : 0 ≤ rho)
    (p : CoeffIndex d d) :
    gevreyMajorant d lam s rho p
      ≤ gevreyTailConst (lam / 2) s (rho + ((d : ℝ) + 1))
          * (jbr p.2 ^ (-((d : ℝ) + 1)) * Real.exp (-(lam / 2 * latticeBracket p.1 ^ s))) := by
  set x : ℝ := mixedBracket p.1 p.2 with hxdef
  have hx : (0 : ℝ) < x := mixedBracket_pos p.1 p.2
  have hQ : (0 : ℝ) ≤ rho + ((d : ℝ) + 1) := by positivity
  have hK : (0 : ℝ) ≤ gevreyTailConst (lam / 2) s (rho + ((d : ℝ) + 1)) :=
    (gevreyTailConst_pos (by linarith) hs hQ).le
  have hxr : (0 : ℝ) ≤ x ^ rho := Real.rpow_nonneg hx.le _
  -- split the exponential into two halves
  have hsplit : Real.exp (-(lam * x ^ s))
      = Real.exp (-(lam / 2 * x ^ s)) * Real.exp (-(lam / 2 * x ^ s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  -- the first half pays for the polynomial weight and leaves `x ^ (-(d+1))`
  have hfirst : x ^ rho * Real.exp (-(lam / 2 * x ^ s))
      ≤ gevreyTailConst (lam / 2) s (rho + ((d : ℝ) + 1)) * x ^ (-((d : ℝ) + 1)) := by
    have hstep := exp_neg_mul_rpow_le_rpow_neg (c := lam / 2) (s := s) (by linarith) hs hQ hx
    have hmul := mul_le_mul_of_nonneg_left hstep hxr
    refine hmul.trans_eq ?_
    rw [← mul_assoc, mul_comm (x ^ rho) (gevreyTailConst (lam / 2) s (rho + ((d : ℝ) + 1))),
      mul_assoc, ← Real.rpow_add hx]
    congr 2
    ring
  -- the velocity bracket dominates the joint bracket at a negative order
  have hB : x ^ (-((d : ℝ) + 1)) ≤ jbr p.2 ^ (-((d : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_nonpos (jbr_pos p.2) (jbr_le_mixedBracket p.1 p.2)
      (neg_nonpos.mpr (by positivity))
  -- the second half survives as a lattice tail
  have hC : Real.exp (-(lam / 2 * x ^ s)) ≤ Real.exp (-(lam / 2 * latticeBracket p.1 ^ s)) := by
    refine Real.exp_le_exp.2 ?_
    have hlb : latticeBracket p.1 ^ s ≤ x ^ s :=
      Real.rpow_le_rpow (le_trans zero_le_one (one_le_latticeBracket p.1))
        (Background.latticeBracket_le_mixedBracket p.1 p.2) hs.le
    have := mul_le_mul_of_nonneg_left hlb (by linarith : (0 : ℝ) ≤ lam / 2)
    linarith
  calc gevreyMajorant d lam s rho p
      = (x ^ rho * Real.exp (-(lam / 2 * x ^ s))) * Real.exp (-(lam / 2 * x ^ s)) := by
        rw [gevreyMajorant, ← hxdef, hsplit, mul_assoc]
    _ ≤ (gevreyTailConst (lam / 2) s (rho + ((d : ℝ) + 1)) * x ^ (-((d : ℝ) + 1)))
          * Real.exp (-(lam / 2 * latticeBracket p.1 ^ s)) :=
        mul_le_mul hfirst hC (Real.exp_pos _).le
          (mul_nonneg hK (Real.rpow_nonneg hx.le _))
    _ ≤ (gevreyTailConst (lam / 2) s (rho + ((d : ℝ) + 1)) * jbr p.2 ^ (-((d : ℝ) + 1)))
          * Real.exp (-(lam / 2 * latticeBracket p.1 ^ s)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hB hK
    _ = gevreyTailConst (lam / 2) s (rho + ((d : ℝ) + 1))
          * (jbr p.2 ^ (-((d : ℝ) + 1)) * Real.exp (-(lam / 2 * latticeBracket p.1 ^ s))) := by
        ring

/-- **The split majorant is integrable on `count ⊗ volume`**: a summable lattice tail times an
integrable velocity fibre, assembled by Tonelli through
`CylinderFourier.lintegral_coeffMeasure_eq_tsum_lintegral`.

Faithfulness: exact (helper; no source label). -/
theorem integrable_latticeTail_mul_jbr_rpow_coeffMeasure (d : ℕ) {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) :
    Integrable (fun p : CoeffIndex d d =>
        jbr p.2 ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket p.1 ^ s)))
      (coeffMeasure d d) := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hfibint : Integrable (fun eta : EuclideanSpace ℝ (Fin d) => jbr eta ^ (-((d : ℝ) + 1)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := integrable_jbr_rpow_neg hd1
  have hmeasP : Measurable (fun p : CoeffIndex d d =>
      jbr p.2 ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket p.1 ^ s))) := by
    refine measurable_weight_uncurry (W := fun k eta =>
      jbr eta ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket k ^ s))) ?_
    intro k
    exact ((continuous_jbr_rpow (E := EuclideanSpace ℝ (Fin d))
      (-((d : ℝ) + 1))).measurable).mul measurable_const
  have hnn : ∀ p : CoeffIndex d d,
      (0 : ℝ) ≤ jbr p.2 ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket p.1 ^ s)) :=
    fun p => mul_nonneg (Real.rpow_nonneg (jbr_pos p.2).le _) (Real.exp_pos _).le
  refine ⟨hmeasP.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hfib : ∀ k : LatticeVec d,
      (∫⁻ eta : EuclideanSpace ℝ (Fin d),
          ‖jbr eta ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket k ^ s))‖ₑ)
        = ENNReal.ofReal (velBracketMass d ((d : ℝ) + 1)
            * Real.exp (-(c * latticeBracket k ^ s))) := by
    intro k
    have h1 : (∫⁻ eta : EuclideanSpace ℝ (Fin d),
          ‖jbr eta ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket k ^ s))‖ₑ)
        = ∫⁻ eta : EuclideanSpace ℝ (Fin d), ENNReal.ofReal
            (jbr eta ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket k ^ s))) :=
      lintegral_congr fun eta => Real.enorm_eq_ofReal (hnn (k, eta))
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hfibint.mul_const _)
      (Filter.Eventually.of_forall fun eta => hnn (k, eta)), integral_mul_const]
    rfl
  have hsummable : Summable (fun k : LatticeVec d =>
      velBracketMass d ((d : ℝ) + 1) * Real.exp (-(c * latticeBracket k ^ s))) :=
    (summable_exp_neg_mul_latticeBracket_rpow hc hs).mul_left _
  have hnn2 : ∀ k : LatticeVec d,
      (0 : ℝ) ≤ velBracketMass d ((d : ℝ) + 1) * Real.exp (-(c * latticeBracket k ^ s)) :=
    fun k => mul_nonneg (velBracketMass_nonneg d _) (Real.exp_pos _).le
  calc (∫⁻ p : CoeffIndex d d,
        ‖jbr p.2 ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket p.1 ^ s))‖ₑ
          ∂(coeffMeasure d d))
      = ∑' k : LatticeVec d, ∫⁻ eta : EuclideanSpace ℝ (Fin d),
          ‖jbr eta ^ (-((d : ℝ) + 1)) * Real.exp (-(c * latticeBracket k ^ s))‖ₑ :=
        lintegral_coeffMeasure_eq_tsum_lintegral hmeasP.enorm.aemeasurable
    _ = ∑' k : LatticeVec d, ENNReal.ofReal (velBracketMass d ((d : ℝ) + 1)
          * Real.exp (-(c * latticeBracket k ^ s))) := tsum_congr hfib
    _ = ENNReal.ofReal (∑' k : LatticeVec d, velBracketMass d ((d : ℝ) + 1)
          * Real.exp (-(c * latticeBracket k ^ s))) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn2 hsummable).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Stage 0, check 2 — the Gevrey majorant is integrable on the product measure at every
polynomial order, with no threshold.**

    ∫_{CoeffIndex} ⟨k,η⟩^{ρ}·e^{−λ⟨k,η⟩^{s}} d(count ⊗ volume)  <  ∞ ,   every ρ ≥ 0 .

**Contrast this with `Limit.integrable_mixedBracket_rpow_neg_coeffMeasure`**, whose hypothesis
`(d : ℝ) < q₀` is exactly the threshold `MATH-P15a-uniqueness-assembly` residual (b) records as
"not negotiable": there the only decay available is the polynomial `⟨k,η⟩^{−2q₀}`, and the fibre
integral diverges at `q₀ ≤ d`.  Here there is no relation between `ρ` and `d` at all.  The Gevrey
tail pays for the polynomial *and* for both convergence factors, once.

Faithfulness: exact (an internal verification check; no source label). -/
theorem integrable_gevreyMajorant_coeffMeasure (d : ℕ) {lam s rho : ℝ} (hlam : 0 < lam)
    (hs : 0 < s) (hrho : 0 ≤ rho) :
    Integrable (gevreyMajorant d lam s rho) (coeffMeasure d d) := by
  have hmajor : Integrable (fun p : CoeffIndex d d =>
      gevreyTailConst (lam / 2) s (rho + ((d : ℝ) + 1))
        * (jbr p.2 ^ (-((d : ℝ) + 1)) * Real.exp (-(lam / 2 * latticeBracket p.1 ^ s))))
      (coeffMeasure d d) :=
    (integrable_latticeTail_mul_jbr_rpow_coeffMeasure d (by linarith) hs).const_mul _
  refine Integrable.mono' hmajor (measurable_gevreyMajorant d lam s rho).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (gevreyMajorant_nonneg d lam s rho p)]
  exact gevreyMajorant_le hlam hs hrho p

/-- **The usable form of check 2**: any measurable function of the coefficient index dominated by a
constant multiple of the Gevrey majorant is integrable, at every polynomial order.

This is the shape residual (b) consumes — `Limit.sq_sobolevNormQ_hasDerivAt`'s domination slot asks
for an integrable majorant of the frequency-wise energy derivative, and the energy derivative at
order `q` is bounded by `2·⟨k,η⟩^{2q}·‖h‖·‖F‖`, i.e. by a Gevrey majorant at `ρ = 2q` as soon as
both slots carry a Gevrey bound.

Faithfulness: exact (helper; no source label). -/
theorem integrable_of_le_gevreyMajorant {f : CoeffIndex d d → ℝ}
    (hf : AEStronglyMeasurable f (coeffMeasure d d)) {K lam s rho : ℝ} (hlam : 0 < lam)
    (hs : 0 < s) (hrho : 0 ≤ rho)
    (hle : ∀ p : CoeffIndex d d, ‖f p‖ ≤ K * gevreyMajorant d lam s rho p) :
    Integrable f (coeffMeasure d d) :=
  Integrable.mono' ((integrable_gevreyMajorant_coeffMeasure d hlam hs hrho).const_mul K) hf
    (Filter.Eventually.of_forall hle)

end

end Limit

end LandauDamping
