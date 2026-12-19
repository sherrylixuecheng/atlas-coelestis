import LandauDamping.Limit.RegCauchy.Main
import LandauDamping.Limit.Existence.Barrier.Gronwall

/-!
# P15 Layer D — vanishing of the regularized Cauchy bound

This module reads the conditional stability theorem quantitatively.  The honest three-term
remainder modulus tends to zero as both positive regularization scales tend to zero; consequently
the Grönwall right-hand side, and hence every fixed-time solution difference satisfying the
item-24 hypotheses, tends to zero.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open Filter Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- Positive pairs of regularization scales. -/
def positiveScalePairs : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

/-- The full regularized remainder modulus vanishes when both positive scales vanish.

All three incomparable contributions are retained: `jModulus`, `varpi`, and the quadratic
cross-scale streaming reserve. -/
theorem regRemModulus_tendsto (d : ℕ) (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) :
    Tendsto (fun p : ℝ × ℝ => regRemModulus d P q0 p.1 p.2)
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
  have hmaxFull : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => max p.1 p.2) (0, 0) :=
      continuousAt_fst.max continuousAt_snd
    simpa using hc.tendsto
  have hmax : Tendsto (fun p : ℝ × ℝ => max p.1 p.2)
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) :=
    hmaxFull.mono_left inf_le_left
  have hnu : 0 < nuOf P q0 := nuOf_pos hq0
  have hden : 0 < nuOf P q0 + 2 := by linarith
  have hexp1 : 0 < (2 * nuOf P q0 + 2) / (nuOf P q0 + 2) := by positivity
  have hexp2 : 0 < nuOf P q0 / (nuOf P q0 + 2) := by positivity
  have hpowNu : Tendsto
      (fun p : ℝ × ℝ => max p.1 p.2 ^ nuOf P q0)
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hnu.ne'] using
      ((Real.continuousAt_rpow_const 0 (nuOf P q0) (Or.inr hnu.le)).tendsto.comp hmax)
  have hpow1 : Tendsto
      (fun p : ℝ × ℝ =>
        max p.1 p.2 ^ ((2 * nuOf P q0 + 2) / (nuOf P q0 + 2)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hexp1.ne'] using
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hexp1.le)).tendsto.comp hmax)
  have hpow2 : Tendsto
      (fun p : ℝ × ℝ => max p.1 p.2 ^ (nuOf P q0 / (nuOf P q0 + 2)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hexp2.ne'] using
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hexp2.le)).tendsto.comp hmax)
  have hsq : Tendsto (fun p : ℝ × ℝ => max p.1 p.2 ^ 2)
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
    simpa using hmax.pow 2
  simpa only [regRemModulus, jModulus, varpi, zero_add, mul_zero, add_assoc] using
    (hmax.add hpowNu).add (hpow1.add (hpow2.const_mul 2) |>.add hsq)

/-- The scalar right-hand side of the regularized Cauchy estimate vanishes when both its initial
energy and forcing amplitude vanish. -/
theorem regCauchyBound_tendsto {ι : Type*} {l : Filter ι} {delta R : ι → ℝ}
    (hdelta : Tendsto delta l (𝓝 0)) (hR : Tendsto R l (𝓝 0))
    (card K t : ℝ) :
    Tendsto (fun i => Real.sqrt card
      * Real.sqrt (gronwallBound (delta i) K (card * (R i) ^ 2) t)) l (𝓝 0) := by
  have hE : Tendsto (fun i => card * (R i) ^ 2) l (𝓝 0) := by
    simpa using (hR.pow 2).const_mul card
  have hgr : Tendsto
      (fun i => gronwallBound (delta i) K (card * (R i) ^ 2) t) l (𝓝 0) := by
    by_cases hK : K = 0
    · simpa [gronwallBound, hK, mul_comm] using hdelta.add (hE.const_mul t)
    · have hfirst : Tendsto (fun i => delta i * Real.exp (K * t)) l (𝓝 0) := by
        simpa [mul_comm] using hdelta.const_mul (Real.exp (K * t))
      have hsecond : Tendsto
          (fun i => card * (R i) ^ 2 / K * (Real.exp (K * t) - 1)) l (𝓝 0) := by
        simpa [mul_comm] using (hE.div_const K).const_mul (Real.exp (K * t) - 1)
      simpa [gronwallBound, hK] using hfirst.add hsecond
  have hsqrt : Tendsto
      (fun i => Real.sqrt (gronwallBound (delta i) K (card * (R i) ^ 2) t))
      l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hgr
  simpa using hsqrt.const_mul (Real.sqrt card)

/-- **`eq:P15-cauchy-concl` (blueprint item 25).**

  At every fixed time in the common interval, a family satisfying the regularized class and energy
  licence is Cauchy as the two positive regularization scales vanish.  The
initial difference is allowed to depend on the scales, provided it vanishes in `xlowNorm`. -/
theorem reg_cauchy_tendsto (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (L : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegDiffLicense P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps eps' : ℝ, (S eps).f0 = (S eps').f0)
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hT0 : 0 ≤ T)
    (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (hdata : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a t alpha - (S p.2).a t alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
  let l : Filter (ℝ × ℝ) := 𝓝[positiveScalePairs] (0, 0)
  let card : ℝ := (multiIndexLeDeg d (Nat.floor P.m)).card
  let K : ℝ := cauchyGronRate P
    (regLinConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2))
  let R : ℝ × ℝ → ℝ := fun p =>
    CRem * (1 + T) ^ (q0 + 2) * regRemModulus d P q0 p.1 p.2 * M
  let delta : ℝ × ℝ → ℝ := fun p => sqXlow P q0 ((S p.1).a 0 - (S p.2).a 0)
  have hsqdata : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)) ^ 2)
      l (𝓝 0) := by
    simpa [l] using hdata.pow 2
  have hdelta : Tendsto delta l (𝓝 0) := by
    refine squeeze_zero' (g := fun p : ℝ × ℝ => xlowNorm P q0
      (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)) ^ 2)
      (Filter.Eventually.of_forall fun p => sqXlow_nonneg P q0 ((S p.1).a 0 - (S p.2).a 0))
      (Filter.Eventually.of_forall fun p => ?_) ?_
    · exact sqXlow_le_sq_xlowNorm P q0 ((S p.1).a 0 - (S p.2).a 0)
    · exact hsqdata
  have hq0 : q0Admissible P q0 := by
    exact (C 1 zero_lt_one).hq0
  have hmod : Tendsto (fun p : ℝ × ℝ => regRemModulus d P q0 p.1 p.2) l (𝓝 0) := by
    simpa [l] using regRemModulus_tendsto d P hq0
  have hR : Tendsto R l (𝓝 0) := by
    simpa [R, mul_assoc, mul_left_comm, mul_comm] using
      hmod.const_mul (CRem * (1 + T) ^ (q0 + 2) * M)
  have hrhs : Tendsto (fun p => Real.sqrt card
      * Real.sqrt (gronwallBound (delta p) K (card * (R p) ^ 2) t)) l (𝓝 0) :=
    regCauchyBound_tendsto hdelta hR card K t
  have hmaxFull : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => max p.1 p.2) (0, 0) :=
      continuousAt_fst.max continuousAt_snd
    simpa using hc.tendsto
  have hmax : Tendsto (fun p : ℝ × ℝ => max p.1 p.2) l (𝓝 0) := by
    exact hmaxFull.mono_left inf_le_left
  have hmaxLe : ∀ᶠ p in l, max p.1 p.2 ≤ 1 :=
    ((tendsto_order.1 hmax).2 1 zero_lt_one).mono fun _ hp => hp.le
  have hpos : ∀ᶠ p in l, p ∈ positiveScalePairs := by
    exact self_mem_nhdsWithin
  have hupper : ∀ᶠ p in l,
      xlowNorm P q0
          (fun alpha => mixedCoeffUncurry ((S p.1).a t alpha - (S p.2).a t alpha))
        ≤ Real.sqrt card
          * Real.sqrt (gronwallBound (delta p) K (card * (R p) ^ 2) t) := by
    filter_upwards [hpos, hmaxLe] with p hp hpmax
    simpa [card, K, R, delta, Pi.sub_apply] using
      reg_cauchy_stability P (S p.1) (S p.2) (C p.1 hp.1) (C p.2 hp.2)
        (L p.1 p.2 hp.1 hp.2) (hf0 p.1 p.2) hT0 hpmax hconst
        (henergy p.1 p.2 hp.1 hp.2) t ht
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun p => xlowNorm_nonneg P q0
      (fun alpha => mixedCoeffUncurry ((S p.1).a t alpha - (S p.2).a t alpha)))
    hupper ?_
  simpa [l] using hrhs

end

end Limit

end LandauDamping
