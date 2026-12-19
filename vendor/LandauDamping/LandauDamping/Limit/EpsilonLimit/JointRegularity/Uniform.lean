import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction
import LandauDamping.Limit.EpsilonLimit.PointwiseShear

/-!
# R8 Stage 2a — one Gevrey constant for the whole horizon

Stage 1 discharged the decay hypothesis of `ClassicalReconstruction.lean` **at each time
separately**: `EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep` produces the amplitude
`gevreySupConst d P t M` and the rate `lam P t`, both of which move with `t`.  Every statement of
Stage 1 fixes the time first, so that was enough there; nothing joint in `t` can be run off it.
The deferral register records this as the blocking half of
`MATH-R8-reconstruction-time-continuity`, and AGENTS.md's "constants uniform-by-type" rule says a
constant that a `t`-quantifier ranges over must be bound outside that quantifier.

**This module removes the obstruction outright, with no new estimate.**  Both parameters are
monotone in the time in the *favourable* direction on `[0, T]`:

* the rate `λ†` is **antitone** (`lam_le_lam_of_le`), because it is the tail integral
  `λ_∞ + aδ∫_t^∞⟨u⟩^{-1-a}` of a positive integrand — so `λ†(T) ≤ λ†(t)` and the exponential
  `e^{-λ†(t)⟨k,η⟩^s}` is dominated by `e^{-λ†(T)⟨k,η⟩^s}` at every horizon time;
* the amplitude `C_sup(d,⌊m⌋,λ†(t),s,σ−d)·M` is **monotone** in the rate (`Csup_mono_mu`, the P11
  monotonicity that already exists precisely so a single `τ`-independent constant can be named) —
  so it is dominated by its value at `t = 0`.

Hence the single pair

    (C, λ)  =  (gevreySupConst d P 0 M,  lam P T)

works simultaneously at every `t ∈ [0,T]`, and `hasMixedGevreyDecay_limitCoeffRep_horizon` is the
whole Stage-1 decay class re-derived at that pair.  The Gevrey order `P.s` is already `t`-free.

Nothing is lost that Stage 1 had: the horizon-uniform bound is weaker at each individual time (a
larger amplitude and a slower rate), but every statement Stage 1 proves from the pointwise class is
proved here too, because the class is the same class at a different pair.

Interval and regime: the compact horizon `[0, T]` of the setup, every lattice mode, every velocity
frequency.  Off the horizon `limitCoeffRep` is the zero totalization and the bound is vacuous
(it holds, but says nothing about a limit).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The Gevrey radius is antitone -/

/-- **`λ†` is antitone.**  `lam P t = λ_∞ + aδ·∫_{(t,∞)}⟨u⟩^{-1-a}` is a tail integral of a
strictly positive integrand, so enlarging the tail can only increase it: `t ≤ t'` gives
`λ†(t') ≤ λ†(t)`.

This is the fact that lets a *single* Gevrey rate serve the whole horizon — the rate at the far
endpoint `T` dominates every rate before it.  It is stated for all real `t ≤ t'`; no sign
restriction is needed, since `integrableOn_jbr_rpow_Ioi` holds at every basepoint. -/
theorem lam_le_lam_of_le (P : LDParameters d) {t t' : ℝ} (h : t ≤ t') :
    lam P t' ≤ lam P t := by
  have hsub : Set.Ioi t' ⊆ Set.Ioi t := Set.Ioi_subset_Ioi h
  have hmono : (∫ u in Set.Ioi t', jbr u ^ (-1 - P.a))
      ≤ ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a) := by
    refine setIntegral_mono_set (integrableOn_jbr_rpow_Ioi P t) ?_ hsub.eventuallySubset
    filter_upwards with u using (Real.rpow_pos_of_pos (jbr_pos u) _).le
  have hc : (0 : ℝ) ≤ P.a * P.delta := mul_nonneg P.ha_lo.le P.hdelta.le
  rw [lam_def, lam_def]
  have := mul_le_mul_of_nonneg_left hmono hc
  linarith

/-! ## The horizon-uniform amplitude -/

/-- The Gevrey sup amplitude is largest at the initial time, on `[0, ∞)`.

`Csup_mono_mu` is monotone in the Gevrey radius and `lam_le_lam_of_le` puts every later radius
below `λ†(0)`; the budget factor `M` is nonnegative. -/
theorem gevreySupConst_le_zero (P : LDParameters d) {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) :
    gevreySupConst d P t M ≤ gevreySupConst d P 0 M := by
  have hmu : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have hle : lam P t ≤ lam P 0 := lam_le_lam_of_le P ht
  have hCsup : Csup d (Nat.floor P.m) (lam P t) P.s (gevreySupOrder d P)
      ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (gevreySupOrder d P) :=
    Csup_mono_mu d (Nat.floor P.m) hmu hle P.s (gevreySupOrder_pos P).le
  exact mul_le_mul_of_nonneg_right hCsup hM

/-! ## The horizon-uniform decay of the landed representative -/

/-- **The Gevrey decay of `limitCoeffRep` at a single horizon-wide pair of constants.**

    ‖â₀(t, k, η)‖  ≤  gevreySupConst d P 0 M · e^{−λ†(T)·⟨k,η⟩^{P.s}}     for every `t ∈ [0,T]`.

Same inequality as `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le`, with both moving constants
replaced by their horizon extremes: the amplitude by its value at the initial time
(`gevreySupConst_le_zero`) and the rate by its value at the final time (`lam_le_lam_of_le`).  The
right-hand side no longer mentions `t`, which is the entire point. -/
theorem EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖D.limitCoeffRep t k eta‖
      ≤ gevreySupConst d P 0 D.M * Real.exp (-(lam P D.T * mixedBracket k eta ^ P.s)) := by
  have hq : d < 2 * Nat.floor P.m := (D.C 1 one_pos).hq
  have hbase := D.norm_limitCoeffRep_gevrey_le ht k eta
  have hbr : (0 : ℝ) ≤ mixedBracket k eta ^ P.s :=
    (Real.rpow_pos_of_pos (mixedBracket_pos k eta) P.s).le
  have hamp : gevreySupConst d P t D.M ≤ gevreySupConst d P 0 D.M :=
    gevreySupConst_le_zero P ht.1 D.M_nonneg
  have hrate : lam P D.T ≤ lam P t := lam_le_lam_of_le P ht.2
  have hexp : Real.exp (-(lam P t * mixedBracket k eta ^ P.s))
      ≤ Real.exp (-(lam P D.T * mixedBracket k eta ^ P.s)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hrate hbr
    linarith
  refine hbase.trans ?_
  refine mul_le_mul hamp hexp (Real.exp_pos _).le ?_
  exact gevreySupConst_nonneg d P hq 0 D.M_nonneg

/-- **The horizon-uniform decay class.**  `limitCoeffRep t` belongs to `HasMixedGevreyDecay` at the
pair `(gevreySupConst d P 0 M, lam P T)` — *the same pair for every* `t ∈ [0,T]`.

This is the hypothesis every joint-in-time statement of `JointRegularity.lean` consumes, and it is
what `EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep` cannot supply: that one produces a pair
that moves with the time, so a family of instances of it carries no single majorant to run a
uniform-convergence or dominated-convergence argument against. -/
theorem EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    HasMixedGevreyDecay (D.limitCoeffRep t) (gevreySupConst d P 0 D.M) (lam P D.T) P.s where
  lam_pos := lam_pos P D.T
  s_pos := by have := P.hs_lo; linarith
  fiber_cont := fun k => D.continuous_limitCoeffRep_freq ht k
  norm_le := fun k eta => D.norm_limitCoeffRep_gevrey_le_horizon ht k eta

end

end Limit

end LandauDamping
