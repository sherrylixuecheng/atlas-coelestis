import AnalysisBase.FunctionSpaces.WeightedL2Pointwise
import AnalysisBase.FunctionSpaces.GevreyGaussianScalar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Norm
import LandauDamping.Base.FieldTrace.Defs
import LandauDamping.Base.GevreySymbol.Split
import LandauDamping.Limit.EquilibriumBridge.SchwartzHigherMoments
import LandauDamping.Limit.EquilibriumBridge.SchwartzEnvelopes
import LandauDamping.Limit.EquilibriumBridge.MomentProfile
import LandauDamping.Limit.Existence.Gevrey.Envelope
import LandauDamping.Limit.Existence.HiClass

/-!
# Finite-order Gevrey envelopes for a Schwartz equilibrium

The displayed analytic weighted `L²` hypothesis supplies exponential pointwise decay for every
retained velocity moment.  Since the source Gevrey exponent is strictly sublinear, that linear
decay absorbs the `P.lam1` Gevrey weight.  Qualitative Schwartz seminorms enter only the envelope
constant.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace FunctionSpaces Geometry MeasureTheory MultiIndex PeriodicBox
open scoped BigOperators ContDiff ENNReal FourierTransform Topology

noncomputable section

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A Schwartz function is globally Lipschitz, with its first Schwartz seminorm as a bound. -/
theorem exists_lipschitzWith_schwartz
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    ∃ K : NNReal, LipschitzWith K g := by
  let K : NNReal := ⟨SchwartzMap.seminorm ℂ 0 1 g, apply_nonneg _ _⟩
  refine ⟨K, lipschitzWith_of_nnnorm_fderiv_le g.differentiable ?_⟩
  intro eta
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ g eta‖ ≤ SchwartzMap.seminorm ℂ 0 1 g
  simpa only [norm_iteratedFDeriv_one] using
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm (𝕜 := ℂ) g 1 eta)

/-- Linear exponential decay absorbs a positive-radius Gevrey weight with exponent strictly below
one. -/
theorem gevBound_zeroMode_of_exp_decay {P : LDParameters d} (hsstar : P.sstar < 1)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {a : FieldTrace.MixedCoeffField d d}
    (hzero : ∀ k : LatticeVec d, k ≠ 0 → ∀ eta, a k eta = 0)
    (hdec : ∀ eta : EuclideanSpace ℝ (Fin d),
      ‖a 0 eta‖ ≤ C * Real.exp (-(c * ‖eta‖))) :
    ∃ G : ℝ, 0 ≤ G ∧ GevBound P.lam1 P.sstar G a := by
  have hlam1 : 0 < P.lam1 := P.hlam2.trans P.hlam2inf |>.trans P.hlaminf1
  let delta : ℝ := c / (2 * P.lam1)
  have hdelta : 0 < delta := div_pos hc (by positivity)
  obtain ⟨Cr, hCr0, hCr⟩ := GevreyGaussianScalar.rpow_le_mul_add_const
    ((s_pos P).trans P.hs).le hsstar hdelta
  let G := C * Real.exp (P.lam1 * Cr + c / 2)
  refine ⟨G, mul_nonneg hC (Real.exp_pos _).le, ?_⟩
  intro k eta
  by_cases hk : k = 0
  · subst k
    rw [mixedBracket_zero_left]
    have hjle : jbr eta ≤ 1 + ‖eta‖ := jbr_le_one_add_norm eta
    have hr := hCr (jbr eta) (jbr_pos eta).le
    have hexponent : P.lam1 * jbr eta ^ P.sstar - c * ‖eta‖ ≤
        P.lam1 * Cr + c / 2 := by
      have hdid : P.lam1 * delta = c / 2 := by
        dsimp [delta]
        field_simp [hlam1.ne']
      calc
        P.lam1 * jbr eta ^ P.sstar - c * ‖eta‖
            ≤ P.lam1 * (delta * jbr eta + Cr) - c * ‖eta‖ := by
              gcongr
        _ ≤ P.lam1 * (delta * (1 + ‖eta‖) + Cr) - c * ‖eta‖ := by
              gcongr
        _ ≤ P.lam1 * Cr + c / 2 := by
              ring_nf at ⊢
              nlinarith [hdid, norm_nonneg eta]
    have hexp : Real.exp (P.lam1 * jbr eta ^ P.sstar) *
        Real.exp (-(c * ‖eta‖)) ≤ Real.exp (P.lam1 * Cr + c / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      Real.exp (P.lam1 * jbr eta ^ P.sstar) * ‖a 0 eta‖
          ≤ Real.exp (P.lam1 * jbr eta ^ P.sstar) *
              (C * Real.exp (-(c * ‖eta‖))) :=
            mul_le_mul_of_nonneg_left (hdec eta) (Real.exp_pos _).le
      _ = C * (Real.exp (P.lam1 * jbr eta ^ P.sstar) *
              Real.exp (-(c * ‖eta‖))) := by ring
      _ ≤ C * Real.exp (P.lam1 * Cr + c / 2) :=
            mul_le_mul_of_nonneg_left hexp hC
      _ = G := rfl
  · rw [hzero k hk eta, norm_zero, mul_zero]
    exact mul_nonneg hC (Real.exp_pos _).le

/-- Every retained analytic moment of a Schwartz equilibrium has a `P.lam1`, `P.sstar` Gevrey
envelope. -/
theorem exists_gevBound_analyticMomentFamilyOfSchwartz_one
    (P : LDParameters d) (hsstar : P.sstar < 1)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ} {lam0 : ℝ}
    (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (alpha : Fin d → ℕ) (halpha : (∑ i, alpha i) ≤ M0) :
    ∃ G : ℝ, 0 ≤ G ∧ GevBound P.lam1 P.sstar G
      (analyticMomentFamilyOfSchwartz f0 alpha) := by
  let g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
    (-Complex.I) ^ (∑ i, alpha i) •
      (𝓕 (momentSchwartz alpha f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
  have hgeq : ∀ eta, g eta = analyticMomentFamilyOfSchwartz f0 alpha 0 eta := by
    intro eta
    simp only [g, SchwartzMap.smul_apply, smul_eq_mul]
    exact (analyticMomentFamilyOfSchwartz_zero_eq_fourier_momentSchwartz f0 alpha eta).symm
  have hint : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖eta‖) * ‖g eta‖) ^ 2) := by
    have hbase := integrable_analyticWeight_sq_momentFamilyOfProfile le_rfl
      (contDiff_schwartzProfile f0) (hfin alpha halpha)
    simpa only [hgeq, analyticMomentFamilyOfSchwartz] using hbase
  obtain ⟨K, hK⟩ := exists_lipschitzWith_schwartz g
  let I : ℝ := ∫ eta, (Real.exp (lam0 * ‖eta‖) * ‖g eta‖) ^ 2
  let C := weightedL2PointwiseConst d lam0 K I
  let c := weightedL2PointwiseRate d lam0
  have hdecg : ∀ eta, ‖g eta‖ ≤ C * Real.exp (-(c * ‖eta‖)) := by
    intro eta
    exact norm_le_exp_decay_of_weightedL2 hK hlam0 hint eta
  apply gevBound_zeroMode_of_exp_decay hsstar (weightedL2PointwiseRate_pos hlam0)
    (weightedL2PointwiseConst_nonneg d lam0 K I)
  · intro k hk eta
    rw [analyticMomentFamilyOfSchwartz, momentFamilyOfProfile_apply,
      zeroModeIndicator_of_ne hk, zero_smul]
  · intro eta
    rw [← hgeq]
    exact hdecg eta

/-- One common Gevrey constant controls all moments through the retained order. -/
theorem exists_gevBound_analyticMomentFamilyOfSchwartz
    (P : LDParameters d) (hsstar : P.sstar < 1)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ} {lam0 : ℝ}
    (hm : Nat.floor P.m ≤ M0) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0)) :
    ∃ G0 : ℝ, 0 ≤ G0 ∧ ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound P.lam1 P.sstar G0 (analyticMomentFamilyOfSchwartz f0 alpha) := by
  classical
  let idx := multiIndexLeDeg d (Nat.floor P.m)
  have hexists : ∀ alpha ∈ idx, ∃ G : ℝ, 0 ≤ G ∧
      GevBound P.lam1 P.sstar G (analyticMomentFamilyOfSchwartz f0 alpha) := by
    intro alpha halpha
    exact exists_gevBound_analyticMomentFamilyOfSchwartz_one P hsstar f0 hlam0 hfin alpha
      ((mem_multiIndexLeDeg.mp halpha).trans hm)
  let G : (Fin d → ℕ) → ℝ := fun alpha =>
    if halpha : alpha ∈ idx then Classical.choose (hexists alpha halpha) else 0
  have hG0 : ∀ alpha ∈ idx, 0 ≤ G alpha := by
    intro alpha halpha
    simp only [G, dif_pos halpha]
    exact (Classical.choose_spec (hexists alpha halpha)).1
  have hG : ∀ alpha ∈ idx,
      GevBound P.lam1 P.sstar (G alpha) (analyticMomentFamilyOfSchwartz f0 alpha) := by
    intro alpha halpha
    simp only [G, dif_pos halpha]
    exact (Classical.choose_spec (hexists alpha halpha)).2
  let G0 := ∑ alpha ∈ idx, G alpha
  refine ⟨G0, Finset.sum_nonneg fun alpha halpha => hG0 alpha halpha, ?_⟩
  intro alpha halpha
  apply (hG alpha halpha).mono
  exact Finset.single_le_sum (fun beta hbeta => hG0 beta hbeta) halpha

/-- Joint qualitative envelope package for all retained equilibrium moments. -/
theorem exists_jointEnvelope_analyticMomentFamilyOfSchwartz
    (P : LDParameters d) (hsstar : P.sstar < 1)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ} {lam0 q : ℝ}
    (hm : Nat.floor P.m ≤ M0) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0)) :
    ∃ S : ℕ → ℝ, ∃ G0 : ℝ, Monotone S ∧ 0 ≤ G0 ∧
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        EnvBound q (S (∑ i, alpha i)) (analyticMomentFamilyOfSchwartz f0 alpha) ∧
          GevBound P.lam1 P.sstar G0 (analyticMomentFamilyOfSchwartz f0 alpha) := by
  obtain ⟨S, hSmono, hS⟩ := exists_envBound_analyticMomentFamilyOfSchwartz f0 q
  obtain ⟨G0, hG0, hG⟩ :=
    exists_gevBound_analyticMomentFamilyOfSchwartz P hsstar f0 hm hlam0 hfin
  exact ⟨S, G0, hSmono, hG0, fun alpha halpha => ⟨hS alpha, hG alpha halpha⟩⟩

/-- Source-facing class-data wrapper: the datum supplies only its own envelope fields, while the
Schwartz equilibrium fields are constructed here. -/
theorem exists_momentData_gevData_of_schwartz_equilibrium
    (P : LDParameters d) (hsstar : P.sstar < 1)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ} {lam0 q0 Gin : ℝ}
    (hm : Nat.floor P.m ≤ M0) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    {f_in : (Fin d → ℕ) → MixedCoeffField d d} {Sin : ℕ → ℝ}
    (hinvel : IsVelocityMomentFamily f_in)
    (hinsm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun zeta : X d =>
      f_in 0 m (xToEuclidean zeta)))
    (hinenv : ∀ alpha : Fin d → ℕ,
      EnvBound q0 (Sin (∑ i, alpha i)) (f_in alpha))
    (hinmono : Monotone Sin)
    (hingev : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound P.lam1 P.s Gin (f_in alpha)) :
    ∃ Sf0 : ℕ → ℝ, ∃ Gf0 : ℝ,
      MomentData d q0 Sf0 Sin (analyticMomentFamilyOfSchwartz f0) f_in ∧
        GevData d P Gf0 Gin (analyticMomentFamilyOfSchwartz f0) f_in := by
  obtain ⟨Sf0, hSf0mono, hSf0⟩ :=
    exists_envBound_analyticMomentFamilyOfSchwartz f0 (q0 + 1)
  obtain ⟨Gf0, -, hGf0⟩ :=
    exists_gevBound_analyticMomentFamilyOfSchwartz P hsstar f0 hm hlam0 hfin
  refine ⟨Sf0, Gf0, ?_, ?_⟩
  · exact
      { hf0vel := isVelocityMomentFamily_schwartz f0
        hf0sm := fun m => contDiff_analyticMomentFamilyOfSchwartz f0 0 m
        hf0env := hSf0
        hf0mono := hSf0mono
        hinvel := hinvel
        hinsm := hinsm
        hinenv := hinenv
        hinmono := hinmono }
  · exact { hf0gev := hGf0, hingev := hingev }

end

end LandauDamping.Limit
