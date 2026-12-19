import Mathlib
import Coelestis.Microstructure.SurfaceDiffusionGroove

/-!
# MK-22 · Recover a Mullins groove from the biharmonic heat kernel

For a normalized even kernel K the slope is twice its upper tail times
the prescribed root slope. Integrate once more with the far-field value
fixed to zero. The kernel equation 4 K''' = x K gives the similarity
ODE by integrating the scaled second kernel derivative to infinity.
A bound on the single tail integral of (x - y) K(y) gives profile decay.
Only the half-mass and zero derivative at the origin are needed from parity.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace Coelestis.Microstructure

noncomputable def grooveTail (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, g y

noncomputable def grooveProfile (K : ℝ → ℝ) (s x : ℝ) : ℝ :=
  (2*s) * (x * grooveTail K x - grooveTail (fun y => y * K y) x)

private lemma groove_tail_deriv {g : ℝ → ℝ} (hc : Continuous g) (hi : Integrable g) (x : ℝ) :
    HasDerivAt (grooveTail g) (-g x) x := by
  have hlocal :
      grooveTail g =ᶠ[𝓝 x] (fun z => (∫ y in z..x, g y) + grooveTail g x) :=
    Eventually.of_forall fun z =>
      (intervalIntegral.integral_interval_add_Ioi (a := z) (b := x)
        hi.integrableOn hi.integrableOn).symm
  exact ((intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const
    (grooveTail g x)).congr_of_eventuallyEq hlocal

theorem groove_profile_decay {K : ℝ → ℝ} (hi : Integrable K)
    (hm : Integrable (fun y => y * K y)) (s : ℝ) :
    Tendsto (grooveProfile K s) atTop (𝓝 0) := by
  let window := fun x => ∫ y in Ioi x, (x - y) * K y
  have hprofile (x : ℝ) : grooveProfile K s x = (2*s) * window x := by
    unfold grooveProfile grooveTail window
    simp_rw [sub_mul]
    rw [integral_sub (hi.const_mul x).integrableOn hm.integrableOn, integral_const_mul]
  have hmajor : Tendsto (fun x => ∫ y in Ioi x, ‖y * K y‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hwindow : Tendsto window atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmajor
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hg : Integrable (fun y => (x - y) * K y) := by
      rw [show (fun y => (x - y) * K y) = (fun y => x * K y) - (fun y => y * K y)
        from funext fun y => sub_mul x y (K y)]
      exact (hi.const_mul x).sub hm
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hg.norm.integrableOn hm.norm.integrableOn measurableSet_Ioi ?_)
    intro y hy
    have hxy : x < y := hy
    rw [norm_mul, norm_mul, Real.norm_eq_abs (x - y), Real.norm_eq_abs y,
      abs_of_nonpos (sub_nonpos.mpr hxy.le), abs_of_nonneg (hx.trans hxy.le)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  simpa only [← hprofile, mul_zero] using hwindow.const_mul (2*s)

theorem groove_profile_deriv {K : ℝ → ℝ} (hc : Continuous K) (hi : Integrable K)
    (hm : Integrable (fun y => y * K y)) (s x : ℝ) :
    HasDerivAt (grooveProfile K s) (2*s * grooveTail K x) x := by
  let moment := fun y => y * K y
  have hterm : HasDerivAt (fun y => y * grooveTail K y)
      (grooveTail K x - moment x) x := by
    convert (hasDerivAt_id x).mul (groove_tail_deriv hc hi x) using 1
    · funext y
      rfl
    · change grooveTail K x - x * K x = 1 * grooveTail K x + x * -K x
      ring
  have hmoment : HasDerivAt (grooveTail moment) (-moment x) x :=
    groove_tail_deriv (continuous_id.mul hc) hm x
  have hdiff : HasDerivAt (fun y => y * grooveTail K y - grooveTail moment y)
      (grooveTail K x) x := by
    convert hterm.sub hmoment using 1
    rw [sub_neg_eq_add, sub_add_cancel]
  exact hdiff.const_mul (2*s)

theorem groove_profile_ode {K : ℝ → ℝ} (hc : ContDiff ℝ 2 K) (hi : Integrable K)
    (hm : Integrable (fun y => y * K y)) (hzero : deriv K 0 = 0)
    (hmass : grooveTail K 0 = 1/2)
    (hode : ∀ x, HasDerivAt (deriv (deriv K)) (x * K x / 4) x)
    (hdecay : Tendsto (deriv (deriv K)) atTop (𝓝 0)) (s : ℝ) :
    ContDiff ℝ 4 (grooveProfile K s) ∧ deriv (grooveProfile K s) 0 = s ∧
      iteratedDeriv 3 (grooveProfile K s) 0 = 0 ∧
      ∀ x, 4 * iteratedDeriv 4 (grooveProfile K s) x + grooveProfile K s x -
        x * deriv (grooveProfile K s) x = 0 := by
  let F := grooveProfile K s
  have h1 (x : ℝ) : HasDerivAt F (2*s * grooveTail K x) x :=
    groove_profile_deriv hc.continuous hi hm s x
  have hfirst : deriv F = fun x => 2*s * grooveTail K x :=
    funext fun x => (h1 x).deriv
  have h2 (x : ℝ) : HasDerivAt (deriv F) (-(2*s) * K x) x := by
    rw [hfirst]
    apply ((groove_tail_deriv hc.continuous hi x).const_mul (2*s)).congr_deriv
    ring
  have hsecond : deriv (deriv F) = fun x => -(2*s) * K x :=
    funext fun x => (h2 x).deriv
  have hShift (n : ℕ) (x : ℝ) :
      iteratedDeriv (n + 2) F x = -(2*s) * iteratedDeriv n K x := by
    rw [show n + 2 = (n + 1) + 1 by omega,
      iteratedDeriv_succ', iteratedDeriv_succ', hsecond, iteratedDeriv_const_mul_field]
  have hkernelTail (x : ℝ) :
      grooveTail (fun y => y * K y) x = -(4 * deriv (deriv K) x) := by
    have hscaled (y : ℝ) : HasDerivAt (fun z => 4 * deriv (deriv K) z) (y * K y) y := by
      apply ((hode y).const_mul 4).congr_deriv
      ring
    have hvanish : Tendsto (fun y => 4 * deriv (deriv K) y) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul (4 : ℝ)
    simpa only [grooveTail, zero_sub] using
      integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (fun y _ => hscaled y)
        hm.integrableOn hvanish
  change ContDiff ℝ 4 F ∧ deriv F 0 = s ∧ iteratedDeriv 3 F 0 = 0 ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hC2 : ContDiff ℝ 2 (deriv (deriv F)) := by
      rw [hsecond]
      exact contDiff_const.mul hc
    have hC3 : ContDiff ℝ 3 (deriv F) :=
      (contDiff_succ_iff_deriv (n := 2)).mpr
        ⟨fun x => (h2 x).differentiableAt, by simp, hC2⟩
    exact (contDiff_succ_iff_deriv (n := 3)).mpr
      ⟨fun x => (h1 x).differentiableAt, by simp, hC3⟩
  · rw [(h1 0).deriv, hmass]
    ring
  · rw [show 3 = 1 + 2 by rfl, hShift, iteratedDeriv_one, hzero, mul_zero]
  · intro x
    change 4 * iteratedDeriv 4 F x + F x - x * deriv F x = 0
    rw [show 4 = 2 + 2 by rfl, hShift, hfirst]
    change 4 * (-(2*s) * iteratedDeriv 2 K x) + grooveProfile K s x -
      x * (2*s * grooveTail K x) = 0
    rw [show iteratedDeriv 2 K = deriv (deriv K) from by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    unfold grooveProfile
    rw [hkernelTail]
    ring

end Coelestis.Microstructure
