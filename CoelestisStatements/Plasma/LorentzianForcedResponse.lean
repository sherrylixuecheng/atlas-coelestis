import CoelestisStatements.Plasma.LorentzianKineticVolterra
import Mathlib

/-!
# PL-08 · Resolvent for arbitrary free-streaming density

For a Lorentzian equilibrium, rescale the density by exp(a t).
The rescaled memory is a double primitive K of the rescaled density.
The derivative of sin(ω(t−s)) K'(s) + ω cos(ω(t−s)) K(s) recovers
the forcing against the sine kernel. This gives the causal resolvent
without differentiating the initial free-streaming profile.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.Plasma

noncomputable def lorentzianSineKernel (a ω u : ℝ) : ℂ :=
  ((Real.exp (-a*u) * Real.sin (ω*u) : ℝ) : ℂ)

/-- Exact inversion on the positive time axis, including ω = 0. -/
theorem lorentzian_forced_response (ρ g : ℝ → ℂ) (a ω : ℝ)
    (hr : Continuous ρ) (hg : Continuous g)
    (h : ∀ u : ℝ, 0 ≤ u → ρ u = g u +
      ∫ s in (0 : ℝ)..u, (-(ω : ℂ)^2) * ((u-s : ℝ) : ℂ) *
        (Real.exp (-a*(u-s)) : ℂ) * ρ s) (t : ℝ) (ht : 0 ≤ t) :
    ρ t = g t - (ω : ℂ) * ∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t-s) * g s := by
  let F := fun s : ℝ => (Real.exp (a*s) : ℂ) * ρ s
  let G := fun s : ℝ => (Real.exp (a*s) : ℂ) * g s
  let J := fun s : ℝ => ∫ r in (0 : ℝ)..s, F r
  let K := fun s : ℝ => ∫ r in (0 : ℝ)..s, J r
  have hf : Continuous F := by unfold F; fun_prop
  have hJ (s : ℝ) : HasDerivAt J (F s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hj := continuous_iff_continuousAt.mpr (fun s => (hJ s).continuousAt)
  have hK (s : ℝ) : HasDerivAt K (J s) s :=
    intervalIntegral.integral_hasDerivAt_right (hj.intervalIntegrable _ _)
      hj.aestronglyMeasurable.stronglyMeasurableAtFilter hj.continuousAt
  have hscale (u s : ℝ) : (Real.exp (a*u) : ℂ) * (Real.exp (-a*(u-s)) : ℂ) =
      (Real.exp (a*s) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show a*u + -a*(u-s) = a*s by ring]
  have hres (u : ℝ) (hu : 0 ≤ u) : F u = G u - (ω : ℂ)^2 * K u := by
    have ha (s : ℝ) : HasDerivAt (fun r : ℝ => ((u-r : ℝ) : ℂ)) (-1) s := by
      simpa using ((hasDerivAt_id' s).const_sub u).ofReal_comp
    have hm : (∫ s in (0 : ℝ)..u, ((u-s : ℝ) : ℂ) * F s) = K u := by
      have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (fun s _ => (ha s).continuousAt.continuousWithinAt) hj.continuousOn
        (fun s _ => ha s) (fun s _ => hJ s)
        (continuous_const.intervalIntegrable (a := (0 : ℝ)) (b := u)) (hf.intervalIntegrable 0 u)
      rw [intervalIntegral.integral_const_mul] at hi
      have hj0 : J 0 = 0 := by simp [J]
      simpa [hj0, K] using hi
    unfold F G
    rw [h u hu, mul_add, ← hm, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [F]
    rw [← hscale u s]
    ring
  let S := fun s : ℝ => (Real.sin (ω*(t-s)) : ℂ)
  let C := fun s : ℝ => (Real.cos (ω*(t-s)) : ℂ)
  have hS (s : ℝ) : HasDerivAt S (-(ω : ℂ) * C s) s := by
    convert (((hasDerivAt_id' s).const_sub t).const_mul ω).sin.ofReal_comp using 1
    simp [C, mul_comm]
  have hC (s : ℝ) : HasDerivAt C ((ω : ℂ) * S s) s := by
    convert (((hasDerivAt_id' s).const_sub t).const_mul ω).cos.ofReal_comp using 1
    simp [S, mul_comm]
  let e := (ω : ℂ)
  have hCInt : Continuous C := by unfold C; fun_prop
  have hSInt : Continuous S := by unfold S; fun_prop
  have hKInt : Continuous K := continuous_iff_continuousAt.mpr (fun s => (hK s).continuousAt)
  have stepOne : (∫ s in (0 : ℝ)..t, S s * F s) = e * ∫ s in (0 : ℝ)..t, C s * J s := by
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hSInt.continuousOn hj.continuousOn (fun s _ => hS s) (fun s _ => hJ s)
      ((continuous_const.mul hCInt).intervalIntegrable 0 t) (hf.intervalIntegrable 0 t)
    rw [show S t = 0 by simp [S], show J 0 = 0 by simp [J], zero_mul, mul_zero, sub_zero,
      zero_sub] at parts
    rw [parts, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have stepTwo : (∫ s in (0 : ℝ)..t, C s * J s) =
      K t - e * ∫ s in (0 : ℝ)..t, S s * K s := by
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hCInt.continuousOn hKInt.continuousOn (fun s _ => hC s) (fun s _ => hK s)
      ((continuous_const.mul hSInt).intervalIntegrable 0 t) (hj.intervalIntegrable 0 t)
    have endpoint : C t = 1 := by simp [C]
    have origin : K 0 = 0 := by simp [K]
    rw [endpoint, origin, one_mul, mul_zero, sub_zero] at parts
    rw [parts, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have hi' : (∫ s in (0 : ℝ)..t, S s * G s) = e * K t := by
    have relation : (∫ s in (0 : ℝ)..t, S s * G s) =
        ∫ s in (0 : ℝ)..t, (S s * F s + e^2 * (S s * K s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      change S s * G s = S s * F s + e^2 * (S s * K s)
      rw [hres s hs.1]
      dsimp only [e]
      ring
    have hLeft : IntervalIntegrable (fun s => S s * F s) volume 0 t :=
      (hSInt.mul hf).intervalIntegrable _ _
    have hRight : IntervalIntegrable (fun s => e^2 * (S s * K s)) volume 0 t :=
      (continuous_const.mul (hSInt.mul hKInt)).intervalIntegrable _ _
    rw [relation, intervalIntegral.integral_add hLeft hRight,
      intervalIntegral.integral_const_mul, stepOne, stepTwo]
    ring
  have hx : (Real.exp (a*t) : ℂ) *
      (∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t-s) * g s) = (ω : ℂ) * K t := by
    rw [← hi', ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [lorentzianSineKernel, S, G]
    rw [Complex.ofReal_mul, ← hscale t s]
    ring
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (a*t)).ne')
  rw [mul_sub, mul_left_comm _ (ω : ℂ), hx, ← mul_assoc, ← sq]
  exact hres t ht

end Coelestis.Plasma
