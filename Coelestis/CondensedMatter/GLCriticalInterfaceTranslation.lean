import Coelestis.CondensedMatter.GLCriticalWholeLine
import Coelestis.CondensedMatter.GLPlanarFirstIntegral

/-!
# CD-20 · Translation uniqueness on the positive critical planar branch

The order parameter stays in (0,1) and the magnetic potential is positive.
Both fields obey the critical Bogomolny equations on the real line, with the
superconducting left endpoint (1,0). The first integral fixes the magnetic
potential as a function of the order parameter. In the existing global
clock coordinate, each admissible trajectory has unit speed, with one
free parameter corresponding to spatial translation.

This covers the positive critical branch. Noncritical minimizers and the
three-dimensional Ginzburg–Landau functional are separate problems.
Catalogue id: CD-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Positive critical planar Bogomolny profiles normalized at the
superconducting left endpoint. -/
def glPositiveCriticalProfile (f A : ℝ → ℝ) : Prop :=
  (∀ x, 0 < f x ∧ f x < 1 ∧ 0 < A x) ∧
    (∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2) x) ∧
    (∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x) ∧
    Tendsto f atBot (𝓝 1) ∧ Tendsto A atBot (𝓝 0)

private theorem profile_in_clock (e : ℝ ≃o ℝ)
    (he : ∀ x, HasDerivAt (fun t => e t) (glClockRate (e x))⁻¹ x)
    (f A : ℝ → ℝ) (h : glPositiveCriticalProfile f A) :
    ∃ c : ℝ, (∀ x, f x = glParam (e (x + c))) ∧
      (∀ x, A x = glCriticalPotential (f x)) := by
  obtain ⟨hRange, hF, hA, hFEnd, hAEnd⟩ := h
  let s (x : ℝ) := Real.log (-Real.log (f x))
  have hLog (x : ℝ) : 0 < -Real.log (f x) :=
    neg_pos.mpr (Real.log_neg (hRange x).1 (hRange x).2.1)
  have hExp (x : ℝ) : Real.exp (s x) = -Real.log (f x) := Real.exp_log (hLog x)
  have hParam (x : ℝ) : glParam (s x) = f x := by
    rw [glParam, hExp x, neg_neg, Real.exp_log (hRange x).1]
  have hPotential (x : ℝ) : A x = glCriticalPotential (f x) := by
    have hIntegral := gl_planar_first_integral_at_superconducting_endpoint f A
      (fun x => (hRange x).1) hF hA hFEnd hAEnd x
    have hRadicand : f x ^ 2 - 1 - 2 * Real.log (f x) = A x ^ 2 := by
      linarith
    rw [glCriticalPotential, hRadicand, Real.sqrt_sq (hRange x).2.2.le]
  have hClockPos (y : ℝ) : 0 < glClockRate y :=
    lt_of_lt_of_le (by norm_num) (gl_clock_rate_lower y)
  have hInv (y : ℝ) : HasDerivAt (fun t => e.symm t) (glClockRate y) y := by
    have hInverse := (he (e.symm y)).of_local_left_inverse e.symm.continuous.continuousAt
      (inv_ne_zero (hClockPos (e (e.symm y))).ne')
      (Eventually.of_forall fun t => e.apply_symm_apply t)
    simpa only [OrderIso.apply_symm_apply, inv_inv] using hInverse
  have hS (x : ℝ) : HasDerivAt s (glClockRate (s x))⁻¹ x := by
    apply (((hF x).log (hRange x).1.ne').neg.log (hLog x).ne').congr_deriv
    change (-(-(A x * f x) / Real.sqrt 2 / f x)) / (-Real.log (f x)) = _
    rw [glClockRate, hExp x, hParam x, ← hPotential x]
    field_simp [(hLog x).ne', (hRange x).1.ne', (hRange x).2.2.ne',
      show Real.sqrt 2 ≠ 0 by positivity] <;> ring
  have hUnit (x : ℝ) : HasDerivAt (fun y => e.symm (s y)) 1 x := by
    have h := (hInv (s x)).comp x (hS x)
    change HasDerivAt (fun y => e.symm (s y))
      (glClockRate (s x) * (glClockRate (s x))⁻¹) x at h
    rwa [mul_inv_cancel₀ (hClockPos (s x)).ne'] at h
  have hZero (x : ℝ) : HasDerivAt (fun y => e.symm (s y) - y) 0 x := by
    simpa only [sub_self] using (hUnit x).fun_sub (hasDerivAt_id' x)
  refine ⟨e.symm (s 0), ?_, hPotential⟩
  intro x
  have hConst := is_const_of_deriv_eq_zero (fun y => (hZero y).differentiableAt)
    (fun y => (hZero y).deriv) x 0
  have hTime : e.symm (s x) = x + e.symm (s 0) := by linarith
  have hCoordinate : s x = e (x + e.symm (s 0)) := by
    simpa only [OrderIso.apply_symm_apply] using congrArg (fun y : ℝ => e y) hTime
  rw [← hCoordinate, hParam x]

/-- Any two positive critical planar profiles differ by exactly one
translation, with the same translation for the amplitude and potential. -/
theorem gl_critical_profile_translate_unique (f A g B : ℝ → ℝ)
    (hf : glPositiveCriticalProfile f A) (hg : glPositiveCriticalProfile g B) :
    ∃! shift : ℝ, ∀ x : ℝ, f x = g (x + shift) ∧ A x = B (x + shift) := by
  obtain ⟨e, hClock⟩ := gl_inverse_clock
  obtain ⟨c, hfClock, hA⟩ := profile_in_clock e hClock f A hf
  obtain ⟨d, hgClock, hB⟩ := profile_in_clock e hClock g B hg
  have hParam : Function.Injective glParam := by
    intro x y hEq
    unfold glParam at hEq
    exact Real.exp_injective (neg_injective (Real.exp_injective hEq))
  have hShift (x : ℝ) : f x = g (x + (c - d)) := by
    rw [hfClock, hgClock]
    have hArg : x + c = x + (c - d) + d := by ring
    rw [hArg]
  refine ⟨c - d, fun x => ⟨hShift x, ?_⟩, ?_⟩
  · rw [hA, hB, hShift x]
  · intro shift hEq
    have hOrigin := (hEq 0).1
    simp only [hfClock, hgClock, zero_add] at hOrigin
    have hOffset := e.injective (hParam hOrigin)
    linarith

end Coelestis.CondensedMatter
