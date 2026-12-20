import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# PL-08 · Damped response for a Lorentzian memory law

The supplied real electrostatic mode equation has free term C exp(-a t)
and self-consistent memory kernel -ω² (t-s) exp(-a (t-s)). We use the iterated
primitive of exp(a s) E(s) to represent the rescaled linear memory; the
integrals are oriented and the equation is posed on the whole real line.
After removing exp(-a t), two applications of the fundamental theorem of
calculus give an oscillator. Its zero-data difference from C cos(ωt) has
zero energy, yielding the exact mode and the decay bound for a > 0.
The memory law and free term are inputs; the kinetic Fourier transform
from a Lorentzian equilibrium and general initial data remain outside scope.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped Interval

/-- Exact real field for the exponential-linear memory law, including the
zero-frequency limit. The nested integral represents the linear memory
after multiplying the equation by the inverse damping factor. -/
theorem lorentzian_volterra_response
    (E : ℝ → ℝ) (a ω C : ℝ) (hE : Continuous E)
    (hEq : ∀ t : ℝ, Real.exp (a * t) * E t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E r))
    (t : ℝ) : E t = Real.exp (-a * t) * (C * Real.cos (ω * t)) := by
  let F : ℝ → ℝ := fun t => Real.exp (a * t) * E t
  let J : ℝ → ℝ := fun t => ∫ s in 0..t, F s
  have hF : Continuous F := by unfold F; fun_prop
  have hJ (s : ℝ) : HasDerivAt J (F s) s :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hJcont : Continuous J := continuous_iff_continuousAt.mpr
    (fun s => (hJ s).continuousAt)
  have hFderiv (s : ℝ) : HasDerivAt F (-(ω ^ 2) * J s) s := by
    have hprim : HasDerivAt (fun u => ∫ x in 0..u, J x) (J s) s :=
      intervalIntegral.integral_hasDerivAt_right (hJcont.intervalIntegrable _ _)
        hJcont.aestronglyMeasurable.stronglyMeasurableAtFilter hJcont.continuousAt
    rw [show F = (fun u => C - ω ^ 2 * (∫ x in 0..u, J x)) from funext hEq]
    simpa only [neg_mul] using (hprim.const_mul (ω ^ 2)).const_sub C
  have hF0 : F 0 = C := by simpa [F] using hEq 0
  by_cases hω : ω = 0
  · have hh : F t = C := by simpa [F, hω] using hEq t
    have h := congrArg (fun x => Real.exp (-a * t) * x) hh
    simpa [F, ← mul_assoc, ← Real.exp_add, show -a * t + a * t = 0 by ring, hω] using h
  · let D : ℝ → ℝ := fun s => F s - C * Real.cos (ω * s)
    let P : ℝ → ℝ := fun s => -(ω ^ 2) * J s + C * (Real.sin (ω * s) * ω)
    have hArg (s : ℝ) : HasDerivAt (fun u => ω * u) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have hD (s : ℝ) : HasDerivAt D (P s) s := by
      convert (hFderiv s).sub ((hArg s).cos.const_mul C) using 1
      simp only [P]
      ring
    have hP (s : ℝ) : HasDerivAt P (-(ω ^ 2) * D s) s := by
      convert ((hJ s).const_mul (-(ω ^ 2))).add
        (((hArg s).sin.mul_const ω).const_mul C) using 1
      simp only [D]
      ring
    have hEnergy (s : ℝ) :
        HasDerivAt (fun u => P u ^ 2 + ω ^ 2 * D u ^ 2) 0 s := by
      convert ((hP s).pow 2).add (((hD s).pow 2).const_mul (ω ^ 2)) using 1
      ring
    have hzero : P t ^ 2 + ω ^ 2 * D t ^ 2 = 0 := by
      have h := is_const_of_deriv_eq_zero (fun s => (hEnergy s).differentiableAt)
        (fun s => (hEnergy s).deriv) t 0
      simpa [P, D, J, hF0] using h
    have hprod : ω ^ 2 * D t ^ 2 = 0 := by
      have hn := sq_nonneg (P t)
      have hm := mul_nonneg (sq_nonneg ω) (sq_nonneg (D t))
      linarith
    have hz : D t = 0 := by
      simpa using (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hω)
    have hh : F t = C * Real.cos (ω * t) := sub_eq_zero.mp hz
    have h := congrArg (fun x => Real.exp (-a * t) * x) hh
    simpa [F, ← mul_assoc, ← Real.exp_add, show -a * t + a * t = 0 by ring] using h

/-- The field is bounded by the exponentially damped amplitude envelope. -/
theorem abs_lorentzian_volterra_response_le
    (E : ℝ → ℝ) (a ω C : ℝ) (hE : Continuous E)
    (hEq : ∀ t : ℝ, Real.exp (a * t) * E t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E r))
    (t : ℝ) : |E t| ≤ Real.exp (-a * t) * |C| := by
  rw [lorentzian_volterra_response E a ω C hE hEq t, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_nonneg _)

/-- The supplied Volterra law determines at most one continuous field. -/
theorem lorentzian_volterra_response_unique
    (E₁ E₂ : ℝ → ℝ) (a ω C : ℝ)
    (hE₁ : Continuous E₁) (hE₂ : Continuous E₂)
    (hEq₁ : ∀ t : ℝ, Real.exp (a * t) * E₁ t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E₁ r))
    (hEq₂ : ∀ t : ℝ, Real.exp (a * t) * E₂ t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E₂ r)) :
    E₁ = E₂ := by
  funext t
  rw [lorentzian_volterra_response E₁ a ω C hE₁ hEq₁ t,
    lorentzian_volterra_response E₂ a ω C hE₂ hEq₂ t]



/-- Statement mirror for the registered local proof. -/
theorem lorentzian_volterra_response_unique
    (E₁ E₂ : ℝ → ℝ) (a ω C : ℝ)
    (hE₁ : Continuous E₁) (hE₂ : Continuous E₂)
    (hEq₁ : ∀ t : ℝ, Real.exp (a * t) * E₁ t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E₁ r))
    (hEq₂ : ∀ t : ℝ, Real.exp (a * t) * E₂ t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E₂ r)) :
    E₁ = E₂ := by
  sorry

end Coelestis.Plasma
