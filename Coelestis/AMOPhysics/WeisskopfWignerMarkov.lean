import Coelestis.AMOPhysics.WeisskopfWigner
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# AM-64 · Exponential amplitude from the Markov (pole) amplitude equation

Theory: in the Weisskopf–Wigner treatment the excited-state amplitude obeys
`ċ(t) = -∫₀ᵗ K(t - s) c(s) ds`. In the Markov (pole) approximation the memory kernel is
replaced by a local rate, which gives the amplitude equation
`ċ(t) = -(Γ/2 + iω₀) c(t)` for `t ≥ 0`, with `c(0) = 1`.

Setting and assumptions: `c : ℝ → ℂ` is continuous on `[0, ∞)`, has the right derivative
`-(Γ/2 + iω₀) c(t)` at every `t ≥ 0`, and starts normalized. `Γ` and `ω₀` are real; no sign
condition is needed for the uniqueness step itself.

Version: the result removes the hypothesis `hAmplitude` of AM-07.1–AM-07.6 in favour of the
Markov amplitude equation. The Markov step is still a model input. For a normalized state with
finite energy variance evolving under a time-independent self-adjoint Hamiltonian in units
`ℏ = 1`, survival is `1 - (ΔH)² t² + o(t²)` near zero, excluding exact decay with `Γ > 0`.

Proof sketch: `g(t) = c(t) exp((Γ/2 + iω₀) t)` has right derivative zero on `[0, ∞)`, so it is
constant by `constant_of_has_deriv_right_zero`; `g(0) = 1`. The AM-07 Lorentzian, survival law
and mean lifetime then follow from the existing module.

Not covered: the memory-kernel equation, the flat-continuum (Friedrichs) model or the pole
approximation itself; non-exponential short- and long-time corrections.

Catalogue id: AM-64 (AM-64.1, AM-64.2). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Complex MeasureTheory Set

/-- The Markov amplitude equation with normalized initial value fixes the exponential
Weisskopf–Wigner amplitude for all nonnegative times. -/
theorem weisskopfWigner_amplitude_of_markov (c : ℝ → ℂ) (Γ ω₀ : ℝ)
    (hCont : ContinuousOn c (Ici 0))
    (hMarkov : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt c (-((Γ : ℂ) / 2 + (ω₀ : ℂ) * I) * c t) (Ici t) t)
    (hInit : c 0 = 1) :
    ∀ t : ℝ, 0 ≤ t → c t = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I) := by
  set a : ℂ := (Γ : ℂ) / 2 + (ω₀ : ℂ) * I with ha
  have hExp (t : ℝ) :
      HasDerivAt (fun s : ℝ => Complex.exp (a * s)) (Complex.exp (a * t) * a) t := by
    have h := (((hasDerivAt_id (t : ℂ)).const_mul a).cexp).comp_ofReal
    simpa using h
  have hg : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun r : ℝ => c r * Complex.exp (a * r)) 0 (Ici s) s := by
    intro s hs
    have h := (hMarkov s hs).mul (hExp s).hasDerivWithinAt
    convert h using 1
    ring
  have hExpCont : Continuous fun s : ℝ => Complex.exp (a * s) :=
    continuous_iff_continuousAt.2 fun s => (hExp s).continuousAt
  intro t ht
  have hConst := constant_of_has_deriv_right_zero
    ((hCont.mono Icc_subset_Ici_self).mul hExpCont.continuousOn)
    (fun s hs => hg s hs.1) t (right_mem_Icc.2 ht)
  have hgt : c t * Complex.exp (a * t) = 1 := by
    have h : c t * Complex.exp (a * t) = c 0 * Complex.exp (a * ((0 : ℝ) : ℂ)) := hConst
    rw [h, hInit]
    simp
  calc
    c t = c t * Complex.exp (a * t) * Complex.exp (-(a * t)) := by
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (-(a * t)) := by rw [hgt, one_mul]
    _ = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I) := by
      congr 1
      rw [ha]
      ring

/-- Under the Markov amplitude equation the power spectrum is the Lorentzian of AM-07.3,
with angular-frequency full width `Γ`. -/
theorem weisskopfWignerSpectrum_eq_of_markov (c : ℝ → ℂ) (Γ ω₀ ω : ℝ) (hΓ : 0 < Γ)
    (hCont : ContinuousOn c (Ici 0))
    (hMarkov : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt c (-((Γ : ℂ) / 2 + (ω₀ : ℂ) * I) * c t) (Ici t) t)
    (hInit : c 0 = 1) :
    weisskopfWignerSpectrum c ω = 1 / ((ω - ω₀) ^ 2 + Γ ^ 2 / 4) ∧
      (∫ t in Ioi (0 : ℝ), ‖c t‖ ^ 2) = 1 / Γ := by
  have hAmplitude := weisskopfWigner_amplitude_of_markov c Γ ω₀ hCont hMarkov hInit
  exact ⟨weisskopfWignerSpectrum_eq c Γ ω₀ ω hΓ hAmplitude,
    weisskopfWigner_mean_lifetime c Γ ω₀ hΓ hAmplitude⟩

end Coelestis.AMOPhysics
