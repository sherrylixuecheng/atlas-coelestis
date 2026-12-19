import Mathlib
import Coelestis.Electromagnetism.CherenkovFiniteTrack

/-!
# EL-45 · Charge conservation for a straight track with stationary endpoints

For a C¹ spacetime test function restricted to the track axis, integration
of its derivative along the uniform-motion segment gives the difference
of its endpoint values. The same charge stays at rest at the initial
endpoint before departure and at the final endpoint after arrival.
Adding those two temporal contributions cancels the track endpoint
terms, giving the weak continuity equation. A phase test on the moving
segment also gives its exact Fourier endpoint term.
-/

set_option autoImplicit false
open Set intervalIntegral
open scoped ContDiff

namespace Coelestis.Electromagnetism

private theorem cherenkov_affine_line_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ψ : ℝ × ℝ → E) (hψ : ContDiff ℝ 1 ψ) (z₀ v t : ℝ) :
    HasDerivAt (fun s => ψ (s, z₀ + v * s))
      (fderiv ℝ ψ (t, z₀ + v * t) (1, v)) t := by
  have hLine : HasDerivAt (fun s : ℝ => (s, z₀ + v * s)) (1, v) t := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).const_mul v).const_add z₀)
  exact ((hψ.differentiable one_ne_zero) (t, z₀ + v * t)).hasFDerivAt.comp_hasDerivAt t hLine

private theorem cherenkov_affine_line_test {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ψ : ℝ × ℝ → E) (hψ : ContDiff ℝ 1 ψ)
    (z₀ v a b : ℝ) :
    (∫ t in a..b, fderiv ℝ ψ (t, z₀ + v * t) (1, v)) =
      ψ (b, z₀ + v * b) - ψ (a, z₀ + v * a) := by
  let line (t : ℝ) := (t, z₀ + v * t)
  let speed : ℝ × ℝ := (1, v)
  have hLine : Continuous line := by
    unfold line
    fun_prop
  have hCont : Continuous (fun t => fderiv ℝ ψ (line t) speed) :=
    ((hψ.continuous_fderiv one_ne_zero).comp hLine).clm_apply continuous_const
  exact integral_eq_sub_of_hasDerivAt (f := ψ ∘ line)
    (fun t _ => cherenkov_affine_line_deriv ψ hψ z₀ v t) (hCont.intervalIntegrable a b)

/-- The moving track alone has a departure and an arrival term in weak continuity. -/
theorem cherenkov_moving_track_endpoint_terms (ψ : ℝ × ℝ → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (q v T : ℝ) :
    q * (∫ t in -T..T, fderiv ℝ ψ (t, v * t) (1, v)) =
      q * (ψ (T, v * T) - ψ (-T, v * (-T))) := by
  simpa using congrArg (q * ·) (cherenkov_affine_line_test ψ hψ 0 v (-T) T)

/-- Stationary endpoint charge makes the complete finite straight track conserved. -/
theorem cherenkov_conserved_track_weak (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (q v T a b : ℝ)
    (hLeft : ψ (a, v * (-T)) = 0) (hRight : ψ (b, v * T) = 0) :
    q * (∫ t in a..(-T), fderiv ℝ ψ (t, v * (-T)) (1, 0)) +
      q * (∫ t in -T..T, fderiv ℝ ψ (t, v * t) (1, v)) +
      q * (∫ t in T..b, fderiv ℝ ψ (t, v * T) (1, 0)) = 0 := by
  have hA := cherenkov_affine_line_test ψ hψ (v * (-T)) 0 a (-T)
  have hB := cherenkov_affine_line_test ψ hψ (v * T) 0 T b
  simp only [zero_mul, add_zero, hLeft, hRight, sub_zero, zero_sub] at hA hB
  rw [hA, cherenkov_moving_track_endpoint_terms ψ hψ, hB]
  ring

/-- The Fourier transform of the moving part has the signed endpoint defect.
Multiplication by the detuning times i fixes the sign and normalization. -/
theorem cherenkov_fourier_track_endpoint_terms (T k : ℝ) :
    ((k : ℂ) * Complex.I) * cherenkovTrackAmplitude T k =
      Complex.exp (((k * T : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((k * (-T) : ℝ) : ℂ) * Complex.I) := by
  let F (t : ℝ) := Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)
  have hd (t : ℝ) : HasDerivAt F (((k : ℂ) * Complex.I) * F t) t := by
    have hArg : HasDerivAt (fun s : ℝ => ((k * s : ℝ) : ℂ) * Complex.I)
        ((k : ℂ) * Complex.I) t := by
      simpa using (((hasDerivAt_id' t).const_mul k).ofReal_comp.mul_const Complex.I)
    simpa [F, mul_comm] using hArg.cexp
  have hc : Continuous (fun t => ((k : ℂ) * Complex.I) * F t) := by
    unfold F
    fun_prop
  rw [cherenkovTrackAmplitude, ← intervalIntegral.integral_const_mul]
  exact integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable (-T) T)

end Coelestis.Electromagnetism
