import Coelestis.AMOPhysics.WeisskopfWignerExponentialMemory
import Coelestis.Plasma.LorentzianEquilibriumMemory

/-!
# AM-07 · Causal memory from a resonant Lorentzian bath

A normalized Lorentzian distribution on the whole real detuning axis
gives the exponential memory kernel by Fourier transformation. For
a given real solution of the causal Volterra amplitude equation,
the integrated lag satisfies a first-order auxiliary equation. This
yields the exponential Markov approximation with error at most
(2γ/λ) for positive loss rate γ and bath width λ.

The continuum density and real resonant amplitude equation are inputs.
The full detuning axis, and therefore the exact kernel, are model
assumptions. Microscopic reduction and trajectory existence are
separate steps. For structured-reservoir context see Garraway (1997),
DOI 10.1103/PhysRevA.55.2290.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.AMOPhysics

/-- The real causal bath kernel with a unit-area positive-lag normalization. -/
noncomputable def weisskopfWignerLorentzianBathKernel (width τ : ℝ) : ℝ :=
  width * (∫ ω : ℝ, Complex.exp (-(Complex.I * τ) * (ω : ℂ)) *
    Coelestis.Elasticity.pnLorentzianSlope width ω).re

/-- Positive lags of the whole-axis spectral kernel have the exponential form. -/
theorem weisskopfWigner_lorentzian_bath_kernel (width τ : ℝ)
    (hWidth : 0 < width) (hτ : 0 ≤ τ) :
    weisskopfWignerLorentzianBathKernel width τ = width * Real.exp (-width * τ) := by
  have h := Coelestis.Plasma.lorentzian_streaming_transform width 1 τ hWidth hτ
  simpa only [weisskopfWignerLorentzianBathKernel, Complex.ofReal_one, mul_one, abs_one,
    Complex.ofReal_re] using congrArg (fun value : ℂ => width * value.re) h

/-- A supplied causal Volterra solution for the resonant Lorentzian continuum
obeys the same quantitative Markov bound as the auxiliary trajectory. -/
theorem weisskopfWigner_lorentzian_bath_markov_error (γ width T : ℝ) (c : ℝ → ℝ)
    (hγ : 0 < γ) (hWidth : 0 < width) (hCont : Continuous c) (hc0 : c 0 = 1)
    (hc : ∀ u ∈ Icc 0 T, HasDerivAt c
      (-γ * ∫ s in (0 : ℝ)..u, weisskopfWignerLorentzianBathKernel width (u - s) * c s) u)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    |c t - Real.exp (-γ * t)| ≤ 2 * γ / width := by
  let f (s : ℝ) := width * Real.exp (width * s) * c s
  let z (u : ℝ) := Real.exp (-width * u) * ∫ s in (0 : ℝ)..u, f s
  have hf : Continuous f := (by fun_prop : Continuous (fun s : ℝ => width * Real.exp (width * s))).mul hCont
  have hFactor (u : ℝ) : Real.exp (-width * u) * Real.exp (width * u) = 1 := by
    rw [← Real.exp_add, show -width * u + width * u = 0 by ring, Real.exp_zero]
  have hz (u : ℝ) : HasDerivAt z (width * (c u - z u)) u := by
    have hIntegral := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have hExp : HasDerivAt (fun s : ℝ => Real.exp (-width * s)) (-width * Real.exp (-width * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id' u).const_mul (-width)).exp
    apply (hExp.mul hIntegral).congr_deriv
    dsimp only [f, z]
    rw [show Real.exp (-width * u) * (width * Real.exp (width * u) * c u) = width * c u by
      calc
        _ = width * (Real.exp (-width * u) * Real.exp (width * u)) * c u := by ring
        _ = _ := by rw [hFactor, mul_one]]
    ring
  have hConvolution (u : ℝ) (hu : 0 ≤ u) :
      (∫ s in (0 : ℝ)..u, weisskopfWignerLorentzianBathKernel width (u - s) * c s) = z u := by
    dsimp only [z]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu] at hs
    change weisskopfWignerLorentzianBathKernel width (u - s) * c s =
      Real.exp (-width * u) * f s
    rw [weisskopfWigner_lorentzian_bath_kernel width (u - s) hWidth (sub_nonneg.mpr hs.2)]
    rw [show -width * (u - s) = -width * u + width * s by ring, Real.exp_add]
    dsimp only [f]
    ring
  exact weisskopfWigner_exponential_memory_markov_error γ width T c z hγ hWidth
    (fun u hu => by simpa only [hConvolution u hu.1] using hc u hu)
    (fun u _ => hz u) hc0 (by simp [z]) t ht

end Coelestis.AMOPhysics
