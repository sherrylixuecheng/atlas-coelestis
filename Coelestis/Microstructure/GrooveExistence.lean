import Coelestis.Microstructure.GrooveKernelEquation
import Coelestis.Microstructure.GrooveKernelMass
import Coelestis.Microstructure.GrooveKernelSolution

/-!
# MK-22 · Existence of a linear Mullins groove on the half-line

Dilate the Schwartz multiplier exp(-ξ^4) by 2π and take the real
Fourier transform. Schwartz multiplication gives the first moment,
and twice multiplying by the frequency factor gives the decaying
second derivative required by the tail construction.
This solves the small-slope surface-diffusion problem for any prescribed
root slope and B > 0. It does not assert uniqueness without energy hypotheses.
-/

set_option autoImplicit false
open Real MeasureTheory Filter
open scoped SchwartzMap Topology
namespace Coelestis.Microstructure

theorem groove_solution_exists {B : ℝ} (hB : 0 < B) (s : ℝ) :
    ∃ h : ℝ → ℝ → ℝ, GrooveSolution B s h := by
  let c := 2 * π
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let dilation := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  let unitMultiplier := grooveMultiplier 1 (le_refl 1)
  let dilated := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ dilation unitMultiplier
  let f : 𝓢(ℝ, ℂ) := dilated.postcompCLM Complex.ofRealCLM
  have hvalue (x : ℝ) : f x = (Real.exp (-((c * x)^4)) : ℂ) := by
    change (grooveWeight 1 (dilation x) : ℂ) = _
    rw [ContinuousLinearEquiv.unitsEquivAut_apply]
    simp [grooveWeight, mul_comm c x]
  have hzero : f 0 = 1 := by rw [hvalue]; simp
  have heven (x : ℝ) : f (-x) = f x := by
    rw [hvalue, hvalue]
    congr 2
    ring
  have hderiv (x : ℝ) : HasDerivAt f (-4 * (2 * (π : ℂ))^4 * x^3 * f x) x := by
    have hreal := ((((hasDerivAt_id x).const_mul c).pow 4).neg).exp
    have hcomplex := hreal.ofReal_comp
    simp only [Pi.neg_apply, Pi.pow_apply, id_eq, mul_one, Nat.reduceSub, Nat.cast_ofNat] at hcomplex
    rw [show (fun y : ℝ => (Real.exp (-((c * y)^4)) : ℂ)) = (f : ℝ → ℂ) by
      exact funext fun y => (hvalue y).symm] at hcomplex
    apply hcomplex.congr_deriv
    rw [hvalue]
    dsimp [c]
    push_cast
    ring
  let K := grooveRealKernel f
  have hmoment : Integrable (fun x => x * K x) := by
    have h := (SchwartzMap.smulLeftCLM ℝ (fun x : ℝ => x) K).integrable (μ := volume)
    simpa only [SchwartzMap.smulLeftCLM_apply Function.HasTemperateGrowth.id',
      Pi.smul_def, smul_eq_mul] using h
  have hFourierDeriv (g : 𝓢(ℝ, ℂ)) :
      deriv (grooveRealKernel g) = (grooveRealKernel (grooveFreq g) : ℝ → ℝ) :=
    funext fun x => (groove_real_kernel_deriv g x).deriv
  have hdecay : Tendsto (deriv (deriv K)) atTop (𝓝 0) := by
    change Tendsto (deriv (deriv (grooveRealKernel f))) atTop (𝓝 0)
    rw [hFourierDeriv, hFourierDeriv]
    exact (grooveRealKernel (grooveFreq (grooveFreq f))).tendsto_cocompact.mono_left
      atTop_le_cocompact
  obtain ⟨htail, hroot⟩ := groove_kernel_mass f hzero heven
  refine ⟨grooveFromKernel K B s, ?_⟩
  exact groove_solution_from_kernel (K.smooth 2) K.integrable hmoment hroot htail
    (groove_fourier_ode f hderiv) hdecay hB s

end Coelestis.Microstructure
