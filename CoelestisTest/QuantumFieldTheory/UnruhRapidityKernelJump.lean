import Coelestis.QuantumFieldTheory.UnruhRapidityKernelJump

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

-- A compact test equal to x near zero detects the nonzero jump of the full kernel.
example :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    Tendsto (fun ε : ℝ => ∫ x : ℝ,
      (unruhRapidityKernel ((x : ℂ) + (ε : ℂ) * Complex.I) -
        unruhRapidityKernel ((x : ℂ) - (ε : ℂ) * Complex.I)) * (x * b x : ℝ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi) : ℂ) * Complex.I)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ (x : ℝ) := x * b x
  have hφ : ContDiff ℝ 1 φ := contDiff_id.mul b.contDiff
  have hSupport : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have hNear : φ =ᶠ[𝓝 (0 : ℝ)] (id : ℝ → ℝ) := by
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [φ, show b x = 1 from hx]
  have hDeriv : deriv φ 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hNear).deriv
  simpa only [φ, hDeriv, mul_one] using unruh_rapidity_kernel_jump φ hφ hSupport

example : unruhRapidityKernel (Complex.log 2) = 2 := by
  rw [unruhRapidityKernel, Complex.exp_log (by norm_num)]
  norm_num

end Coelestis.QuantumFieldTheory
