import Coelestis.QuantumFieldTheory.UnruhDoublePoleJump

/-! A smooth test linear near coincidence gives a nonzero jump coefficient. -/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : Nonempty (ContDiffBump (0 : ℝ)) :=
  ⟨⟨1, 2, by norm_num, by norm_num⟩⟩

example (b : ContDiffBump (0 : ℝ)) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ,
      ((((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) ^ 2 -
        (((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹) ^ 2) * (x * b x : ℝ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi) : ℂ) * Complex.I)) := by
  let φ : ℝ → ℝ := fun x => x * b x
  have hφ : ContDiff ℝ 1 φ := contDiff_id.mul b.contDiff
  have hSupport : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have hNear : (id : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] φ := by
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [φ, show b x = 1 from hx]
  have hDeriv : deriv φ 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hNear.symm).deriv
  simpa only [φ, hDeriv, mul_one] using unruh_double_pole_jump φ hφ hSupport

end Coelestis.QuantumFieldTheory
