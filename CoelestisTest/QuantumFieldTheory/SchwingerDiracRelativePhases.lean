import Coelestis.QuantumFieldTheory.SchwingerDiracRelativePhases

/-! Checks for the reflection-fixed Schwinger relative amplitudes. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : ∃ u v : ℝ → ℂ, IsSchwingerDiracMode 1 0 0 u v ∧
    Complex.normSq (u (-(0 : ℝ) / 1)) + Complex.normSq (v (-(0 : ℝ) / 1)) = 1 ∧
    Tendsto v atBot (𝓝 0) := by
  let u : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (t : ℂ) ^ 2 / 2)
  let v : ℝ → ℂ := fun _ => 0
  refine ⟨u, v, ?_, ?_, tendsto_const_nhds⟩
  · intro t
    have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    refine ⟨(((ht.pow 2).const_mul (-Complex.I)).div_const 2).cexp.congr_deriv ?_, ?_⟩
    · simp only [u, v, Pi.pow_apply, zero_add, one_mul, Complex.ofReal_zero, mul_zero]
      ring
    · simpa [v] using (hasDerivAt_const (x := t) (c := (0 : ℂ)))
  · norm_num [u, v]

example : schwingerDiracRelativeAlpha 1 0 (fun _ => Complex.I) (fun _ => 1 / 2) =
    Complex.I := by
  unfold schwingerDiracRelativeAlpha
  ring

end Coelestis.QuantumFieldTheory
