import Coelestis.Electromagnetism.SilverMuellerPoyntingReciprocity

/-! EL-45 · Unit impedance and a nonzero transverse outgoing pair. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Matrix MeasureTheory Filter

example :
    (((![0, 0, 1] : Fin 3 → ℂ) ⨯₃ ![1, 0, 0]) - (1 : ℂ) • ![0, 1, 0]) = 0 := by
  ext j
  fin_cases j <;> norm_num [cross_apply, vecHead, vecTail]

example : silverMuellerPower 1 (fun _ => 0) ![0, 1, 0] = 1 := by
  norm_num [silverMuellerPower, Fin.sum_univ_three]

/-- Known answer: the Poynting power of the second pair below (`n × A₂ = −e₀`, `B₂ = −e₀ + r⁻¹ e₂`)
is `1` for every radius, although its residual `−r⁻¹ e₂` is non-zero. -/
example (r : ℝ) :
    (((![0, 0, 1] : Fin 3 → ℂ) ⨯₃ ![0, 1, 0]) ⬝ᵥ
      fun j => star ((![-1, 0, ((r⁻¹ : ℝ) : ℂ)] : Fin 3 → ℂ) j)).re = 1 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- Non-degenerate witness for `lorentz_reciprocity_of_silver_mueller_power`: one angular point
(Dirac measure), unit impedance `Z = 1`, normal `n = e₂`, the exact outgoing pair `A₁ = e₀`,
`B₁ = e₁` and the second pair `A₂ = e₁`, `B₂ = −e₀ + r⁻¹ e₂`, whose Silver–Müller residual is the
non-zero `−r⁻¹ e₂`, bounded by `η r = r⁻¹ → 0`. Both outgoing powers equal `1 = P`, and the
boundary pairing `n · (A₁ × B₂ − A₂ × B₁)` (the source, read at `r = 1`) is the same at every
radius, so the theorem applies and gives that it vanishes. -/
example :
    ∫ s, (fun _ : Unit => (![0, 0, 1] : Fin 3 → ℂ)) s ⬝ᵥ
      ((![1, 0, 0] : Fin 3 → ℂ) ⨯₃ ![-1, 0, (((1 : ℝ)⁻¹ : ℝ) : ℂ)] -
        (![0, 1, 0] : Fin 3 → ℂ) ⨯₃ ![0, 1, 0]) ∂(Measure.dirac ()) = 0 := by
  refine lorentz_reciprocity_of_silver_mueller_power (Measure.dirac ()) 1 one_pos
    (fun _ => ![0, 0, 1]) (fun _ _ => ![1, 0, 0]) (fun _ _ => ![0, 1, 0])
    (fun _ _ => ![0, 1, 0]) (fun r _ => ![-1, 0, ((r⁻¹ : ℝ) : ℂ)])
    (fun r => r⁻¹) tendsto_inv_atTop_zero 1 _ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := one_pos.trans_le hr
    intro _ j
    fin_cases j <;> simp [cross_apply, hr0.le, abs_of_pos hr0]
  · exact Eventually.of_forall fun _ => ⟨Integrable.of_finite, Integrable.of_finite⟩
  · refine Eventually.of_forall fun r => ?_
    refine ⟨Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩ <;>
      simp [cross_apply, dotProduct, Fin.sum_univ_three]
  · refine Eventually.of_forall fun r => ?_
    simp [cross_apply, dotProduct, Fin.sum_univ_three]

end CoelestisTest.Electromagnetism
