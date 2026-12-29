import Coelestis.AdvancedQuantum.AharonovBohmBesselPhase

/-! Non-vacuity witnesses and known answers for the asymptotic phase (QA-11.5). -/

set_option autoImplicit false

open Filter Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Known answer (Fresnel-type integral): at `b = -1/2`, `abRotGamma_limit` gives
`∫₀^X u^{-1/2} e^{-iu} du → √π e^{-iπ/4}`, since `Γ(1/2) = √π`. -/
theorem abTestRotGamma_half :
    Tendsto (fun X : ℝ => ∫ u in (0:ℝ)..X, ((u ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * cexp (-I * u)) atTop
      (𝓝 ((Real.sqrt Real.pi : ℂ) * cexp (-(I * (Real.pi / 4))))) := by
  have h := abRotGamma_limit (b := -(1 / 2)) (by norm_num) (by norm_num)
  have e1 : Real.Gamma (-(1 / 2) + 1) = Real.sqrt Real.pi := by
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  have e2 : (Real.pi : ℂ) * ((-(1 / 2 : ℝ) : ℝ) + 1) / 2 = (Real.pi : ℂ) / 4 := by
    push_cast; ring
  rw [e1, e2] at h
  exact h

/-- Witness and known answer at half flux (`α = 1/2`, channel `m = 0`, order `ν = 1/2`, `k = 1`):
the standing-wave amplitudes of QA-11.4 exist and QA-11.5 identifies them as `A = 0`,
`B = √(2/π)`, matching `J_{1/2}(r) = √(2/(πr)) sin r`. -/
theorem abTestPhase_half :
    ∃ A B C : ℝ, (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries (1 / 2) 1 r -
        (A * Real.cos r + B * Real.sin r)| ≤ C / r) ∧ A = 0 ∧ B = Real.sqrt (2 / Real.pi) := by
  have hν : |((0:ℤ) : ℝ) - 1 / 2| = 1 / 2 := by norm_num [abs_of_neg]
  obtain ⟨A, B, C, -, hAB⟩ := (ab_channel_regular_exists_every_flux (1 / 2) 0 1 one_pos).1
  have hval := (ab_channel_phase_every_flux (1 / 2) 0 1 one_pos).1 A B C hAB
  rw [hν] at hAB hval
  have hφ : (1 / 2 : ℝ) * Real.pi / 2 + Real.pi / 4 = Real.pi / 2 := by ring
  rw [hφ, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, mul_one] at hval
  refine ⟨A, B, C, fun r hr => ?_, hval.1, hval.2⟩
  have := hAB r hr
  simpa only [one_mul] using this

end Coelestis.AdvancedQuantum
