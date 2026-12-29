import Coelestis.Astrophysics.BondiPolytropicInnerField

/-! The selected transonic branch at γ=4/3 witnesses the profile hypotheses.
Its exact inner Mach exponent is 1/4 and the prefactor is 4^(7/12). -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

example :
    ∃ m : ℝ → ℝ, (∀ x, 0 < x → IsBondiPolytropicProfileAt (4 / 3) x (m x)) ∧
      Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ) * m x) (𝓝[>] 0)
        (𝓝 ((4 : ℝ) ^ (7 / 12 : ℝ))) := by
  have hLow : (1 : ℝ) < 4 / 3 := by norm_num
  have hHigh : (4 / 3 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨m, hm, _⟩ := bondi_polytropic_transonic_profile (4 / 3) hLow hHigh
  refine ⟨m, hm, ?_⟩
  have h := (bondi_polytropic_inner_mach (4 / 3) m hLow hHigh hm).2
  norm_num at h ⊢
  exact h

example :
    ∃ m : ℝ → ℝ, (∀ x, 0 < x → IsBondiPolytropicProfileAt (4 / 3) x (m x)) ∧
      Tendsto (fun x : ℝ => x * (m x * x ^ 2) ^ (-(2 / 7) : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
  have hLow : (1 : ℝ) < 4 / 3 := by norm_num
  have hHigh : (4 / 3 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨m, hm, _⟩ := bondi_polytropic_transonic_profile (4 / 3) hLow hHigh
  refine ⟨m, hm, ?_⟩
  have h := (bondi_polytropic_inner_sound_and_speed (4 / 3) m hLow hHigh hm).1
  norm_num [bondiPolytropicExponent] at h ⊢
  exact h

end CoelestisTest.Astrophysics
