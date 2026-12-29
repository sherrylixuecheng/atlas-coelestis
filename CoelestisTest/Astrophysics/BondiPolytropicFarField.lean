import Coelestis.Astrophysics.BondiPolytropicFarField

/-! AC-16 · Nonvacuity and exact coefficients at γ = 7/5. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter
open scoped Topology

example : ∃ m : ℝ → ℝ, (∀ x, 0 < x → IsBondiPolytropicProfileAt (7 / 5) x (m x)) ∧
    Tendsto (fun x : ℝ => x ^ 2 * m x) atTop (𝓝 (125 / 8)) ∧
    Tendsto (fun x : ℝ => (m x * x ^ 2) ^ (-bondiPolytropicExponent (7 / 5)))
      atTop (𝓝 (2 / 5)) := by
  have hγ₁ : (1 : ℝ) < 7 / 5 := by norm_num
  have hγ₂ : (7 / 5 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨m, hm, _⟩ := bondi_polytropic_transonic_profile (7 / 5) hγ₁ hγ₂
  refine ⟨m, hm, ?_, ?_⟩
  · have h := (bondi_polytropic_far_mach (7 / 5) m hγ₁ hγ₂ hm).2
    have hBase : 2 / (5 - 3 * (7 / 5 : ℝ)) = 5 / 2 := by norm_num
    have hExp : 1 / bondiPolytropicExponent (7 / 5) = (3 : ℝ) := by
      norm_num [bondiPolytropicExponent]
    rw [hBase, hExp, Real.rpow_ofNat] at h
    norm_num at h
    exact h
  · have h := bondi_polytropic_far_soundSq_ratio (7 / 5) m hγ₁ hγ₂ hm
    convert h using 1 <;> norm_num

end Coelestis.Astrophysics
