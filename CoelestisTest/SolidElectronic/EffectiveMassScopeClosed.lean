import Coelestis.SolidElectronic.EffectiveMassScopeClosed

set_option autoImplicit false

open FourierTransform MeasureTheory Set
open scoped SchwartzMap

namespace Coelestis.SolidElectronic

/-- A zero Schwartz envelope satisfies the compact-window support hypothesis. -/
example (V : 𝓢(ℝ, ℂ)) :
    ∀ q ∉ Icc (-1 : ℝ) 1, (𝓕 (0 : 𝓢(ℝ, ℂ))) q = 0 := by simp

/-- The slow-potential scaling has the expected pointwise value on a test input. -/
example (V : ℝ → ℂ) : effectiveMassSlowPotential 2 V 3 = (4 : ℝ) • V 6 := by
  norm_num [effectiveMassSlowPotential]

/-- The uniform bound specializes to zero for the zero potential. -/
example (δ : ℝ) (hδ : 0 < δ) :
    ∀ k, ‖(𝓕 (effectiveMassSlowPotential δ (0 : ℝ → ℂ))) k‖ ≤
      (∫ x, ‖(0 : ℝ → ℂ) x‖) * δ := by
  intro k
  simp

end Coelestis.SolidElectronic

namespace Coelestis.SolidElectronic

/-- The assembly theorem exposes the exact slow-potential scaling and bound. -/
example :
    (∀ k, (𝓕 (effectiveMassSlowPotential 1 (0 : ℝ → ℂ))) k =
      (1 : ℝ) • (𝓕 (0 : ℝ → ℂ)) (k / 1)) ∧
    (∀ k, ‖(𝓕 (effectiveMassSlowPotential 1 (0 : ℝ → ℂ))) k‖ ≤
      (∫ x, ‖(0 : ℝ → ℂ) x‖) * 1) := by
  have h := effective_mass_scope_closed_slow_potential 1 (by norm_num) (0 : ℝ → ℂ)
    (integrable_zero _ _ _)
  exact ⟨h.1, h.2.2⟩

end Coelestis.SolidElectronic
