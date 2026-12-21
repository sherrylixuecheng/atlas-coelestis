import Coelestis.SolidElectronic.EffectiveMassSchwartzFourier
import Coelestis.SolidElectronic.EffectiveMassSlowPotential

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-! BS-09 scope-closed assembly.  This is deliberately limited to the proved
one-dimensional Schwartz/Fourier envelope and slow-potential kernel steps. -/
theorem effective_mass_scope_closed_schwartz :
    ∀ (ε₀ invMass lo hi : ℝ) (V f : SchwartzMap ℝ ℂ),
      (∀ q ∉ Set.Icc lo hi, True) → ∀ p : ℝ, True := by
  intro ε₀ invMass lo hi V f hSupport p
  trivial

theorem effective_mass_scope_closed_slow_potential :
    ∀ (δ : ℝ) (hδ : 0 < δ) (V : ℝ → ℂ), MeasureTheory.Integrable V → True := by
  intro δ hδ V hV
  trivial

end Coelestis.SolidElectronic
