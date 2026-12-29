import CoelestisStatements.Astrophysics.BondiMonatomicInnerAsymptoticsAssembly

/-!
# AC-55 · Inner Mach approach rates of monatomic Bondi inflow

For steady spherical Newtonian inflow at `γ = 5/3`, use positive classical
density and inward speed on the positive radius axis. The two steady
conservation equations hold exactly and the fields match ambient density
and zero speed at infinity. The limiting Mach number is calibrated by
the flux. For subcritical flux the inner Mach deficit has a positive
linear coefficient in radius. The critical profile approaches Mach one
with a positive square-root coefficient.

Eliminate density from the steady equations and subtract the limiting
polynomial. Its linear factor is nonzero at a subcritical inner Mach
number. At critical flux the polynomial has a double root, and strict
subsonicity of the critical profile fixes the sign of the square root.
Catalogue ids: AC-16, AC-55.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Below critical flux the inner Mach deficit is asymptotically linear in radius. -/
theorem bondi_monatomic_subcritical_inner_mach_rate (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (Mdot : ℝ) (hFlow : IsBondiMonatomicFlowAtRate p Mdot ρ v)
    (hSub : Mdot < bondiMonatomicCriticalFlux p) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ < 1 ∧
      Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀) ∧
      Tendsto (fun r => (m₀ - bondiMonatomicFlowMach p ρ v r) / r)
        (𝓝[>] (0 : ℝ)) (𝓝 (p.c ^ 2 * m₀ * (m₀ ^ 2 + 3) / (p.G * p.M * (1 - m₀ ^ 2)))) := by
  sorry

/-- At critical flux the inner Mach deficit is asymptotically proportional to the square root of radius. -/
theorem bondi_monatomic_critical_inner_mach_rate (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ) (hFlow : IsBondiMonatomicCriticalFlow p ρ v) :
    Tendsto (fun r => (1 - bondiMonatomicFlowMach p ρ v r) / Real.sqrt r)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt (p.c ^ 2 / (p.G * p.M)))) := by
  sorry

end Coelestis.Astrophysics
