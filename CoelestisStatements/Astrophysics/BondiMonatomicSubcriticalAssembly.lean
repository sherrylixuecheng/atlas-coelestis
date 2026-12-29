import CoelestisStatements.Astrophysics.BondiMonatomicFluxSelectionAssembly

/-!
# AC-16 · Classical subcritical monatomic Bondi flow

For Newtonian spherical monatomic inflow at `γ = 5/3`, every fixed
fraction `0 < λ < 1` of the critical accretion rate has positive
classical fields on the positive-radius axis, with the prescribed
ambient density and rest limit. The flow is strictly subsonic at
every positive radius and has a strictly subsonic, positive inner
Mach limit. The fields are unique on positive radii in the stated class.

The solution is obtained from the verified critical fields by an
affine change of radius and a corresponding rescaling of density
and speed. These changes preserve the local Mach number and
transform the two steady integrals to the subcritical rate.
The selected inner limit is the critical Mach evaluated at the
positive transformed endpoint. For uniqueness, the local sonic
obstruction and the ambient state force subsonicity, so the
known unique algebraic root at the transformed radius applies.
No solution value or differentiability is assumed at the origin.
Catalogue id: AC-16.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Classical monatomic physical fields with the stated positive-axis
conservation equations and ambient matching at a fixed inward flux. -/
def IsBondiMonatomicFlowAtRate (p : BondiPhysicalParameters) (Mdot : ℝ)
    (ρ v : ℝ → ℝ) : Prop :=
  Tendsto ρ atTop (𝓝 p.ρinf) ∧ Tendsto v atTop (𝓝 0) ∧
    (∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r) ∧
    (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot) ∧
    (∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2)

/-- Each strictly subcritical fraction of the monatomic Bondi rate
has a classical globally subsonic flow with a strictly subsonic
positive Mach limit at the inner endpoint. -/
theorem bondi_monatomic_subcritical_classical_global_solution (p : BondiPhysicalParameters)
    (fraction : ℝ) (hFraction : 0 < fraction) (hSub : fraction < 1) :
    ∃ ρ v : ℝ → ℝ, ∃ m₀ : ℝ,
      IsBondiMonatomicFlowAtRate p (fraction * bondiMonatomicCriticalFlux p) ρ v ∧
      (∀ r > 0, r ^ 2 * (v r ^ 2 - bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)) * deriv v r =
        v r * (2 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) * r - p.G * p.M)) ∧
      (∀ r > 0, v r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ r)) ∧
      0 < m₀ ∧ m₀ < 1 ∧
      Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 m₀)
 := by
  sorry

/-- At a given strictly subcritical monatomic accretion rate, classical
flows with the prescribed ambient state agree on positive radii. -/
theorem bondi_monatomic_subcritical_positive_axis_unique (p : BondiPhysicalParameters)
    (fraction : ℝ) (hFraction : 0 < fraction) (hSub : fraction < 1) (ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ)
    (h₁ : IsBondiMonatomicFlowAtRate p (fraction * bondiMonatomicCriticalFlux p) ρ₁ v₁)
    (h₂ : IsBondiMonatomicFlowAtRate p (fraction * bondiMonatomicCriticalFlux p) ρ₂ v₂) :
    EqOn ρ₁ ρ₂ (Ioi 0) ∧ EqOn v₁ v₂ (Ioi 0)
 := by
  sorry

end Coelestis.Astrophysics
