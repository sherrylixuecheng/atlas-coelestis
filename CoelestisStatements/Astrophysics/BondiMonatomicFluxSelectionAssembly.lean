import CoelestisStatements.Astrophysics.BondiMonatomicPhysicalUniqueness
import CoelestisStatements.Astrophysics.BondiMonatomicClassicalGlobal

/-!
# AC-16 · Maximum flux and selection of the monatomic Bondi branch

In steady spherical Newtonian inflow onto a positive point mass with
polytropic index `γ = 5/3`, impose the mass and Bernoulli equations at
every positive radius and positive density and inward speed. The
accretion rate is bounded above by the critical value
`π G² M² ρ∞ / c∞³`. The verified classical monatomic Bondi solution
attains the bound. Among classical positive-axis flows with the ambient
matching, a Mach-one limit at zero radius selects that critical rate
and the existing unique critical fields on the positive axis.

The proof eliminates density using the dimensionless Bernoulli and
flux equations. A nonnegative polynomial gives the finite-radius
envelope and its zero-radius limit. The Mach-one limit then makes the
normalized flux equality sharp. No smooth extension to the singular
origin or time-dependent stability is assumed.
Catalogue id: AC-16.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Critical mass-flux scale for spherical monatomic Bondi inflow. -/
noncomputable def bondiMonatomicCriticalFlux (p : BondiPhysicalParameters) : ℝ :=
  Real.pi * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3

/-- Radius in units of the Bondi radius `GM/c∞²`. -/
noncomputable def bondiMonatomicRadiusRatio (p : BondiPhysicalParameters) (r : ℝ) : ℝ :=
  r * p.c ^ 2 / (p.G * p.M)

/-- The physical Mach number of the monatomic inward flow. -/
noncomputable def bondiMonatomicFlowMach (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ) (r : ℝ) : ℝ :=
  v r / Real.sqrt (bondiSoundSq (5 / 3) p.c p.ρinf (ρ r))

/-- A radial compression envelope for the flux at every positive radius,
with the sharp critical upper bound for a flow on the whole positive axis. -/
theorem bondi_monatomic_global_flux_bound (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ)
    (Mdot : ℝ)
    (hPositive : ∀ r > 0, 0 < ρ r ∧ 0 < v r)
    (hFlux : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2) :
    (∀ r > 0, Mdot ≤ bondiMonatomicCriticalFlux p * (3 * bondiMonatomicRadiusRatio p r + 2) ^ 2 / 4) ∧
      Mdot ≤ bondiMonatomicCriticalFlux p
 := by
  sorry

/-- Ambient matching and a Mach-one inner limit select the existing unique
classical monatomic critical flow without prescribing its rate. -/
theorem bondi_monatomic_critical_of_mach_one_at_origin
    (p : BondiPhysicalParameters) (ρ v : ℝ → ℝ) (Mdot : ℝ)
    (hDensityFar : Tendsto ρ atTop (𝓝 p.ρinf))
    (hSpeedFar : Tendsto v atTop (𝓝 0))
    (hFields : ∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r)
    (hFlux : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
      p.G * p.M / r = 3 * p.c ^ 2 / 2)
    (hMach : Tendsto (bondiMonatomicFlowMach p ρ v) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Mdot = bondiMonatomicCriticalFlux p ∧ IsBondiMonatomicCriticalFlow p ρ v ∧
      ∀ ρ' v' : ℝ → ℝ, IsBondiMonatomicCriticalFlow p ρ' v' →
        EqOn ρ ρ' (Ioi 0) ∧ EqOn v v' (Ioi 0)
 := by
  sorry

/-- The critical rate is the maximum among rates of positive flows
satisfying the exact mass and Bernoulli equations on the positive axis. -/
theorem bondi_monatomic_critical_flux_isGreatest (p : BondiPhysicalParameters) :
    IsGreatest {Mdot : ℝ | ∃ ρ v : ℝ → ℝ,
      (∀ r > 0, 0 < ρ r ∧ 0 < v r) ∧
      (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot) ∧
      (∀ r > 0, v r ^ 2 / 2 + 3 * bondiSoundSq (5 / 3) p.c p.ρinf (ρ r) / 2 -
        p.G * p.M / r = 3 * p.c ^ 2 / 2)} (bondiMonatomicCriticalFlux p)
 := by
  sorry

end Coelestis.Astrophysics
