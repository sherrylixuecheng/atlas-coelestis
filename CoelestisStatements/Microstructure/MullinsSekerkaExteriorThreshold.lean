import CoelestisStatements.Microstructure.MullinsSekerkaContinuousTangentialFlux
import CoelestisStatements.Microstructure.MullinsSekerkaSectoralModes

/-!
# MK-12 · Sharp instability threshold for actual exterior sectoral velocities

The one-sided quasistatic sectoral calculation follows Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607.

The shape is a real sectoral eigenmode normalized to one at the chart
centre. For each nearby shifted radius, the exterior field is the
radial base plus the decaying harmonic extension of the capillary
trace correction at that point. The exact chart curvature imposes
Gibbs–Thomson there. The exterior derivative supplies the radial
component of the physical normal velocity.

Each degree has a strict negative, zero or positive velocity variation
as its capillary radius is crossed. The lowest shape threshold is
14Γ/Δ. At that radius only the quadrupole is marginal, and every higher
degree still has negative variation. This is local in shape and uses a
frozen reference radius.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- Quasistatic exterior sectoral disturbance with amplitude determined by
the exact radial-graph Gibbs–Thomson trace at the chart centre. -/
noncomputable def mullinsSekerkaSectoralExteriorField (m : ℕ) (Δ Γ R e r x y : ℝ) : ℝ :=
  let Y := mullinsSekerkaSectoral m
  let s := R + e * Y 0 0
  let A := Γ * mullinsSekerkaRadialChartCurvature (fun x' y' => R + e * Y x' y') -
    mullinsSekerkaRadialField Δ Γ R s
  mullinsSekerkaRadialField Δ Γ R r + A * (s / r) ^ (m + 2) * Y x y

/-- The actual sectoral exterior field realizes the mode exponent as the
first variation of its normal velocity at the sphere. -/
theorem mullinsSekerka_sectoral_exterior_velocity_deriv
    (m : ℕ) (Δ Γ R M : ℝ) (hm : 0 < m) (hR : 0 < R) :
    HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M (mullinsSekerkaSectoral m)
      (mullinsSekerkaSectoralExteriorField m Δ Γ R)) (mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  sorry

/-- For the sectoral exterior velocity, all three mode signs follow from
the capillary radius. The quadrupole is the first growing mode and the only
marginal shape degree at the first threshold. -/
theorem mullinsSekerka_sectoral_exterior_instability_threshold
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    let d := fun m => deriv (mullinsSekerkaMovingExteriorVelocity R M (mullinsSekerkaSectoral m)
      (mullinsSekerkaSectoralExteriorField m Δ Γ R)) 0
    (∀ m > 0,
      (d m < 0 ↔ R < Γ * mullinsSekerkaModeFactor m / Δ) ∧
      (d m = 0 ↔ R = Γ * mullinsSekerkaModeFactor m / Δ) ∧
      (0 < d m ↔ Γ * mullinsSekerkaModeFactor m / Δ < R)) ∧
    ((∃ m > 0, 0 < d m) ↔ 14 * Γ / Δ < R) ∧
    (0 < d 1 ↔ 14 * Γ / Δ < R) ∧
    (R = 14 * Γ / Δ → d 1 = 0 ∧ ∀ m > 1, d m < 0) := by
  sorry

end Coelestis.Microstructure
