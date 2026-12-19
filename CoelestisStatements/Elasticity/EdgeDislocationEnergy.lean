import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Annular elastic energy of a straight edge dislocation (EA-37)

Use the classical polar stress with Burgers vector along the x-axis in an
infinite isotropic solid under plane strain. With C = μ b/(2π(1−ν)), its in-plane
components are σrr = σθθ = −C sin θ/r and σrθ = C cos θ/r. The plane-strain
compliance yields the energy density and its angular integral. The remaining
radial integral equals the logarithmic line energy between a positive core
cutoff and an outer radius. The stress profile is input to the calculation.
-/

namespace Coelestis.Elasticity

open MeasureTheory intervalIntegral

/-- Plane-strain strain energy per unit volume evaluated on the classical polar
stress profile of a straight edge dislocation. -/
noncomputable def edgeDislocationEnergyDensity (μ b ν r θ : ℝ) : ℝ :=
  let C := μ * b / (2 * Real.pi * (1 - ν))
  let normal := -C * Real.sin θ / r
  let shear := C * Real.cos θ / r
  (normal ^ 2 + normal ^ 2 + 2 * shear ^ 2 - ν * (normal + normal) ^ 2) / (4 * μ)

/-- The elastic line energy obtained by integrating the polar density with the
area factor r on an annulus. -/
theorem edge_dislocation_annular_line_energy (μ b ν r₀ R : ℝ)
    (hμ : 0 < μ) (hν : ν < 1) (hr₀ : 0 < r₀) (hR : r₀ ≤ R) :
    (∫ r in r₀..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), r * edgeDislocationEnergyDensity μ b ν r θ) =
    μ * b ^ 2 / (4 * Real.pi * (1 - ν)) * Real.log (R / r₀) := by
  sorry

end Coelestis.Elasticity
