import CoelestisStatements.AdvancedQuantum.MagneticFluxRing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# QA-11 · Planar radial reduction and explicit half-flux modes

The polar magnetic differential expression separates into the radial
Laplacian and the known squared angular magnetic momentum. Conjugating
the radial equation by the inverse square root of the radius isolates
the effective inverse-square coefficient. At half flux it vanishes
in the zero and first angular channels, giving an explicit sine radial
wave which vanishes at the puncture. All differential equalities
are on the punctured plane. Domains and the general-order scattering
asymptotics are outside the construction.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Dimensionless polar magnetic kinetic expression multiplied by the radius squared. -/
noncomputable def abPolarKinetic (α : ℝ) (ψ : ℝ → ℝ → ℂ) (r θ : ℝ) : ℂ :=
  - (r : ℂ) ^ 2 * deriv (deriv (fun s => ψ s θ)) r -
    (r : ℂ) * deriv (fun s => ψ s θ) r +
    abRingMomentum α (abRingMomentum α (ψ r)) θ

/-- The differential expression is multiplied by (r^2) to display the mode equation. -/
theorem ab_polar_separation (α : ℝ) (m : ℤ) (f : ℝ → ℝ)
    (r θ : ℝ) (hf : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f s)
    (hdf : DifferentiableAt ℝ (deriv f) r) :
    abPolarKinetic α (fun s t => (f s : ℂ) * abRingMode m t) r θ =
      ((-(r ^ 2) * deriv (deriv f) r - r * deriv f r + ((m : ℝ) - α) ^ 2 * f r : ℝ) : ℂ) *
        abRingMode m θ := by sorry

/-- Radial expression multiplied by (r^2), at cylindrical order `ν`. -/
noncomputable def abRadialKinetic (ν : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(r ^ 2) * deriv (deriv f) r - r * deriv f r + ν ^ 2 * f r

/-- The Liouville transformation eliminates the first derivative in the radial equation. -/
theorem ab_radial_liouville (ν : ℝ) (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hdg : Differentiable ℝ (deriv g)) {r : ℝ} (hr : 0 < r) :
    abRadialKinetic ν (fun x => x ^ (-(1 / 2) : ℝ) * g x) r =
      r ^ (-(1 / 2) : ℝ) * (-(r ^ 2) * deriv (deriv g) r + (ν ^ 2 - 1 / 4) * g r) := by sorry

/-- An exact regular radial sine wave for order one half, at arbitrary real wavenumber. -/
theorem ab_radial_half_order (k : ℝ) {r : ℝ} (hr : 0 < r) :
    abRadialKinetic (1 / 2) (fun x => x ^ (-(1 / 2) : ℝ) * Real.sin (k * x)) r =
      (k ^ 2 * r ^ 2) * (r ^ (-(1 / 2) : ℝ) * Real.sin (k * r)) := by sorry

/-- At half a flux quantum both lowest angular channels have the regular sine radial wave. -/
theorem ab_half_flux_polar_mode (m : ℤ) (hm : m = 0 ∨ m = 1)
    (k : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    abPolarKinetic (1 / 2)
      (fun x t => ((x ^ (-(1 / 2) : ℝ) * Real.sin (k * x) : ℝ) : ℂ) * abRingMode m t) r θ =
      ((k ^ 2 * r ^ 2 * (r ^ (-(1 / 2) : ℝ) * Real.sin (k * r)) : ℝ) : ℂ) *
        abRingMode m θ := by sorry

/-- A uniform square-root bound identifies the regular branch at the puncture. -/
theorem ab_radial_half_order_origin_bound (k : ℝ) {r : ℝ} (hr : 0 < r) :
    |r ^ (-(1 / 2) : ℝ) * Real.sin (k * r)| ≤ |k| * r ^ (1 / 2 : ℝ) := by sorry

end Coelestis.AdvancedQuantum
