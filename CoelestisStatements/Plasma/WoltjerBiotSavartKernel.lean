import CoelestisStatements.Electromagnetism.BiotSavart
import CoelestisStatements.Electromagnetism.LienardPower
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Physlib.SpaceAndTime.Space.Integrals.Basic

/-!
# PL-12 · The singular part of the bounded-domain Biot–Savart kernel

At unit permeability the kernel is dominated by the inverse square of
distance times the source-vector norm and `1/(4π)`. Its scalar
majorant has mass `4πr` in a radius-`r` ball, by the 3-dimensional
radial integration formula. Swapping source and target while reversing
the displacement preserves the kernel's bilinear pairing.

These are inputs to the bounded-domain operator bound, diagonal cutoff,
and symmetry argument. Reference: Cantarella, DeTurck and Gluck,
J. Math. Phys. 42, 876–905 (2001), §VII, doi:10.1063/1.1329659.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Metric Set Space
open scoped RealInnerProductSpace

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Vector" => (EuclideanSpace ℝ (Fin 3))

/-- A norm majorant for the integral kernel, including its totalized value at zero. -/
theorem woltjer_biotSavart_kernel_norm_le (v : Vector) (z : Point) :
    ‖Coelestis.Electromagnetism.biotSavartKernel 1 v z‖ ≤
      (1 / (4 * Real.pi)) * ‖v‖ * (‖z‖ ^ 2)⁻¹ := by
  sorry

/-- The inverse-square singularity has exactly linear mass in a three-dimensional ball. -/
theorem woltjer_inverse_square_ball_mass (x : Point) (r : ℝ) (hr : 0 ≤ r) :
    (∫ z in ball x r, (‖x - z‖ ^ 2)⁻¹) = 4 * Real.pi * r := by
  sorry

/-- The normalized inverse-square majorant has uniform row mass at most
`r` on any part of a radius-`r` ball. The same bound holds for columns
because the norm of the displacement is symmetric. -/
theorem woltjer_biotSavart_cutoff_mass (x : Point) (r : ℝ) (hr : 0 ≤ r)
    (Ω : Set Point) :
    IntegrableOn (fun z => (1 / (4 * Real.pi)) * (‖x - z‖ ^ 2)⁻¹) (Ω ∩ ball x r) ∧
      (∫ z in Ω ∩ ball x r, (1 / (4 * Real.pi)) * (‖x - z‖ ^ 2)⁻¹) ≤ r := by
  sorry

/-- Source-target reciprocity for the Biot–Savart kernel. -/
theorem woltjer_biotSavart_kernel_reciprocity (u v : Vector) (z : Point) :
    ⟪u, Coelestis.Electromagnetism.biotSavartKernel 1 v z⟫ =
      ⟪Coelestis.Electromagnetism.biotSavartKernel 1 u (-z), v⟫ := by
  sorry

end Coelestis.Plasma
