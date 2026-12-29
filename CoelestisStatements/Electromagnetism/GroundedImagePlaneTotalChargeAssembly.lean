import CoelestisStatements.Electromagnetism.GroundedImageSurfaceChargeAssembly
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# EL-18 · Total induced charge on a grounded plane

The plane has unit normal pointing into the positive coordinate half-space. Its
area measure is native Euclidean two-dimensional volume transported by the
coordinate insertion isometry. In the Gaussian convention the actual image
potential gives a signed surface density with total charge `-q` for any signed
source charge `q` at positive height. The result concerns the entire infinite
plane. The proof translates the tangential projection of the source to the
origin and integrates the radial density using the Euclidean area element.
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open scoped Topology

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

/-- The canonical plane chart inserts zero in the normal coordinate. -/
noncomputable def groundedPlaneChart (i : Fin 3) (z : 𝔼₂) : 𝔼 :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 0 (WithLp.ofLp z))

/-- Euclidean area on the grounded plane, as a measure on the ambient space. -/
noncomputable def groundedPlaneArea (i : Fin 3) : Measure 𝔼 :=
  Measure.map (groundedPlaneChart i) (volume : Measure 𝔼₂)

/-- The chart preserves distances and covers precisely the grounded plane. -/
theorem grounded_plane_chart_geometry (i : Fin 3) :
    Isometry (groundedPlaneChart i) ∧ Set.range (groundedPlaneChart i) = {x | x i = 0} := by
  sorry

/-- The actual plane surface charge is integrable and its signed total is `-q`. -/
theorem grounded_plane_image_total_surface_charge (i : Fin 3) (q : ℝ) (y : 𝔼)
    (hy : 0 < y i) :
    let σ : 𝔼 → ℝ := fun x =>
      groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1)
    Integrable σ (groundedPlaneArea i) ∧ (∫ x, σ x ∂groundedPlaneArea i) = -q := by
  sorry

end Coelestis.Electromagnetism
