import CoelestisStatements.GeneralRelativity.OppenheimerSnyder

/-!
# GR-26 · Oppenheimer–Snyder interior null expansions at collapse

The Oppenheimer–Snyder dust boundary has areal radius (R) and conserved exterior mass
(M). At the Cartesian representative of the comoving sphere, use the unit comoving time
direction and the outward unit spatial normal. Their sum and difference give the
future null normals, with time component normalized to one.

The angular trace of the actual null second form is (2(R' pm coschi_0)/R).
On the collapsing branch the inward expansion stays negative. The outward expansion
changes from positive to zero to negative at the unique radius crossing (R=2M).
The representative-point formulas use the angular frame of the interior junction
calculation. The Cartesian tangential second-form identity transports the expansion
to every point of the round comoving sphere.

Catalogue id: GR-26. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Real Set Lightlike Lightlike.Cosmology

namespace Coelestis.GeneralRelativity

/-- Normal covector of the future null direction, with `σ = 1` outward and
`σ = -1` inward, in the comoving Cartesian frame at the representative. -/
noncomputable def osBoundaryNullCovector (am rc t σ : ℝ) : Fin 4 → ℝ :=
  ![-1, σ * osScale am t / (1 + rc ^ 2 / 4), 0, 0]

/-- Angular trace of the actual null second form on the dust boundary. -/
noncomputable def osBoundaryNullExpansion (am rc t σ : ℝ) : ℝ :=
  let metric := flrwMetric (osScale am) 1
  let point := osInPoint rc t
  let frame := osInFrame rc
  let form := secondForm metric point (osBoundaryNullCovector am rc t σ) frame (osInAcc rc)
  let angularMetric := inducedMetric metric point frame
  form 1 1 / angularMetric 1 1 + form 2 2 / angularMetric 2 2

/-- The two normalized null covectors and the angular trace computed from the actual interior
metric and Christoffel symbols at the dust boundary's Cartesian representative. -/
theorem os_boundary_null_expansion_formula {am rc t σ : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (ht : t ∈ osInterval am) (hσ : σ ^ 2 = 1) :
    let metric := flrwMetric (osScale am) 1
    let point := osInPoint rc t
    let normal := osBoundaryNullCovector am rc t σ
    covectorNormSq metric point normal = 0 ∧ normal 0 = -1 ∧
    covectorPairing normal (osInFrame rc 1) = 0 ∧
    covectorPairing normal (osInFrame rc 2) = 0 ∧
    osBoundaryNullExpansion am rc t σ =
      2 * (deriv (osRadius am rc) t + σ * osCosChi rc) / osRadius am rc t := by
  sorry

/-- At every Cartesian point of the round comoving sphere, the actual null second form
on an angular curve jet is the induced metric times one half of the two-dimensional
expansion. The two spatial dot-product identities are the tangent and acceleration
conditions obtained by differentiating the fixed Euclidean-radius equation. -/
theorem os_round_sphere_null_second_form {am rc σ : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hσ : σ ^ 2 = 1) (x v b : Fin 4 → ℝ)
    (ht : x 0 ∈ osInterval am) (hSphere : spatialNormSq x = rc ^ 2)
    (hSpatial : v 0 = 0) (hSpatialAccel : b 0 = 0)
    (hTangent : x 1 * v 1 + x 2 * v 2 + x 3 * v 3 = 0)
    (hAccel : x 1 * b 1 + x 2 * b 2 + x 3 * b 3 =
      -(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)) :
    let g := flrwMetric (osScale am) 1
    let spatialScale := osScale am (x 0) / (1 + rc ^ 2 / 4)
    let normal (μ : Fin 4) := if μ = 0 then -1 else σ * spatialScale * x μ / rc
    let form := -∑ μ, normal μ *
      (b μ + ∑ ν, ∑ ρ, christoffel g μ ν ρ x * v ν * v ρ)
    covectorNormSq g x normal = 0 ∧ covectorPairing normal v = 0 ∧
    form = (osBoundaryNullExpansion am rc (x 0) σ / 2) * metricPair g x v v := by
  sorry

/-- The inward expansion remains strictly negative, and the outward expansion vanishes
exactly at the unique radius crossing along the regular collapsing branch. -/
theorem os_boundary_null_expansion_horizon_crossing {am rc : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hrc₂ : rc < 2) :
    ∃ τH ∈ Ioo 0 (osCollapseTime am),
      osRadius am rc τH = 2 * osMass am rc ∧
      (∀ t ∈ Ico 0 (osCollapseTime am), osBoundaryNullExpansion am rc t (-1) < 0) ∧
      (∀ t ∈ Ico 0 τH, 0 < osBoundaryNullExpansion am rc t 1) ∧
      osBoundaryNullExpansion am rc τH 1 = 0 ∧
      (∀ t ∈ Ioo τH (osCollapseTime am), osBoundaryNullExpansion am rc t 1 < 0) := by
  sorry

end Coelestis.GeneralRelativity
