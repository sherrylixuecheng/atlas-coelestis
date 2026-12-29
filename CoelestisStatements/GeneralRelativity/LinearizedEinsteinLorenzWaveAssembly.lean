import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinCurv
import PhyslibAlpha.Relativity.General.Metrics.Linearized.LorenzGauge
import PhyslibAlpha.Relativity.General.CoordinateMetric.MinkowskiDalembertian

/-!
# GR-09 · The linearized Einstein tensor in Lorenz gauge

In four-dimensional flat Cartesian coordinates, a globally `C²` symmetric
metric perturbation in the vendor Lorenz gauge satisfies
`G⁽¹⁾ᵢⱼ = −½ □ h̄ᵢⱼ`, where `h̄` is the vendor trace reversal. This uses
the d'Alembertian defined by the actual inverse metric of
`CoordinateMetric.minkowski`. Its contraction has a positive time entry
and negative spatial entries, as follows from the metric component lemmas.

The proof expands the first-order Christoffel and Ricci contractions,
commutes second derivatives and applies the gauge equation before taking
the trace. Retarded existence and radiation are separate from this identity.

Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open SpaceTime minkowskiMatrix
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- In Lorenz gauge the actual flat linearized Einstein tensor is minus one
half of the actual d'Alembertian of the trace-reversed perturbation. -/
theorem linearized_einstein_lorenz_wave (P : MetricPerturbation 3)
    (hP : ∀ μ ν, ContDiff ℝ 2 (fun x => P.hComp x μ ν))
    (hGauge : ∀ x μ, IsLorenzGauge P x μ) (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) :
    linearizedEinstein P x i j =
      -(1 / 2 : ℝ) * minkowskiDalembertian (fun y => P.traceReversed.hComp y i j) x := by
  sorry

end Coelestis.GeneralRelativity
