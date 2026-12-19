import Coelestis.CriticalPhenomena.PlanarXYGinibre

open MeasureTheory Coelestis.CriticalPhenomena.Ginibre

attribute [local instance] angleMeasurableSpace

-- A three-site path with unit couplings and the two adjacent probes.
example (ν : Measure (Fin 3 → Real.Angle)) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure] :
    let c := fun (i : Fin 3 × Fin 3) (x : Fin 3 → Real.Angle) =>
      Real.Angle.cos (x i.1 - x i.2)
    let J := fun i : Fin 3 × Fin 3 => if i = (0,1) ∨ i = (1,2) then (1 : ℝ) else 0
    0 ≤ ∫ z : (Fin 3 → Real.Angle) × (Fin 3 → Real.Angle),
      (c (0,1) z.1 - c (0,1) z.2) * (c (1,2) z.1 - c (1,2) z.2) *
      Real.exp (∑ i, J i * (c i z.1 + c i z.2)) ∂ν.prod ν :=
  xy_torus_covariance ν (fun i => if i = (0,1) ∨ i = (1,2) then 1 else 0)
    (by intro i; split <;> norm_num) (0,1) (1,2)

example (t : Real.Angle) : Real.Angle.cos (t - t) = 1 := by simp
