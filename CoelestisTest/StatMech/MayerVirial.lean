import Coelestis.StatMech.MayerVirial

/-! The two-site hard-core gas has unit activity weight per occupied site, and disallows
placing two particle labels at the same site. Its reduced pressure per site is
`log(1 + z)` and the density is `z / (1 + z)`. The expected density coefficients
`1/2` and `1/3` are those of `-log(1 - ρ)`.
-/

namespace CoelestisTest.StatMech

open Coelestis.StatMech Polynomial
open scoped Polynomial

private def hardCoreBond (i j : Fin 2) : ℝ := if i = j then -1 else 0

private theorem hardCoreEdge (i : Fin 2) : mayerEdgeWeight hardCoreBond i = -1 := by
  fin_cases i <;> norm_num [mayerEdgeWeight, hardCoreBond, Fin.sum_univ_two]

private theorem hardCoreTriangle : mayerTriangleWeight hardCoreBond 0 = -1 := by
  norm_num [mayerTriangleWeight, hardCoreBond, Fin.sum_univ_two]

private theorem hardCoreSymm (i j : Fin 2) : hardCoreBond i j = hardCoreBond j i := by
  simp [hardCoreBond, eq_comm]

example : mayerConnectedWeight₃ hardCoreBond 0 = 2 := by
  rw [mayerConnectedWeight₃_eq hardCoreBond 0 hardCoreSymm
    (fun i => (hardCoreEdge i).trans (hardCoreEdge 0).symm), hardCoreEdge, hardCoreTriangle]
  norm_num

example :
    let ρ := mayerDensity₃ (-1 / 2) (1 / 3)
    (X : ℝ[X]) ^ 4 ∣ mayerPressure₃ (-1 / 2) (1 / 3) -
      (ρ - C (-1 / 2) * ρ ^ 2 - C (-1 / 3) * ρ ^ 3) := by
  have hRow : ∀ i, mayerEdgeWeight hardCoreBond i = mayerEdgeWeight hardCoreBond 0 :=
    fun i => (hardCoreEdge i).trans (hardCoreEdge 0).symm
  have hConnected : mayerConnectedWeight₃ hardCoreBond 0 = 2 := by
    rw [mayerConnectedWeight₃_eq hardCoreBond 0 hardCoreSymm hRow,
      hardCoreEdge, hardCoreTriangle]
    norm_num
  have hCubic : (2 : ℝ) / 6 = 1 / 3 := by norm_num
  simpa only [hardCoreEdge, hardCoreTriangle, hConnected, hCubic]
    using mayer_virial_through_cubic hardCoreBond 0 hardCoreSymm hRow

end CoelestisTest.StatMech
