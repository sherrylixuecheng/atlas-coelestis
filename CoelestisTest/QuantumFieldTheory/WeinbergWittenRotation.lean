import Coelestis.QuantumFieldTheory.WeinbergWittenRotation

open Filter Coelestis.QuantumFieldTheory
open scoped Topology

-- The two negative circular slots carry weight −2.
example : axialTensorWeight (r := 2) (fun _ => 3) = -2 := by decide

private def positiveVectorComponent (a : Fin 1 → Fin 4) : ℂ :=
  if a 0 = 2 then 1 else 0

-- A rank-one component can be nonzero at the maximal allowed doubled helicity.
example : |(1 : ℤ)| ≤ (1 : ℤ) := by
  apply weinberg_witten_forward_weight_bound 1 (fun _ => positiveVectorComponent)
    (fun _ => LinearMap.id) positiveVectorComponent
  · intro _ θ a
    by_cases h : a 0 = 2
    · simp [positiveVectorComponent, axialTensorWeight, h]
    · simp [positiveVectorComponent, h]
  · exact tendsto_const_nhds
  · intro h
    have hEntry := congrFun h (fun _ => 2)
    norm_num [positiveVectorComponent] at hEntry
