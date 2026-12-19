import Coelestis.QuantumInformation.DiagonalUhlmann

/-! A one-dimensional state has unit overlap with itself. -/

open scoped BigOperators InnerProductSpace

namespace Coelestis.QuantumInformation

example : ∃ P Q : Unit → EuclideanSpace ℂ Unit,
    HasDiagonalMarginal (fun _ => 1) P ∧ HasDiagonalMarginal (fun _ => 1) Q ∧
    ‖∑ i, ⟪P i, Q i⟫_ℂ‖ = 1 := by
  simpa using diagonal_purification_overlap_attained (ι := Unit)
    (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)

end Coelestis.QuantumInformation
