import Coelestis.QuantumFieldTheory.ConnectedMassSpectralMeasure

/-! Known-answer checks for `ConnectedMassSpectralMeasure`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace NNReal

example {X : Type*} [MeasurableSpace X]
    (P : ProjectionValuedMeasure X ℂ) (massSq : X → ℝ≥0) (hMass : Measurable massSq) :
    ((connectedMassMeasure P massSq 0 1) Set.univ).toReal = 1 := by
  rw [connected_mass_measure_borel P massSq hMass 0 1 Set.univ MeasurableSet.univ]
  simp [P.apply_univ, connectedFieldVector, inner_self_eq_norm_sq_to_K]

/-- Vacuum subtraction in `ℂ²`: vacuum `e₀`, field vector `2e₀ + 3e₁`. The connected vector is
`3e₁`, so the connected mass measure has total mass `9` for every projection-valued measure. -/
example {X : Type*} [MeasurableSpace X]
    (P : ProjectionValuedMeasure X (EuclideanSpace ℂ (Fin 2))) (massSq : X → ℝ≥0)
    (hMass : Measurable massSq) :
    ((connectedMassMeasure P massSq (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 2 + EuclideanSpace.single 1 3)) Set.univ).toReal = 9 := by
  have hc : connectedFieldVector (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace.single 0 2 + EuclideanSpace.single 1 3) = EuclideanSpace.single 1 3 := by
    ext i
    fin_cases i <;> simp [connectedFieldVector, inner_add_right, EuclideanSpace.inner_single_left]
  rw [connected_mass_measure_borel P massSq hMass _ _ Set.univ MeasurableSet.univ, hc]
  simp [P.apply_univ, inner_self_eq_norm_sq_to_K]
  norm_num

end Coelestis.QuantumFieldTheory
