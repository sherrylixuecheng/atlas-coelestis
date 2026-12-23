import Coelestis.QuantumFieldTheory.KallenLehmannVacuumAtom

/-! A one-point momentum space checks vacuum removal on a pure vacuum excitation. -/

set_option autoImplicit false

open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

example (P : ProjectionValuedMeasure Unit ℂ) :
    P.assoc ((2 : ℂ) - ⟪(1 : ℂ), (2 : ℂ)⟫_ℂ • (1 : ℂ)) = 0 := by
  have hSingleton : ({()} : Set Unit) = Set.univ := by ext x; cases x; simp
  have hRank (v : ℂ) : P {()} v = ⟪(1 : ℂ), v⟫_ℂ • (1 : ℂ) := by
    rw [hSingleton, P.apply_univ]
    simp [RCLike.inner_apply]
  rw [kl_connected_momentum_measure P () (by rw [hSingleton]; exact MeasurableSet.univ)
    1 2 (by simp) hRank, hSingleton]
  simp

/-- Vacuum removal in `ℂ²` with vacuum `e₀` and field vector `2e₀ + 3e₁`: for any
projection-valued measure whose atom at the origin projects on the vacuum, the connected
measure is the measure of `3e₁`, equal to the field measure with the atom removed. -/
example {X : Type*} [MeasurableSpace X] (P : ProjectionValuedMeasure X (EuclideanSpace ℂ (Fin 2)))
    (origin : X) (hOrigin : MeasurableSet ({origin} : Set X))
    (hProjection : ∀ v, P {origin} v = ⟪EuclideanSpace.single 0 1, v⟫_ℂ • EuclideanSpace.single 0 1) :
    P.assoc (EuclideanSpace.single 1 3) =
      (P.assoc (EuclideanSpace.single 0 2 + EuclideanSpace.single 1 3)).restrict
        ({origin} : Set X)ᶜ := by
  have hc : (EuclideanSpace.single 0 2 + EuclideanSpace.single 1 3 : EuclideanSpace ℂ (Fin 2)) -
      ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)),
        EuclideanSpace.single 0 2 + EuclideanSpace.single 1 3⟫_ℂ • EuclideanSpace.single 0 1 =
      EuclideanSpace.single 1 3 := by
    ext i
    fin_cases i <;> simp [inner_add_right, EuclideanSpace.inner_single_left]
  have h := kl_connected_momentum_measure P origin hOrigin (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 2 + EuclideanSpace.single 1 3) (by simp) hProjection
  rw [hc] at h
  exact h

end Coelestis.QuantumFieldTheory
