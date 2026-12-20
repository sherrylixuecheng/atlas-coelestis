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

end Coelestis.QuantumFieldTheory
