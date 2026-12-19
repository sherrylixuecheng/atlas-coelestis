import Coelestis.QuantumFieldTheory.ScalarMultimodeFieldClosure

/-! Zero smearing and the common dense domain for QF-01. -/

open scoped ENNReal
namespace Coelestis.QuantumFieldTheory

example (v : (Fin 2 →₀ ℕ) →₀ ℂ) (n : Fin 2 →₀ ℕ) :
    scalarOccupationEmbed (Fin 2) (scalarMultimodeCore 0 v) n = 0 := by
  rw [scalar_multimode_core_coordinate]
  simp [scalarMultimodeCoordinate]

example : DenseRange (scalarOccupationEmbed (Fin 2)) :=
  scalar_occupation_embed_dense _

end Coelestis.QuantumFieldTheory
