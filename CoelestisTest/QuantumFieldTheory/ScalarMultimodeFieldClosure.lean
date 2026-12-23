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

/-- Known answer: the smearing `a = (2 + i) e₀` lowers the one-particle state `|1,0⟩`
to the vacuum with coefficient `conj (2 + i) · √1 = 2 - i`. -/
example :
    scalarOccupationEmbed (Fin 2) (scalarMultimodeCore (Finsupp.single 0 (2 + Complex.I))
      (Finsupp.single (Finsupp.single 0 1) 1)) 0 = 2 - Complex.I := by
  have ha : (2 + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  rw [scalar_multimode_core_coordinate, scalarMultimodeCoordinate,
    Finsupp.support_single_ne_zero _ ha, Finset.sum_singleton]
  simp [BosonicLean.Fock.sqrtC, Complex.ext_iff]

end Coelestis.QuantumFieldTheory
