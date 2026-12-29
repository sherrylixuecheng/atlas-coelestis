import Coelestis.ContinuumMechanics.RayleighBenardTorusParity

/-! # FL-20 · Vertical reflection of a nonzero Fourier monomial -/

set_option autoImplicit false
open UnitAddTorus Coelestis.ContinuumMechanics
open scoped ComplexConjugate

namespace CoelestisTest.ContinuumMechanics

private def verticalMask (i : Fin 3) : Bool := decide (i = 2)

private def verticalIndex : Fin 3 → ℤ := Pi.single 2 1

/-- The vertical first mode goes to its complex conjugate under plate reflection. -/
example (x : UnitAddTorus (Fin 3)) :
    mFourier verticalIndex (rayleighTorusReflect verticalMask x) =
      conj (mFourier verticalIndex x) := by
  have hIndex : rayleighTorusReflect verticalMask verticalIndex = -verticalIndex := by
    funext i
    by_cases hi : i = 2
    · subst i
      simp [rayleighTorusReflect, verticalMask, verticalIndex]
    · simp [rayleighTorusReflect, verticalMask, verticalIndex, hi]
  rw [rayleigh_mFourier_reflect, hIndex, mFourier_neg]

/-- Reflection preserves the horizontal first mode. -/
example (x : UnitAddTorus (Fin 3)) :
    mFourier (Pi.single 0 1 : Fin 3 → ℤ) (rayleighTorusReflect verticalMask x) =
      mFourier (Pi.single 0 1 : Fin 3 → ℤ) x := by
  rw [mFourier_single, mFourier_single]
  simp [rayleighTorusReflect, verticalMask]

end CoelestisTest.ContinuumMechanics
