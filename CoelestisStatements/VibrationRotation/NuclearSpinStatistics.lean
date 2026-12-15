import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# VR-11 · Nuclear-spin statistical weights

The exchange of identical nuclei transposes the coefficient array in a product spin basis.
Strictly upper entries give one coordinate per unordered off-diagonal pair. The diagonal
contributes only to the symmetric sector. For an exchange-even electronic-vibrational factor,
the rotational sign `(-1)^J` and total sign `(-1)^(2I)` are physical inputs. The count excludes
the rotational magnetic degeneracy, populations and line intensities.
-/

namespace Coelestis.VibrationRotation

/-- The eigenvalue of nuclear exchange for the chosen symmetry sector. -/
def spinSign (symmetric : Bool) : ℂ := if symmetric then 1 else -1

/-- Eigenspace of nuclear exchange in the product spin basis. -/
def spinExchangeSector (d : ℕ) (symmetric : Bool) :
    Submodule ℂ (Fin d → Fin d → ℂ) where
  carrier := {M | ∀ i j, M j i = spinSign symmetric * M i j}
  zero_mem' := by simp
  add_mem' := by
    intro M N hM hN i j
    change M j i + N j i = _
    rw [hM i j, hN i j]
    exact (mul_add ..).symm
  smul_mem' := by
    intro c M hM i j
    change c * M j i = spinSign symmetric * (c * M i j)
    rw [hM i j]
    ring

/-- Dimensions of the exchange sectors, with a diagonal contribution only in the symmetric case. -/
theorem finrank_spinExchangeSector (d : ℕ) (symmetric : Bool) :
    Module.finrank ℂ (spinExchangeSector d symmetric) =
      d.choose 2 + if symmetric then d else 0 := by
  sorry

/-- Rotational exchange sign and required total exchange sign select the spin sector. -/
def rotationalSpinSector (twoI J : ℕ) : Submodule ℂ (Fin (twoI + 1) → Fin (twoI + 1) → ℂ) :=
  spinExchangeSector (twoI + 1) (decide ((twoI + J) % 2 = 0))

/-- Nuclear-spin multiplicity at rotational level `J` with `twoI = 2I`. -/
theorem finrank_rotationalSpinSector (twoI J : ℕ) :
    Module.finrank ℂ (rotationalSpinSector twoI J) =
      (twoI + 1).choose 2 + if twoI % 2 = J % 2 then twoI + 1 else 0 := by
  sorry

end Coelestis.VibrationRotation
