import GravityScreening.PauliFierzUniqueness
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Coordinate test tensors for the massless spin-two symbol

These definitions and symmetry lemmas are shared with the Lorentz-signature
coefficient calculation in `LorentzPauliFierzSymbol.lean`.
-/

namespace GravityScreening

abbrev FlatIndex := Fin 4

/-- Symmetry predicate for the rank-two test fields. -/
def IsSymmetricFlatTensor (h : Matrix FlatIndex FlatIndex ℝ) : Prop :=
  ∀ i j, h i j = h j i

def timeMomentum : FlatIndex → ℝ := ![1, 0, 0, 0]

def mixedTimeSpaceTensor : Matrix FlatIndex FlatIndex ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

def spatialTraceTensor : Matrix FlatIndex FlatIndex ℝ :=
  !![0, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

def timeTraceTensor : Matrix FlatIndex FlatIndex ℝ :=
  !![1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

theorem mixedTimeSpaceTensor_symmetric :
    IsSymmetricFlatTensor mixedTimeSpaceTensor := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem spatialTraceTensor_symmetric :
    IsSymmetricFlatTensor spatialTraceTensor := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem timeTraceTensor_symmetric :
    IsSymmetricFlatTensor timeTraceTensor := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end GravityScreening
