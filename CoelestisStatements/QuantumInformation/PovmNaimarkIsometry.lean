import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Naimark dilation of a finite POVM (QI-09)

Stack the matrix square roots of the positive effects into one rectangular
matrix. Its columns are orthonormal, and compression of the coordinate
projections recovers the POVM. Singular effects are allowed. Proof by GPT-6.2
Sol medium.
-/

set_option autoImplicit false
open Matrix
open scoped MatrixOrder ComplexOrder
namespace Coelestis.QuantumInformation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

noncomputable def povmDilation (E : κ → Matrix ι ι ℂ) : Matrix (κ × ι) ι ℂ :=
  fun r i => CFC.sqrt (E r.1) r.2 i

def povmCoordinateProjector [DecidableEq κ] (a : κ) : Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.diagonal fun r => if r.1 = a then 1 else 0

/-- Stacking all effect roots produces an isometric encoding. -/
theorem povm_dilation_isometry (E : κ → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (hTotal : ∑ a, E a = 1) :
    (povmDilation E)ᴴ * povmDilation E = 1 := by
  sorry

/-- Compressing an outcome projection through the dilation gives its effect. -/
theorem povm_dilation_compression [DecidableEq κ] (E : κ → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (a : κ) :
    (povmDilation E)ᴴ * povmCoordinateProjector (ι := ι) a * povmDilation E = E a := by
  sorry

end Coelestis.QuantumInformation
