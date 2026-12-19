import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# QI-112 · Complex Weyl overlap magnitudes of the qutrit integer witness

Interpret the encoded (3,4,5) fiducial as the complex vector (0,5,−3−4i).
Using an explicit primitive cube root and cyclic shifts, verify directly that
its squared norm is 50 and all eight nonidentity Weyl overlaps have squared
magnitude 625. Dividing by its squared norm in the inner product yields 1/4
for the normalized state's squared overlap. This bridges the encoded
fiducial to physical complex overlap data, without classifying Clifford
stabilizers.
-/

namespace Coelestis.QuantumInformation

open scoped ComplexConjugate

/-- A primitive cube root for the clock phases. -/
noncomputable def qutritCubeRoot : ℂ := (-1 / 2 : ℝ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- The rational-circle complex witness before normalization. -/
def qutritComplexWitness : Fin 3 → ℂ := ![0, 5, -3 - 4 * Complex.I]

/-- The overlap of the unnormalized witness with a cyclic Weyl displacement. -/
noncomputable def qutritWeylOverlap (p q : Fin 3) : ℂ :=
  ∑ j : Fin 3, conj (qutritComplexWitness j) *
    (qutritCubeRoot ^ (q.val * j.val) * qutritComplexWitness (j + p))

/-- The eight nontrivial complex Weyl overlaps of the normalized witness have square 1/4. -/
theorem qutrit_complex_weyl_witness :
    (∑ i : Fin 3, Complex.normSq (qutritComplexWitness i)) = 50 ∧
      ∀ p q : Fin 3, p ≠ 0 ∨ q ≠ 0 →
        Complex.normSq (qutritWeylOverlap p q / 50) = 1 / 4 := by
  sorry

end Coelestis.QuantumInformation
