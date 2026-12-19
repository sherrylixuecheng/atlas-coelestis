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
  let ω := qutritCubeRoot
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hωsq : Complex.normSq ω = 1 := by
    norm_num [ω, qutritCubeRoot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    nlinarith
  have hωsum : ω ^ 2 + ω = -1 := by
    apply Complex.ext
    · norm_num [ω, qutritCubeRoot, pow_two, Complex.mul_re, Complex.mul_im]
      nlinarith
    · norm_num [ω, qutritCubeRoot, pow_two, Complex.mul_re, Complex.mul_im]
      ring
  have hω4 : ω ^ 4 = ω := by
    have h3 : ω ^ 3 = 1 := by
      linear_combination (ω - 1) * hωsum
    rw [show 4 = 3 + 1 by decide, pow_add, h3, one_mul, pow_one]
  have hEntry : Complex.normSq (-3 - 4 * Complex.I) = 25 := by
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have hEntryConj : Complex.normSq (-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I) = 25 := by
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have hFive : conj (5 : ℂ) = 5 := by
    apply Complex.ext <;> norm_num
  have hProd : (-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I) * (-3 - 4 * Complex.I) = 25 := by
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]
  have hRoot : Complex.normSq qutritCubeRoot = 1 := hωsq
  have hOv : ∀ p q : Fin 3, p ≠ 0 ∨ q ≠ 0 → Complex.normSq (qutritWeylOverlap p q) = 625 := by
    intro p q h
    fin_cases p <;> fin_cases q <;>
      simp [qutritWeylOverlap, qutritComplexWitness, Fin.sum_univ_succ] at h ⊢
    all_goals try norm_num [hEntry, hEntryConj, hRoot]
    · have hh : (conj (5 : ℂ)) * (qutritCubeRoot * 5) +
          (-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I) *
            (qutritCubeRoot ^ 2 * (-3 - 4 * Complex.I)) = -25 := by
        calc
          _ = 25 * (ω + ω ^ 2) := by
            change _ = 25 * (qutritCubeRoot + qutritCubeRoot ^ 2)
            rw [mul_left_comm ((-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I)),
              hProd, hFive]
            ring
          _ = _ := by linear_combination (25 : ℂ) * hωsum
      rw [hh]
      norm_num [Complex.normSq_apply]
    · have hh : (conj (5 : ℂ)) * (qutritCubeRoot ^ 2 * 5) +
          (-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I) *
            (qutritCubeRoot ^ 4 * (-3 - 4 * Complex.I)) = -25 := by
        rw [show qutritCubeRoot ^ 4 = qutritCubeRoot from hω4]
        calc
          _ = 25 * (ω ^ 2 + ω) := by
            change _ = 25 * (qutritCubeRoot ^ 2 + qutritCubeRoot)
            rw [mul_left_comm ((-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I)),
              hProd, hFive]
            ring
          _ = _ := by rw [hωsum]; norm_num
      rw [hh]
      norm_num [Complex.normSq_apply]
  refine ⟨?_, fun p q h => ?_⟩
  · norm_num [qutritComplexWitness, Fin.sum_univ_succ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  · rw [Complex.normSq_div, hOv p q h]
    norm_num [Complex.normSq_apply]

end Coelestis.QuantumInformation
