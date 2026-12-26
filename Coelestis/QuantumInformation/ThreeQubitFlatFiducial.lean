import AsymptoticMagic.PauliGroup
import Mathlib.Tactic

/-!
# QI-58 · A three-qubit state with sixty-three equal Pauli overlaps

The unnormalized state with amplitude `-1 + 2 i` at the zero string and `1` elsewhere has squared
norm `12`, and every nontrivial Pauli overlap has squared modulus `16`. After normalization all
squared overlaps are `1/9` and the fourth moment is `1 + 63/81 = 16/9 = 2·8/9`, so the uniform gap
of QI-58 is false for three qubits. The overlap is a sum of eight Gaussian integers; the finite
check is done on integer data with the kernel and then transported to `ℂ`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AsymptoticMagic

/-- Real part of the integer amplitude. -/
def flatRe (x : F2 3) : ℤ := if x = 0 then -1 else 1

/-- Imaginary part of the integer amplitude. -/
def flatIm (x : F2 3) : ℤ := if x = 0 then 2 else 0

/-- The unnormalized three-qubit state. -/
noncomputable def flatFiducial : QState 3 :=
  fun x => (flatRe x : ℂ) + (flatIm x : ℂ) * Complex.I

private def overlapRe (p : PauliIdx 3) : ℤ :=
  ∑ x : F2 3, chi p.2 x * (flatRe x * flatRe (x + p.1) + flatIm x * flatIm (x + p.1))

private def overlapIm (p : PauliIdx 3) : ℤ :=
  ∑ x : F2 3, chi p.2 x * (flatRe x * flatIm (x + p.1) - flatIm x * flatRe (x + p.1))

private lemma integer_overlap_table :
    ∀ p : PauliIdx 3, p ≠ 0 → overlapRe p ^ 2 + overlapIm p ^ 2 = 16 := by
  decide +kernel

private lemma integer_norm : ∑ x : F2 3, (flatRe x ^ 2 + flatIm x ^ 2) = 12 := by
  decide +kernel

private lemma overlap_eq (p : PauliIdx 3) :
    innerProd flatFiducial (pauliApply p flatFiducial) =
      pauliPh p * ((overlapRe p : ℂ) + (overlapIm p : ℂ) * Complex.I) := by
  unfold innerProd pauliApply overlapRe overlapIm flatFiducial
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, map_intCast]
  linear_combination (-(pauliPh p) * (chi p.2 x : ℂ) * (flatIm x : ℂ) *
    (flatIm (x + p.1) : ℂ)) * Complex.I_sq

/-- The squared norm is twelve. -/
theorem flatFiducial_norm : innerProd flatFiducial flatFiducial = 12 := by
  have h : innerProd flatFiducial flatFiducial =
      ((∑ x : F2 3, (flatRe x ^ 2 + flatIm x ^ 2) : ℤ) : ℂ) := by
    unfold innerProd flatFiducial
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, map_intCast]
    linear_combination (-((flatIm x : ℂ) ^ 2)) * Complex.I_sq
  rw [h, integer_norm]
  norm_num

/-- Every nontrivial Pauli overlap has squared modulus sixteen. -/
theorem flatFiducial_overlap {p : PauliIdx 3} (hp : p ≠ 0) :
    Complex.normSq (innerProd flatFiducial (pauliApply p flatFiducial)) = 16 := by
  rw [overlap_eq, map_mul, pauliPh_normSq, one_mul, ← Complex.ofReal_intCast,
    ← Complex.ofReal_intCast, Complex.normSq_add_mul_I]
  exact_mod_cast integer_overlap_table p hp

/-- The normalized fourth moment equals the Welch value `16/9`; stated without square roots. -/
theorem flatFiducial_moment :
    (∑ p : PauliIdx 3,
      (Complex.normSq (innerProd flatFiducial (pauliApply p flatFiducial)) / 12 ^ 2) ^ 2) =
        2 * 8 / (8 + 1) := by
  have hZero : Complex.normSq (innerProd flatFiducial (pauliApply 0 flatFiducial)) = 144 := by
    rw [pauliApply_zero, flatFiducial_norm]
    norm_num [Complex.normSq_apply]
  have hCard : (Finset.univ.erase (0 : PauliIdx 3)).card = 63 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : PauliIdx 3)), hZero,
    Finset.sum_congr rfl fun p hp => by rw [flatFiducial_overlap (Finset.ne_of_mem_erase hp)],
    Finset.sum_const, hCard]
  norm_num

end Coelestis.QuantumInformation
