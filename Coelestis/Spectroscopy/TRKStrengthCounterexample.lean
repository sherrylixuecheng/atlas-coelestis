import Coelestis.Spectroscopy.TRKSumRule

/-!
# SP-06 · Two-level counterexample to unit oscillator-strength normalization

In a finite eigenbasis with energies 0 and 1, take the simple ground state 0, unit mass and
reduced Planck constant, and a Hermitian observable with real off-diagonal coupling `a`.
The sole excited-state oscillator strength is `2 * a ^ 2`. The reference-state double
commutator has the same value by SP-06.4. At `a = 1` the transition is nonzero and its
strength is 2, so the canonical reference-state value in SP-06.6 and SP-06.7 is essential
even when the observable has a nonzero transition.

This example concerns the abstract finite-matrix assumptions. Its matrices are
specified in an energy eigenbasis, without imposing a continuum Hamiltonian.

Catalogue id SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open Matrix Coelestis.Response

/-- The two-level oscillator-strength sum is quadratic in the coupling. -/
theorem trk_two_level_strength_sum (a : ℝ) :
    let e : Fin 2 → ℝ := ![0, 1]
    ∃ x : Matrix (Fin 2) (Fin 2) ℂ, x.IsHermitian ∧ IsSimpleGround e 0 ∧
      x 1 0 = (a : ℂ) ∧
      (∑ n ∈ Finset.univ.erase 0, oscillatorStrength 1 1 e x 0 n) = 2 * a ^ 2 := by
  let x : Matrix (Fin 2) (Fin 2) ℂ := !![0, (a : ℂ); (a : ℂ), 0]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [x, conjTranspose_apply]
  · intro n hn
    fin_cases n
    · exact absurd rfl hn
    · simp
  · simp [x]
  · have hExcited : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [hExcited, Finset.sum_singleton]
    norm_num [oscillatorStrength, x, Complex.normSq_apply, pow_two]

/-- The normalized sum and the individual upper bound both fail for a nonzero transition
when the canonical reference-state double-commutator value is removed. -/
theorem trk_sum_rule_fails_without_hTRK_nonzero_transition :
    let e : Fin 2 → ℝ := ![0, 1]
    ∃ x : Matrix (Fin 2) (Fin 2) ℂ, x.IsHermitian ∧ IsSimpleGround e 0 ∧
      x 1 0 ≠ 0 ∧
      ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ 0 0 ≠ ((1 ^ 2 / 1 : ℝ) : ℂ) ∧
      oscillatorStrength 1 1 e x 0 1 = 2 ∧
      (∑ n ∈ Finset.univ.erase 0, oscillatorStrength 1 1 e x 0 n) = 2 := by
  let e : Fin 2 → ℝ := ![0, 1]
  obtain ⟨x, hHerm, hGround, hCoupling, hSum⟩ := trk_two_level_strength_sum 1
  have hSumTwo : (∑ n ∈ Finset.univ.erase 0, oscillatorStrength 1 1 e x 0 n) = 2 := by
    simpa only [one_pow, mul_one] using hSum
  refine ⟨x, hHerm, hGround, ?_, ?_, ?_, hSumTwo⟩
  · simp [hCoupling]
  · intro hCanonical
    have hComm := sum_oscillatorStrength_eq 1 1 e x hHerm 0
    rw [hSumTwo, hCanonical] at hComm
    norm_num at hComm
  · have hExcited : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simpa only [hExcited, Finset.sum_singleton] using hSumTwo

end Coelestis.Spectroscopy
