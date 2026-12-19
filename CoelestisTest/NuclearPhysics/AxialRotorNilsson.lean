import Coelestis.NuclearPhysics.AxialRotorNilsson
import Mathlib.Tactic.FinCases

open Coelestis.NuclearPhysics Matrix

-- I = 3, K = 1, E_K = 5, ℏ = 1 and J = 1/2 give energy 16.
example : axialRotorEnergy 5 1 (1 / 2) 3 1 = 16 := by
  norm_num [axialRotorEnergy]

-- For the even-spin band from a K = 0 intrinsic state, E(2) = 6 and E(4) = 20.
example : axialRotorEnergy 0 1 (1 / 2) 4 0 -
    axialRotorEnergy 0 1 (1 / 2) 2 0 = 14 := by
  norm_num [axialRotorEnergy]

-- A nonzero simultaneous Casimir and body-axis eigenstate meets the band hypotheses.
example :
    let state : ℝ := 1
    let casimir : Module.End ℝ ℝ := (12 : ℝ) • LinearMap.id
    let bodyAxis : Module.End ℝ ℝ := LinearMap.id
    state ≠ 0 ∧ casimir state = ((3 : ℝ) * (3 + 1)) • state ∧ bodyAxis state = (1 : ℝ) • state := by
  norm_num

example : ((-1 : ℝ) ^ 4) • (1 : ℝ) = (1 : ℝ) :=
  (axial_rotor_even_spin_iff 4 (by norm_num)).mpr ⟨2, rfl⟩

section Nilsson

-- A three-state truncation with a two-state symmetry block and a distinct third state.
private def toyOmega : Fin 3 → ℤ := ![1, 1, -1]

private def toyParity : Fin 3 → Bool := ![false, false, false]

private def toyOscillator : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, 1, 0; 1, 2, 0; 0, 0, 4]

private theorem toySymmetry :
    ∀ labels ∈ [fun i => (toyOmega i : ℂ), fun i => if toyParity i then 1 else -1],
      Commute toyOscillator (diagonal labels) ∧ Commute (0 : Matrix (Fin 3) (Fin 3) ℂ)
        (diagonal labels) ∧ Commute (0 : Matrix (Fin 3) (Fin 3) ℂ) (diagonal labels) := by
  intro labels hLabels
  refine ⟨?_, Commute.zero_left _, Commute.zero_left _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hLabels
  rcases hLabels with rfl | rfl <;>
    ext i j <;> simp only [mul_diagonal, diagonal_mul] <;> fin_cases i <;> fin_cases j <;>
    norm_num [toyOmega, toyParity, toyOscillator]

example : axialNilssonHamiltonian toyOscillator 0 0 1 1 0 2 = 0 :=
  nilsson_axial_parity_selection toyOscillator 0 0 1 1 toyOmega toyParity toySymmetry
    (Or.inl (by decide))

-- The same sector can still mix. Its projected block has eigenvalues 1 and 3.
example :
    (axialNilssonHamiltonian toyOscillator 0 0 1 1) *ᵥ ![1, 1, 0] = (3 : ℂ) • ![1, 1, 0] ∧
    (axialNilssonHamiltonian toyOscillator 0 0 1 1) *ᵥ ![1, -1, 0] = (1 : ℂ) • ![1, -1, 0] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [axialNilssonHamiltonian, toyOscillator, mulVec, dotProduct, Fin.sum_univ_succ]

end Nilsson
