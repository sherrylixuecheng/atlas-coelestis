import Coelestis.Plasma.IdealMHDFiniteEnergy

/-! The one-coordinate zero stiffness has no exponentially growing mode.
The one-coordinate negative unit stiffness has a mode of unit growth rate. -/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix

example : ¬ ∃ (γ : ℝ) (v : Fin 1 → ℝ), 0 < γ ∧ v ≠ 0 ∧
    (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = (-(γ ^ 2) : ℝ) • v :=
  (finiteMHDEnergy_iff_no_growing_mode 0 isHermitian_zero).mp Matrix.PosSemidef.zero

example : ¬ (-1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  intro hPSD
  apply (finiteMHDEnergy_iff_no_growing_mode _ isHermitian_one.neg).mp hPSD
  refine ⟨1, fun _ => 1, zero_lt_one, ?_, ?_⟩
  · intro h
    have hEntry := congrFun h 0
    norm_num at hEntry
  · simp [Matrix.neg_mulVec]

/-- A coupled two-coordinate stiffness `[[2, −3], [−3, 2]]` (eigenvalues `−1` and `5`). Known answer:
the mode `(1, 1)` grows at rate `γ = 1`, so the theorem shows the energy is not positive
semidefinite although both diagonal entries are positive. -/
example : ¬ (!![2, -3; -3, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hHerm : (!![2, -3; -3, 2] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  intro hPSD
  apply (finiteMHDEnergy_iff_no_growing_mode _ hHerm).mp hPSD
  refine ⟨1, ![1, 1], zero_lt_one, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

end Coelestis.Plasma
