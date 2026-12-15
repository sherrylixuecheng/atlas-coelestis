import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The weak-field D Orgel diagram (IC-06)

Restrict an isolated, fixed-spin D ground term to the two cubic orbital blocks
E (dimension 2) and T₂ (dimension 3). In octahedral symmetry the labels are E_g
and T₂g. The cubic reduction and the scalar form of the Hamiltonian on each
block are physical inputs. The spin multiplicity is common to both blocks and
is suppressed in the orbital characteristic polynomial.

The shifts are measured from the orbital barycentre. The signed Dq convention
is E − T₂ = 10q; q > 0 describes octahedral d¹ and high-spin d⁶ and tetrahedral
high-spin d⁴ and d⁹. Reversing the field order gives q < 0 for the other side of
the D diagram. The configuration-to-sign assignments are physical inputs.

The two linear equations give the branch shifts. The diagonal characteristic
polynomial gives their orbital multiplicities and the free-ion degeneracy.
Taking positive energy differences between the two same-spin branches gives
one transition energy in nonzero field. No claim about a nonzero electric-dipole
matrix element is made. The F/P diagram, term mixing, strong-field spin
crossovers and spin-orbit splitting are outside this model.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Polynomial

/-- One fixed-spin orbital block decomposition of a cubic D term. -/
def orgelDHamiltonian (e t : ℝ) : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => e) (fun _ => t))

/-- The orbital barycentre and signed gap determine both branch shifts. -/
theorem orgel_d_shifts (e t q : ℝ) (hBarycentre : 2 * e + 3 * t = 0)
    (hGap : e - t = 10 * q) :
    e = 6 * q ∧ t = -4 * q := by
  exact ⟨by linarith, by linarith⟩

/-- The cubic branches have orbital multiplicities two and three when the
field is nonzero. At zero field the characteristic polynomial is X⁵. -/
theorem orgel_d_charpoly (e t q : ℝ) (hBarycentre : 2 * e + 3 * t = 0)
    (hGap : e - t = 10 * q) :
    (orgelDHamiltonian e t).charpoly =
      (X - C (6 * q)) ^ 2 * (X - C (-4 * q)) ^ 3 := by
  obtain ⟨rfl, rfl⟩ := orgel_d_shifts e t q hBarycentre hGap
  rw [orgelDHamiltonian, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp

/-- Reversing the signed field reverses which same-spin branch lies lower. -/
theorem orgel_d_order (e t q : ℝ) (hGap : e - t = 10 * q) :
    (t < e ↔ 0 < q) ∧ (e < t ↔ q < 0) ∧ (e = t ↔ q = 0) := by
  constructor <;> [skip; constructor] <;> constructor <;> intro h <;> linarith

/-- There is exactly one positive upward energy difference among the two
same-spin terms for nonzero field, of magnitude 10 |q|. -/
theorem orgel_d_transition (e t q energy : ℝ) (hGap : e - t = 10 * q) :
    (0 < energy ∧ (energy = e - t ∨ energy = t - e)) ↔
      q ≠ 0 ∧ energy = 10 * |q| := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [abs_of_neg hq]
    constructor
    · rintro ⟨hPositive, hEnergy | hEnergy⟩
      · linarith
      · exact ⟨ne_of_lt hq, by linarith⟩
    · rintro ⟨_, hEnergy⟩
      exact ⟨by linarith, Or.inr (by linarith)⟩
  · simp only [abs_zero, mul_zero, ne_eq, not_true_eq_false, false_and, iff_false]
    rintro ⟨hPositive, hEnergy | hEnergy⟩ <;> linarith
  · rw [abs_of_pos hq]
    constructor
    · rintro ⟨hPositive, hEnergy | hEnergy⟩
      · exact ⟨ne_of_gt hq, by linarith⟩
      · linarith
    · rintro ⟨_, hEnergy⟩
      exact ⟨by linarith, Or.inl (by linarith)⟩

end Coelestis.Inorganic
