import FermionicLean.Fock.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MB-25 · Dirac operators on the Jordan–Wigner bit basis

With the imported Majorana signs, the complex combinations (x+i y)/2
and (x−i y)/2 lower and raise the occupation of the target bit.
Both retain exactly the same preceding-mode parity as the Majorana flip.
The representation is finite.
-/
namespace Coelestis.ManyBody

open Fermionic Matrix

/-- Dirac lowering and raising select the occupied and unoccupied input
columns of the same signed Jordan–Wigner bit flip. -/
theorem jordanWigner_dirac_entries {n : ℕ} (j : Fin n) (u v : FockIndex n) :
    ((2 : ℂ)⁻¹ • (majorana (Sum.inl j) + Complex.I • majorana (Sum.inr j))) u v =
      (if v j = 0 then 0 else majorana (Sum.inl j) u v) ∧
    ((2 : ℂ)⁻¹ • (majorana (Sum.inl j) - Complex.I • majorana (Sum.inr j))) u v =
      (if v j = 0 then majorana (Sum.inl j) u v else 0) := by
  have hDiag : (jwString j * pauliX j * pauliZ j) u v =
      (jwString j * pauliX j) u v * bitSign (v j) := by rw [pauliZ, mul_diagonal]
  simp only [majorana, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, hDiag]
  rw [← mul_assoc Complex.I, Complex.I_mul_I]
  by_cases h : v j = 0
  · simp [bitSign, h]
    ring
  · simp [bitSign, h]
    ring

end Coelestis.ManyBody
