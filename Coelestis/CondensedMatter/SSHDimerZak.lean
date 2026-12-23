import Coelestis.ExcitedStates.BerryLatitudeHolonomy
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# CD-42 · Continuum Zak holonomy in the SSH intercell dimer limit

Set the intracell hopping v to zero and the intercell hopping w to one.
The continuum Bloch Hamiltonian has lower-left entry exp(ik) and
upper-right entry exp(−ik). The normalized lower-band frame is
(1,−exp(ik))/sqrt(2). Verify its eigenvalue and use the continuum connection
integral to compute the Zak holonomy −1.
-/

namespace Coelestis.CondensedMatter

open Matrix MeasureTheory Coelestis.ExcitedStates
open scoped ComplexConjugate

/-- Bloch Hamiltonian in the intercell-only SSH dimer limit. -/
noncomputable def sshIntercellHamiltonian (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, conj (Complex.exp ((k : ℂ) * Complex.I)); Complex.exp ((k : ℂ) * Complex.I), 0]

/-- The continuum occupied eigenmode in the intercell dimer limit. -/
theorem ssh_intercell_lower_eigenmode (k : ℝ) :
    let c := Real.sqrt (1 / 2)
    let ψ : Fin 2 → ℂ := ![(c : ℂ), berryLatitudeComponent (-c) k]
    sshIntercellHamiltonian k *ᵥ ψ = -(ψ) := by
  dsimp only
  have hNorm : ‖Complex.exp ((k : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  ext i
  fin_cases i <;> simp [sshIntercellHamiltonian, berryLatitudeComponent,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [mul_left_comm]
    simp [Complex.conj_mul', hNorm]
  · ring

/-- The continuum lower-band Zak phase is π modulo 2π in the intercell dimer limit. -/
theorem ssh_intercell_zak_holonomy :
    Complex.exp (((∫ k in 0..(2 * Real.pi),
      berryLatitudeConnection (-(Real.sqrt (1 / 2))) k) : ℝ) * Complex.I) = -1 := by
  let c := Real.sqrt (1 / 2)
  have hs : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h := (berry_latitude_holonomy (c := c) (s := -c) (by rw [neg_sq, hs]; norm_num)).2.2
  change _ = -1
  rw [h, neg_sq, hs, show (-(2 * Real.pi * (1 / 2)) : ℝ) = -Real.pi by ring]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_mul_I]
  simp

end Coelestis.CondensedMatter
