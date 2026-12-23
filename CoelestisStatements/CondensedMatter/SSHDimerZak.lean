import CoelestisStatements.ExcitedStates.BerryLatitudeHolonomy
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
  sorry

/-- The continuum lower-band Zak phase is π modulo 2π in the intercell dimer limit. -/
theorem ssh_intercell_zak_holonomy :
    Complex.exp (((∫ k in 0..(2 * Real.pi),
      berryLatitudeConnection (-(Real.sqrt (1 / 2))) k) : ℝ) * Complex.I) = -1 := by
  sorry

end Coelestis.CondensedMatter
