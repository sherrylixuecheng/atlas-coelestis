import CoelestisStatements.Response.RamseyShielding
import CoelestisStatements.Response.EnergyDerivatives

/-! # RS-13 · Exact finite-field Ramsey shielding

The actual finite electronic ground energy is evaluated in the two fields
of a simple-reference Hamiltonian with signed Hermitian coefficients A,
B, and C for the first, second, and product fields respectively. Its
centered four-energy quotient converges to the existing Ramsey coefficient.
The proof embeds the physical fields into the affine finite-field energy
with field vector (x,y,xy) and uses its verified cubic remainder. This is a
finite-field limit of electronic energies. -/

set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact ground-state energy after the two signed fields and their product
coupling are applied to the electronic Hamiltonian. -/
noncomputable def ramseyGroundEnergy
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (x y : ℝ) : ℝ :=
  QM.Finite.groundEnergy
    (diagonal (fun i => (e i : ℂ)) + (x : ℂ) • A + (y : ℂ) • B + ((x * y : ℝ) : ℂ) • C)

/-- The mixed electronic coefficient is the limit of the actual central
four-energy shielding quotient. -/
theorem tendsto_ramsey_finiteField
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) :
    let E := ramseyGroundEnergy e A B C
    Tendsto (fun t : ℝ => (E t t - E t (-t) - E (-t) t + E (-t) (-t)) / (4 * t ^ 2))
      (𝓝[≠] 0) (𝓝 (ramseyShielding e A B C g)) := by
  sorry

end Coelestis.Response
