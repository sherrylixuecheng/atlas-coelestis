import Coelestis.QuantumFieldTheory.ScalarPolynomialFock

/-! QF-01 · One-particle contractions in a one-dimensional polynomial Fock space. -/

set_option autoImplicit false
open scoped InnerProductSpace
open MvPolynomial

namespace Coelestis.QuantumFieldTheory

example :
    scalarFockAnnihilation (Module.Basis.singleton PUnit ℂ) (1 : ℂ) (X PUnit.unit) = 1 := by
  simp [scalarFockAnnihilation, Module.Basis.singleton_apply]

example :
    scalarFockAnnihilation (Module.Basis.singleton PUnit ℂ) (1 : ℂ)
      (scalarFockLinearPolynomial (Module.Basis.singleton PUnit ℂ) (2 : ℂ)) = C 2 := by
  rw [scalar_fock_annihilation_linear_polynomial]
  simp [RCLike.inner_apply']

end Coelestis.QuantumFieldTheory
