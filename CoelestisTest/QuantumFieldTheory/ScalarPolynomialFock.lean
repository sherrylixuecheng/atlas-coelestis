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

/-- Known answer for a non-real pairing: contracting with `v = 3` the linear
polynomial of `w = 2 + i` gives `C (conj 3 · (2 + i)) = C (6 + 3i)`. -/
example :
    scalarFockAnnihilation (Module.Basis.singleton PUnit ℂ) (3 : ℂ)
      (scalarFockLinearPolynomial (Module.Basis.singleton PUnit ℂ) (2 + Complex.I)) =
      C (6 + 3 * Complex.I) := by
  rw [scalar_fock_annihilation_linear_polynomial]
  congr 1
  simp only [RCLike.inner_apply', show (starRingEnd ℂ) 3 = 3 from map_ofNat _ 3]
  ring

/-- Non-vanishing commutator: `⁅φ(1), φ(i)⁆ = (⟪1,i⟫ - ⟪i,1⟫) • 1 = (2i) • 1`. -/
example :
    ⁅scalarPolynomialField (Module.Basis.singleton PUnit ℂ) (1 : ℂ),
      scalarPolynomialField (Module.Basis.singleton PUnit ℂ) Complex.I⁆ =
      (2 * Complex.I) • (1 : Module.End ℂ (MvPolynomial PUnit ℂ)) := by
  rw [scalar_polynomial_field_ccr]
  congr 1
  simp [RCLike.inner_apply', Complex.conj_I]
  ring

end Coelestis.QuantumFieldTheory
