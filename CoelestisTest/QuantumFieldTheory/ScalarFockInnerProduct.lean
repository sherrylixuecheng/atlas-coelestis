import Coelestis.QuantumFieldTheory.ScalarFockInnerProduct

/-! # QF-01 · Fock weights and one-mode Fock inner products

The one-element basis of `ℂ` is orthonormal, so the adjointness and symmetry hypotheses hold
there. The Fock weight of three quanta in one mode is `3! = 6`, and the one-particle vectors
`φ(3)Ω` and `φ(2 + i)Ω` have inner product `conj 3 · (2 + i) = 6 + 3i`. -/

set_option autoImplicit false
open MvPolynomial Coelestis.QuantumFieldTheory
open scoped InnerProductSpace

private theorem singleton_orthonormal :
    Orthonormal ℂ (Module.Basis.singleton PUnit ℂ) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [Module.Basis.singleton_apply]

/-- Non-vacuity: the field is symmetric on the one-mode model. -/
example (P Q : MvPolynomial PUnit ℂ) :
    scalarFockInner (scalarPolynomialField (Module.Basis.singleton PUnit ℂ) (1 : ℂ) P) Q =
      scalarFockInner P (scalarPolynomialField (Module.Basis.singleton PUnit ℂ) (1 : ℂ) Q) :=
  scalar_polynomial_field_symmetric _ singleton_orthonormal _ P Q

/-- Known answer: the Fock weight of three quanta in one mode is `3! = 6`. -/
example : scalarFockWeight (Finsupp.single PUnit.unit 3) = 6 := by
  rw [scalarFockWeight, Finsupp.prod_single_index (by rfl)]
  rfl

/-- Known answer: the one-particle inner product of `φ(3)Ω` and `φ(2 + i)Ω` is `6 + 3i`. -/
example :
    scalarFockInner (scalarPolynomialField (Module.Basis.singleton PUnit ℂ) (3 : ℂ) 1)
      (scalarPolynomialField (Module.Basis.singleton PUnit ℂ) (2 + Complex.I) 1) =
      6 + 3 * Complex.I := by
  rw [scalar_polynomial_field_vacuum_inner _ singleton_orthonormal]
  simp only [RCLike.inner_apply', show (starRingEnd ℂ) 3 = 3 from map_ofNat _ 3]
  ring

/-- Non-vacuity of positivity: the one-quantum vector `X` has positive Fock norm. -/
example : 0 < (scalarFockInner (X PUnit.unit : MvPolynomial PUnit ℂ) (X PUnit.unit)).re :=
  scalar_fock_inner_self_pos _ (X_ne_zero _)
