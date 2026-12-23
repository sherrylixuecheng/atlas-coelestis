import Mathlib
import CoelestisStatements.QuantumFieldTheory.ScalarFieldMicrocausality

/-!
# QF-01 · Exact CCR on the algebraic symmetric Fock space

A basis of an arbitrary complex one-particle inner-product space gives a
polynomial model for its algebraic symmetric algebra. Creation is
multiplication by the linear polynomial of a one-particle vector.
Annihilation is the derivation extending its inner-product functional.
The commutators are exact for arbitrary vectors, with no finite-mode
cutoff assumption. The Klein–Gordon causal support result then gives
microcausality whenever a one-particle map has the stated antisymmetric
pairing. The positivity and completion of the Fock inner product and
the concrete positive-frequency factorization of the causal pairing
require additional constructions.
-/

set_option autoImplicit false
open scoped InnerProductSpace

attribute [local instance] LieRing.ofAssociativeRing

namespace Coelestis.QuantumFieldTheory

open MvPolynomial

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The degree-one polynomial corresponding to a one-particle vector. -/
noncomputable def scalarFockLinearPolynomial (b : Module.Basis ι ℂ E) :
    E →ₗ[ℂ] MvPolynomial ι ℂ :=
  (Finsupp.linearCombination ℂ X).comp b.repr.toLinearMap

/-- Contraction by the one-particle inner product, extended by the product rule. -/
noncomputable def scalarFockAnnihilation (b : Module.Basis ι ℂ E) (v : E) :
    Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
  MvPolynomial.mkDerivation ℂ (fun i => C (⟪v, b i⟫_ℂ))

/-- Algebraic scalar field on the polynomial realization of the symmetric algebra. -/
noncomputable def scalarPolynomialField (b : Module.Basis ι ℂ E) (v : E) :
    Module.End ℂ (MvPolynomial ι ℂ) :=
  (scalarFockAnnihilation b v).toLinearMap +
    LinearMap.mulLeft ℂ (scalarFockLinearPolynomial b v)

/-- The mixed creation-annihilation commutator is the one-particle pairing. -/
theorem scalar_fock_annihilation_linear_polynomial (b : Module.Basis ι ℂ E) (v w : E) :
    scalarFockAnnihilation b v (scalarFockLinearPolynomial b w) = C (⟪v, w⟫_ℂ) := by
  sorry

/-- Exact algebraic CCR for any pair of one-particle vectors. -/
theorem scalar_polynomial_field_ccr (b : Module.Basis ι ℂ E) (v w : E) :
    ⁅scalarPolynomialField b v, scalarPolynomialField b w⁆ =
      (⟪v, w⟫_ℂ - ⟪w, v⟫_ℂ) • 1 := by
  sorry

open Minkowski CausalRelation in
/-- For the causal Klein–Gordon pairing, the exact algebraic CCR of
the one-particle realization implies spacelike commutation. -/
theorem scalar_polynomial_field_spacelike {d : ℕ} (b : Module.Basis ι ℂ E)
    (m : ℝ) (oneParticle : TestField d ℂ → E) (f g : TestField d ℂ)
    (hPair : ⟪oneParticle f, oneParticle g⟫_ℂ - ⟪oneParticle g, oneParticle f⟫_ℂ =
      Complex.I * scalarFieldCausalPairing m f g)
    (hSpacelike : Disjoint (tsupport (f : SpaceTime d → ℂ))
      ((causalRelation d).causalHull (tsupport (g : SpaceTime d → ℂ)))) :
    Commute (scalarPolynomialField b (oneParticle f)) (scalarPolynomialField b (oneParticle g)) := by
  sorry

end Coelestis.QuantumFieldTheory
