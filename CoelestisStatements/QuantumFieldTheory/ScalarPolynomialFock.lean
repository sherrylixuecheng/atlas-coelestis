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
  let D : E →ₗ[ℂ] MvPolynomial ι ℂ :=
    (scalarFockAnnihilation b v).toLinearMap.comp (scalarFockLinearPolynomial b)
  let Cinner : E →ₗ[ℂ] MvPolynomial ι ℂ :=
    (Algebra.linearMap ℂ (MvPolynomial ι ℂ)).comp (innerSL ℂ v).toLinearMap
  have h : D = Cinner := by
    apply b.ext
    intro i
    change scalarFockAnnihilation b v (Finsupp.linearCombination ℂ X (b.repr (b i))) =
      C (⟪v, b i⟫_ℂ)
    rw [b.repr_self, Finsupp.linearCombination_single, one_smul]
    simp [scalarFockAnnihilation]
  exact LinearMap.congr_fun h w

/-- Exact algebraic CCR for any pair of one-particle vectors. -/
theorem scalar_polynomial_field_ccr (b : Module.Basis ι ℂ E) (v w : E) :
    ⁅scalarPolynomialField b v, scalarPolynomialField b w⁆ =
      (⟪v, w⟫_ℂ - ⟪w, v⟫_ℂ) • 1 := by
  let D := scalarFockAnnihilation b v
  let D' := scalarFockAnnihilation b w
  let x := scalarFockLinearPolynomial b v
  let y := scalarFockLinearPolynomial b w
  have hD (p : MvPolynomial ι ℂ) : D (D' p) = D' (D p) := by
    have h : ⁅D, D'⁆ = 0 := by
      apply MvPolynomial.derivation_ext
      intro i
      simp [Derivation.commutator_apply, D, D', scalarFockAnnihilation]
    have hp := congrArg (fun d : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) => d p) h
    change ⁅D, D'⁆ p = (0 : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)) p at hp
    exact sub_eq_zero.mp (by
      simpa only [Derivation.commutator_apply, Derivation.zero_apply] using hp)
  have hy : D y = C (⟪v, w⟫_ℂ) := scalar_fock_annihilation_linear_polynomial b v w
  have hx : D' x = C (⟪w, v⟫_ℂ) := scalar_fock_annihilation_linear_polynomial b w v
  apply LinearMap.ext
  intro p
  change D (D' p + y * p) + x * (D' p + y * p) -
      (D' (D p + x * p) + y * (D p + x * p)) =
    (⟪v, w⟫_ℂ - ⟪w, v⟫_ℂ) • p
  simp only [map_add, Derivation.leibniz, hy, hx, hD, smul_eq_mul, Algebra.smul_def,
    map_sub, mul_add]
  change D' (D p) + (y * D p + p * C (⟪v, w⟫_ℂ)) + (x * D' p + x * (y * p)) -
      (D' (D p) + (x * D' p + p * C (⟪w, v⟫_ℂ)) + (y * D p + y * (x * p))) =
    (C (⟪v, w⟫_ℂ) - C (⟪w, v⟫_ℂ)) * p
  ring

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
  exact scalarField_commute_of_spacelike m (fun h => scalarPolynomialField b (oneParticle h)) f g
    ((scalar_polynomial_field_ccr b _ _).trans (by rw [hPair])) hSpacelike

end Coelestis.QuantumFieldTheory
