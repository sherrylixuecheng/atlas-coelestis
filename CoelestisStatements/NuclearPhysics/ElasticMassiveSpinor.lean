import CoelestisStatements.NuclearPhysics.ElasticElectronSpinSum

/-!
# NP-21 · Physical spin completeness for the massive target

A positive-energy on-shell momentum of mass `M > 0` admits two normalized
positive-energy Dirac spinors in the same Physlib chiral basis as the lepton.
Take the two rest spin columns `R = [I; I]` and apply
`(p̸ + M) / √(2(p⁰ + M))`. The Dirac equation and the two outer-product
identities follow from `p̸² = M²` and `{p̸,γ⁰} = 2p⁰`.

This is the free external-state completeness needed for the spin-half
Born tensor. The electromagnetic vertex and form factors are separate
inputs. Catalogue: NP-21. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Fermion.Dirac Coelestis.ParticlePhysics
open scoped Lorentz.Vector Matrix

namespace Coelestis.NuclearPhysics

/-- A physical covariantly normalized massive Dirac spin pair, stored in columns. -/
noncomputable def ElasticMassiveSpinPair (M : ℝ) (p : Lorentz.Vector)
    (U : Matrix (Fin 4) (Fin 2) ℂ) : Prop :=
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  partonSlash p * U = M • U ∧
    Uᴴ * U = (2 * p (Sum.inl 0)) • 1 ∧
    U * Uᴴ * G = partonSlash p + M • 1

/-- The two rest spin columns of the chiral representation, each of squared norm two. -/
def elasticMassiveRestSpinors : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, 1; 1, 0; 0, 1]

/-- Project the rest columns to the future mass shell, with covariant normalization. -/
noncomputable def elasticMassiveSpinors (M : ℝ) (p : Lorentz.Vector) :
    Matrix (Fin 4) (Fin 2) ℂ :=
  (Real.sqrt (2 * (p (Sum.inl 0) + M)))⁻¹ •
    ((partonSlash p + M • 1) * elasticMassiveRestSpinors)

/-- The explicit columns solve the massive Dirac equation, have norm squared `2p⁰`,
and satisfy the particle spin sum `Σ u ū = p̸ + M`. -/
theorem elastic_massive_spinors_complete (M : ℝ) (p : Lorentz.Vector)
    (hM : 0 < M) (hE : 0 < p (Sum.inl 0)) (hp : ⟪p, p⟫ₘ = M ^ 2) :
    ElasticMassiveSpinPair M p (elasticMassiveSpinors M p) := by
  sorry

end Coelestis.NuclearPhysics
