import CoelestisStatements.Electromagnetism.RetardedMaxwellFieldAssembly

/-!
# EL-08 · Existence and uniqueness of the retarded Maxwell tensor

In flat Minkowski spacetime with unit light speed, a smooth conserved
four-current with past-compact support gives a retarded electromagnetic
field tensor. Its components satisfy the sourced divergence equation with
the permeability `μ₀`, and the raised cyclic equation follows from the
antisymmetric gradient of the smooth retarded potential.

Uniqueness compares native tensors with smooth, past-compact components
satisfying antisymmetry and both Maxwell equations. The difference has
homogeneous divergence and cyclic equations. Commuting mixed derivatives
shows that each component of the difference solves a homogeneous scalar
wave equation, and past-compact uniqueness forces it to vanish.
Catalogue id: EL-08.
-/

set_option autoImplicit false

open Electromagnetism ElectromagneticPotential Minkowski KleinGordon.Spacetime GreenOperator
  WaveEquation SpaceTime minkowskiMatrix realLorentzTensor TensorSpecies Tensor TensorProduct
  Tensorial
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The `(μ, ν)` raised component of a Physlib electromagnetic tensor. -/
noncomputable def maxwellTensorComponent {d : ℕ}
    (F : SpaceTime d → Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d) (μ ν : Fin 1 ⊕ Fin d) :
    SpaceTime d → ℝ := fun x => toScalar {F x | [μ] [ν]}ᵀ

/-- A conserved past-compact current has a retarded Maxwell tensor. Any
smooth past-compact skew tensor that solves the same sourced divergence
equation and the homogeneous cyclic equation equals it. -/
theorem retarded_maxwell_tensor_exists_unique {d : ℕ} (𝓕 : FreeSpace)
    (J : LorentzCurrentDensity d) (hJ : ContDiff ℝ ∞ J)
    (hJPC : (causalRelation d).IsPastCompact (tsupport J))
    (hConserved : ∀ x, ∑ μ, ∂_ μ (fun y => J y μ) x = 0) :
    ∃ F : SpaceTime d → Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d,
      (∀ μ ν, ContDiff ℝ ∞ (maxwellTensorComponent F μ ν)) ∧
      (∀ μ ν x, maxwellTensorComponent F μ ν x = -maxwellTensorComponent F ν μ x) ∧
      (∀ μ ν, tsupport (maxwellTensorComponent F μ ν) ⊆
        (causalRelation d).causalFuture (tsupport J)) ∧
      (∀ ν x, ∑ μ, ∂_ μ (maxwellTensorComponent F μ ν) x = 𝓕.μ₀ * J x ν) ∧
      (∀ κ μ ν x, η κ κ * ∂_ κ (maxwellTensorComponent F μ ν) x +
        η μ μ * ∂_ μ (maxwellTensorComponent F ν κ) x +
        η ν ν * ∂_ ν (maxwellTensorComponent F κ μ) x = 0) ∧
      ∀ G : SpaceTime d → Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d,
        (∀ μ ν, ContDiff ℝ ∞ (maxwellTensorComponent G μ ν)) →
        (∀ μ ν x, maxwellTensorComponent G μ ν x = -maxwellTensorComponent G ν μ x) →
        (∀ μ ν, (causalRelation d).IsPastCompact (tsupport (maxwellTensorComponent G μ ν))) →
        (∀ ν x, ∑ μ, ∂_ μ (maxwellTensorComponent G μ ν) x = 𝓕.μ₀ * J x ν) →
        (∀ κ μ ν x, η κ κ * ∂_ κ (maxwellTensorComponent G μ ν) x +
          η μ μ * ∂_ μ (maxwellTensorComponent G ν κ) x +
          η ν ν * ∂_ ν (maxwellTensorComponent G κ μ) x = 0) →
        G = F := by
  sorry

end Coelestis.Electromagnetism
