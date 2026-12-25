import Coelestis.ParticlePhysics.AxialAnomalyTorusESA

/-!
# Tests for essential self-adjointness and `L²` zero modes from an eigenbasis (PP-10)

Witness: on `H = E = ℂ¹` the standard basis is a Hilbert basis of eigenvectors of `D = 0`
(eigenvalue `0`) and of `D = 1` (eigenvalue `1`), with `j` the identity, so every hypothesis of
`eigenbasis_esa_zero_modes` holds. Known answers: for `D = 0` the closure has a one-dimensional
kernel; for `D = 1` its kernel is zero.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

/-- The standard Hilbert basis of `ℂ¹`. -/
noncomputable def esaBasis : HilbertBasis (Fin 1) ℂ (EuclideanSpace ℂ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℂ).toHilbertBasis

/-- Witness and known answer: `D = 0` on `ℂ¹` is essentially self-adjoint with a
one-dimensional space of zero modes. -/
example : (transportOp (0 : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1))
      (LinearIsometry.id)).IsEssentiallySelfAdjoint ∧
    Module.finrank ℂ ((LinearMap.ker (0 : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 1))).map (LinearIsometry.id (R := ℂ)
        (E := EuclideanSpace ℂ (Fin 1))).toLinearMap) = 1 := by
  obtain ⟨h1, -, h3⟩ := eigenbasis_esa_zero_modes (0 : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] _)
    (fun _ _ => by simp) LinearIsometry.id esaBasis esaBasis (fun _ => rfl) (fun _ => 0)
    (fun _ => by simp)
  refine ⟨h1, ?_⟩
  rw [h3, LinearMap.ker_zero, finrank_top, finrank_euclideanSpace, Fintype.card_fin]

/-- Known answer: `D = 1` (eigenvalue `1`) has no zero modes in the closure. -/
example : (LinearMap.ker (transportOp (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 1)))
      LinearIsometry.id).closure.toFun).map
      (transportOp (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 1))) LinearIsometry.id).closure.domain.subtype
      = ⊥ := by
  obtain ⟨-, h2, -⟩ := eigenbasis_esa_zero_modes (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 1)))
    (fun _ _ => by simp) LinearIsometry.id esaBasis esaBasis (fun _ => rfl) (fun _ => 1)
    (fun _ => by simp)
  rw [h2, LinearMap.ker_eq_bot.mpr (fun _ _ h => h), Submodule.map_bot]

end CoelestisTest.ParticlePhysics
