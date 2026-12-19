import PhyslibAlpha.CondensedMatter.Bloch.PointSymmetry
import Mathlib.Analysis.Matrix.Hermitian
import QM.Finite.Kramers
import Mathlib.Tactic

/-!
# Time-reversal multiplicity at reciprocal Bloch characters (BS-21)

Time reversal sends a Bloch fiber to the reciprocal momentum. A
conjugate-linear intertwiner with square −1 transports eigenvectors
to the reciprocal fiber and forces even-dimensional eigenspaces at a
fixed character. The conjugate-linear covariance is a hypothesis on the
Bloch matrix family rather than a crystal-specific derivation.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open CondensedMatter.Bloch CondensedMatter.Crystal

/-- Reciprocal Bloch eigenspaces are paired; a fixed fiber has even multiplicity in class T² = −1. -/
theorem bloch_time_reversal_fixed_character {G F : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Fintype F] [DecidableEq F]
    (b : BrillouinZone G → Matrix F F ℂ)
    (χ : BrillouinZone G)
    (T : EuclideanSpace ℂ F →ₗ⋆[ℂ] EuclideanSpace ℂ F)
    (hsq : ∀ x, T (T x) = -x) (hHerm : (b χ).IsHermitian)
    (hTR : ∀ x, Matrix.toEuclideanLin (b χ⁻¹) (T x) = T (Matrix.toEuclideanLin (b χ) x))
    (μ : ℂ) :
    (∀ x ∈ Module.End.eigenspace (Matrix.toEuclideanLin (b χ)) μ,
      T x ∈ Module.End.eigenspace (Matrix.toEuclideanLin (b χ⁻¹)) (star μ)) ∧
    (χ⁻¹ = χ → Even (Module.finrank ℂ (Module.End.eigenspace (Matrix.toEuclideanLin (b χ)) μ))) := by
  constructor
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hTR, hx, map_smulₛₗ]
    rfl
  · intro hFixed
    rw [hFixed] at hTR
    exact QM.Finite.kramers_even_finrank _ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm)
      T hsq hTR μ

end Coelestis.SolidElectronic
