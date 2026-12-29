import CoelestisStatements.QuantumInformation.NielsenAdaptiveMajorization
import CoelestisStatements.QuantumInformation.NielsenPureOneWay

/-!
# Nielsen's theorem for finite adaptive pure-state protocols · QI-16

The two fixed local spaces are arbitrary finite-dimensional complex systems.
In standard orthonormal coordinates, put Bob's index on the rows and Alice's
on the columns, so that the tree's right Gram represents the transpose of
Alice's marginal. The entire tree produces the target ray if and only if
Alice's source marginal spectrum is majorized by the target marginal spectrum.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AxQM Matrix
open scoped TensorProduct

/-- Joint-state coefficient matrix with Bob's basis on the rows and Alice's on the columns. -/
noncomputable def nielsenTreeCoefficients {S T : QSystem} (ψ : PureState (S ⊗ T)) :
    Matrix (Fin (Module.finrank ℂ T.space)) (Fin (Module.finrank ℂ S.space)) ℂ :=
  (LinearMap.toMatrix (stdOrthonormalBasis ℂ T.space).toBasis
    (stdOrthonormalBasis ℂ S.space).toBasis
    (TensorProduct.matricize (stdOrthonormalBasis ℂ T.space) ψ.vec).toLinearMap)ᵀ

/-- The exact finite adaptive pure-state LOCC criterion on the same source and target states. -/
theorem nielsen_finite_adaptive_pure_iff {S T : QSystem} (ψ φ : PureState (S ⊗ T)) :
    ψ.toState.reducedLeft.Majorize φ.toState.reducedLeft ↔
      ∃ protocol : LOCCTree (Fin (Module.finrank ℂ T.space)) (Fin (Module.finrank ℂ S.space)),
        protocol.allLeavesOnRay (nielsenTreeCoefficients ψ) (nielsenTreeCoefficients φ) := by
  sorry

end Coelestis.QuantumInformation
