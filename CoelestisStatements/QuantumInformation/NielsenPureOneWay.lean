import AxQM.Postulates.Composite
import AxQM.Postulates.API.StateMajorization
import ToMathlib.Analysis.InnerProductSpace.RankOneSum

/-!
# Nielsen's criterion on bipartite pure states for one-way LOCC · QI-16

The local systems are arbitrary finite-dimensional complex systems, and the
pure states are normalized. Work in the existing orthonormal-basis
matricization of the tensor product. Alice's Kraus operator acts on the left;
Bob's local unitary acts on the right through its transpose in the chosen
basis. Every branch equals the target vector times the square root of the
branch probability. The one-way criterion follows by identifying the Alice
marginals and using rectangular unitary freedom of the factors.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AxQM ContinuousLinearMap
open scoped TensorProduct

/-- Spectral majorization characterizes exact one-way conversion of joint pure
states by an Alice measurement and conditional Bob unitaries. `W` stores Bob's
unitaries in transposed coordinates. -/
theorem nielsen_pure_one_way_iff {S T : QSystem} (ψ φ : PureState (S ⊗ T)) :
    let b := stdOrthonormalBasis ℂ T.space
    (ψ.toState.reducedLeft.Majorize φ.toState.reducedLeft) ↔
      ∃ (ι : Type) (_ : Fintype ι) (m : Measurement ι S) (p : ι → ℝ)
        (W : ι → (T.space →L[ℂ] T.space)),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
          (∀ j, W j ∈ unitary (T.space →L[ℂ] T.space)) ∧
            ∀ j, ((m.op j).comp (TensorProduct.matricize b ψ.vec)).comp (W j) =
              (Real.sqrt (p j) : ℂ) • TensorProduct.matricize b φ.vec := by
  sorry

end Coelestis.QuantumInformation
