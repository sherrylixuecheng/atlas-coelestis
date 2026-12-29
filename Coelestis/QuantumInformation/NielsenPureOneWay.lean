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

private theorem marginal_eq_factor {S T : QSystem} (ψ : PureState (S ⊗ T)) :
    let P := TensorProduct.matricize (stdOrthonormalBasis ℂ T.space) ψ.vec
    ψ.toState.reducedLeft.op = P.comp (adjoint P) := by
  dsimp only
  rw [State.reducedLeft_op, PureState.toState_op, LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
  exact TensorProduct.partialTraceRight_rankOne_self _ _

private theorem scaled_factor {S T : QSystem} (A : T.space →L[ℂ] S.space)
    {p : ℝ} (hp : 0 ≤ p) :
    ((Real.sqrt p : ℂ) • A).comp (adjoint ((Real.sqrt p : ℂ) • A)) =
      (p : ℂ) • A.comp (adjoint A) := by
  have hSquare : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]
  rw [map_smulₛₗ, Complex.conj_ofReal, smul_comp, comp_smul, smul_smul, hSquare]

private theorem factor_after_left {S T : QSystem} (M : S.space →L[ℂ] S.space)
    (A : T.space →L[ℂ] S.space) :
    (M.comp A).comp (adjoint (M.comp A)) = M.comp ((A.comp (adjoint A)).comp (adjoint M)) := by
  simp only [adjoint_comp, comp_assoc]

private theorem factor_after_right {S T : QSystem} (A : T.space →L[ℂ] S.space)
    {U : T.space →L[ℂ] T.space} (hU : U ∈ unitary (T.space →L[ℂ] T.space)) :
    (A.comp U).comp (adjoint (A.comp U)) = A.comp (adjoint A) := by
  have hCancel : U.comp (adjoint U) = 1 := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint] using
      Unitary.mul_star_self_of_mem hU
  rw [adjoint_comp, comp_assoc, ← comp_assoc U, hCancel, one_def, id_comp]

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
  intro b
  let P := TensorProduct.matricize b ψ.vec
  let Q := TensorProduct.matricize b φ.vec
  have hP : ψ.toState.reducedLeft.op = P.comp (adjoint P) := marginal_eq_factor ψ
  have hQ : φ.toState.reducedLeft.op = Q.comp (adjoint Q) := marginal_eq_factor φ
  constructor
  · intro h
    obtain ⟨ι, hι, m, p, hp, hsum, hBranch⟩ := State.LOCCConvertible_of_majorize h
    let := hι
    have hLift (j : ι) : ∃ U ∈ unitary (T.space →L[ℂ] T.space),
        ((m.op j).comp P).comp U = (Real.sqrt (p j) : ℂ) • Q := by
      have hGram : ((m.op j).comp P).comp (adjoint ((m.op j).comp P)) =
          ((Real.sqrt (p j) : ℂ) • Q).comp (adjoint ((Real.sqrt (p j) : ℂ) • Q)) := by
        rw [factor_after_left, scaled_factor Q (hp j), ← hP, ← hQ]
        exact hBranch j
      obtain ⟨U, hU, hFactor⟩ := exists_unitary_comp_of_comp_adjoint_eq hGram.symm
      exact ⟨U, hU, hFactor.symm⟩
    choose W hW hEq using hLift
    exact ⟨ι, hι, m, p, W, hp, hsum, hW, hEq⟩
  · rintro ⟨ι, hι, m, p, W, hp, hsum, hW, hEq⟩
    let := hι
    apply State.LOCCConvertible.majorize
    refine ⟨ι, hι, m, p, hp, hsum, fun j => ?_⟩
    have hGram := congrArg (fun A : T.space →L[ℂ] S.space => A.comp (adjoint A)) (hEq j)
    change (((m.op j).comp P).comp (W j)).comp (adjoint (((m.op j).comp P).comp (W j))) =
      ((Real.sqrt (p j) : ℂ) • Q).comp (adjoint ((Real.sqrt (p j) : ℂ) • Q)) at hGram
    rw [factor_after_right _ (hW j), factor_after_left, scaled_factor Q (hp j), ← hP, ← hQ] at hGram
    exact hGram

end Coelestis.QuantumInformation
