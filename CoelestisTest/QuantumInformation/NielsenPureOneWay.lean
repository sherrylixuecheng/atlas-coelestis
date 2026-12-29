import Coelestis.QuantumInformation.NielsenPureOneWay

/-! Check a coherent pure-state conversion where Bob actually rotates his local state. -/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AxQM
open scoped TensorProduct

private noncomputable def alice : QSystem := QSystem.ofModel ℂ
private noncomputable def bob : QSystem := QSystem.ofModel (EuclideanSpace ℂ (Fin 2))

private noncomputable def leftState : PureState alice :=
  ⟨(1 : ℂ), by
    change ‖(1 : ℂ)‖ = 1
    exact norm_one⟩

private noncomputable def rightState (i : Fin 2) : PureState bob :=
  ⟨EuclideanSpace.single i 1, by change ‖EuclideanSpace.single i (1 : ℂ)‖ = 1; simp⟩

private theorem sameAliceMarginal : (leftState.tmul (rightState 0)).toState.reducedLeft =
    (leftState.tmul (rightState 1)).toState.reducedLeft := by
  have hInner (i : Fin 2) : inner ℂ (rightState i).vec (rightState i).vec = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (rightState i).normalized]
    norm_num
  have hMarginal (i : Fin 2) : (leftState.tmul (rightState i)).toState.reducedLeft =
      leftState.toState := by
    apply State.ext
    rw [State.reducedLeft_op, PureState.toState_op, PureState.toState_op,
      LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
    change LinearMap.partialTraceRight (stdOrthonormalBasis ℂ bob.space)
      (InnerProductSpace.rankOne ℂ (leftState.vec ⊗ₜ[ℂ] (rightState i).vec)
        (leftState.vec ⊗ₜ[ℂ] (rightState i).vec)).toLinearMap =
      (InnerProductSpace.rankOne ℂ leftState.vec leftState.vec).toLinearMap
    rw [LinearMap.partialTraceRight_rankOne_tmul, hInner i, one_smul]
  rw [hMarginal 0, hMarginal 1]

example :
    let ψ := leftState.tmul (rightState 0)
    let φ := leftState.tmul (rightState 1)
    let b := stdOrthonormalBasis ℂ bob.space
    ∃ A : alice.space →L[ℂ] alice.space, ∃ W ∈ unitary (bob.space →L[ℂ] bob.space),
      ∃ p : ℝ, 0 < p ∧ (A.comp (TensorProduct.matricize b ψ.vec)).comp W =
        (Real.sqrt p : ℂ) • TensorProduct.matricize b φ.vec := by
  intro ψ φ b
  have hMaj : ψ.toState.reducedLeft.Majorize φ.toState.reducedLeft := by
    change (leftState.tmul (rightState 0)).toState.reducedLeft.Majorize
      (leftState.tmul (rightState 1)).toState.reducedLeft
    rw [sameAliceMarginal]
    exact _root_.Majorize.refl _
  obtain ⟨ι, hι, m, p, W, hp, hSum, hW, hBranch⟩ := (nielsen_pure_one_way_iff ψ φ).mp hMaj
  let := hι
  have hPos : ∃ j, 0 < p j := by
    by_contra h
    push Not at h
    have hz (j : ι) : p j = 0 := le_antisymm (h j) (hp j)
    simp [hz] at hSum
  obtain ⟨j, hj⟩ := hPos
  exact ⟨m.op j, W j, hW j, p j, hj, hBranch j⟩

end Coelestis.QuantumInformation
