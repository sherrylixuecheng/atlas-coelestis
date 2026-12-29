import Coelestis.QuantumInformation.NielsenPureTreeParent

/-! A product state in unequal local dimensions admits a deterministic finite protocol. -/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AxQM
open scoped TensorProduct

private noncomputable def alice : QSystem := QSystem.ofModel ℂ
private noncomputable def bob : QSystem := QSystem.ofModel (EuclideanSpace ℂ (Fin 2))

private noncomputable def joint : PureState (alice ⊗ bob) :=
  let a : PureState alice := ⟨(1 : ℂ), by change ‖(1 : ℂ)‖ = 1; exact norm_one⟩
  let b : PureState bob := ⟨EuclideanSpace.single 1 1, by
    change ‖EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ = 1
    simp⟩
  a.tmul b

example : ∃ protocol : LOCCTree (Fin (Module.finrank ℂ bob.space))
    (Fin (Module.finrank ℂ alice.space)),
    protocol.allLeavesOnRay (nielsenTreeCoefficients joint) (nielsenTreeCoefficients joint) :=
  (nielsen_finite_adaptive_pure_iff joint joint).mp (_root_.Majorize.refl _)

end Coelestis.QuantumInformation
