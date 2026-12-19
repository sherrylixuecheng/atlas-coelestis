import Coelestis.QuantumInformation.UhlmannOverlap

/-! QI-10 · The canonical marginal and unit overlap at identical states. -/
set_option autoImplicit false
open AxQM ContinuousLinearMap
open scoped InnerProductSpace
namespace Coelestis.QuantumInformation

variable {S : QSystem}

example (ρ : AxQM.State S) :
    (cfc Real.sqrt ρ.op) ∘L (cfc Real.sqrt ρ.op).adjoint = ρ.op :=
  cfc_sqrt_comp_adjoint_eq_self_of_nonneg ρ.isDensity.nonneg

example (ρ : AxQM.State S) :
    ∃ P Q : S.space →L[ℂ] S.space, P ∘L P.adjoint = ρ.op ∧ Q ∘L Q.adjoint = ρ.op ∧
      ‖Q.hsPairing P‖ = 1 := by
  simpa only [ρ.fidelity_self] using uhlmann_overlap_attained ρ ρ

end Coelestis.QuantumInformation
