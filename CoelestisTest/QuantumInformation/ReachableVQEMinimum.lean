import FQChem.StatePrep.VariationalOptimization.VQE
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! QI-77.1 on two levels, with and without a parameter that reaches the ground state. -/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.ReachableVQETest

open FQChem.RayleighRitz FQChem.VariationalMethods
open scoped ComplexInnerProductSpace

private abbrev State := EuclideanSpace ℂ (Fin 2)

private noncomputable def basis (i : Fin 2) : State := EuclideanSpace.single i 1

/-- The Hamiltonian `diag(0,1)`. -/
private noncomputable def H : State →L[ℂ] State :=
  (EuclideanSpace.proj 1).smulRight (basis 1)

private theorem hNorm (i : Fin 2) : ‖basis i‖ = 1 := by
  simp [basis]

private theorem hApply (x : State) : H x = x 1 • basis 1 := rfl

private theorem hExpectation (x : State) : H.reApplyInnerSelf x = ‖x 1‖ ^ 2 := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hApply, inner_smul_left,
    basis, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [Complex.conj_mul', ← Complex.ofReal_pow]
  rfl

private theorem hGround : groundEnergy H = 0 := by
  have hne : basis 0 ≠ 0 := by
    intro h
    simpa [h] using hNorm 0
  apply le_antisymm
  · simpa [ContinuousLinearMap.rayleighQuotient, hExpectation, basis] using groundEnergy_le H hne
  · have : Nonempty {x : State // x ≠ 0} := ⟨⟨basis 0, hne⟩⟩
    apply le_ciInf
    intro x
    rw [ContinuousLinearMap.rayleighQuotient, hExpectation]
    positivity

private noncomputable def reachableAnsatz (flip : Bool) : State ≃ₗᵢ[ℂ] State :=
  if flip then LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
  else LinearIsometryEquiv.refl ℂ State

/-- Adding the swap parameter maps the reference state to the ground state. -/
example : IsLeast (Set.range fun θ => H.reApplyInnerSelf (reachableAnsatz θ (basis 1))) 0 := by
  rw [← hGround]
  apply reachableVQEMinimum H reachableAnsatz (basis 1) (hNorm 1)
  refine ⟨true, ?_⟩
  have hSwap : reachableAnsatz true (basis 1) = basis 0 := by
    simp [reachableAnsatz, basis]
  rw [hSwap, hGround]
  simp [hApply, basis]

/-- The identity-only ansatz has minimum 1 and never reaches the ground eigenspace. -/
example :
    let U : Unit → State ≃ₗᵢ[ℂ] State := fun _ => LinearIsometryEquiv.refl ℂ State
    IsLeast (Set.range fun θ => H.reApplyInnerSelf (U θ (basis 1))) 1 ∧
    ¬ ∃ θ, H (U θ (basis 1)) = (groundEnergy H : ℂ) • U θ (basis 1) := by
  have hOne : H.reApplyInnerSelf (basis 1) = 1 := by simp [hExpectation, basis]
  refine ⟨⟨⟨(), hOne⟩, ?_⟩, ?_⟩
  · rintro _ ⟨θ, rfl⟩
    exact hOne.ge
  · rintro ⟨θ, h⟩
    simp [hGround, hApply, basis] at h

end Coelestis.QuantumInformation.ReachableVQETest
