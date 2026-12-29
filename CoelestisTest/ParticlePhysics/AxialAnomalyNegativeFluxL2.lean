import Coelestis.ParticlePhysics.AxialAnomalyNegativeFluxL2

/-! On the unit torus, one negative flux quantum gives an essentially self-adjoint Dirac
operator whose closed kernel has complex dimension one. -/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

noncomputable section

private instance negativeL2_unitPeriods : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev field : ℝ := -(2 * Real.pi)

example :
    (transportOp (l2Dirac field 1 1) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      Module.finrank ℂ ((LinearMap.ker (transportOp (l2Dirac field 1 1)
        UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
        (transportOp (l2Dirac field 1 1)
          UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype) = 1 := by
  have hField : field < 0 := neg_lt_zero.mpr (mul_pos (by norm_num) Real.pi_pos)
  have hFlux : field * 1 * 1 = -(2 * Real.pi * (1 : ℕ)) := by simp [field]
  obtain ⟨hESA, hKernel, hDim, _⟩ := torus_l2_zero_modes_negative_flux hField 1 Nat.zero_lt_one hFlux
  exact ⟨hESA, hKernel.symm ▸ hDim⟩

end

end CoelestisTest.ParticlePhysics
