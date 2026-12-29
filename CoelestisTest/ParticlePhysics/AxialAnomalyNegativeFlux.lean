import Coelestis.ParticlePhysics.AxialAnomalyNegativeFlux

/-! At one negative flux quantum on the unit torus, the smooth kernel has a
nonzero spinor of chirality `-1`. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

noncomputable section

private abbrev field : ℝ := -(2 * Real.pi)

private theorem exists_negative_mode_of_finrank_one {V : Type*} [AddCommGroup V]
    [Module ℂ V] {D Γ : Module.End ℂ V} [FiniteDimensional ℂ (LinearMap.ker D)]
    (hDim : Module.finrank ℂ (LinearMap.ker D) = 1)
    (hChiral : ∀ ψ ∈ LinearMap.ker D, Γ ψ = -ψ) :
    ∃ ψ : V, ψ ≠ 0 ∧ D ψ = 0 ∧ Γ ψ = -ψ := by
  have hDimPos : 0 < Module.finrank ℂ (LinearMap.ker D) := hDim.symm ▸ Nat.zero_lt_one
  obtain ⟨ψ, hψ⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hDimPos
  exact ⟨ψ.1, fun hZero => hψ (Subtype.ext hZero), LinearMap.mem_ker.mp ψ.2, hChiral ψ.1 ψ.2⟩

example :
    ∃ ψ : TorusSpinor field 1 1,
      ψ ≠ 0 ∧ smoothDirac field 1 1 ψ = 0 ∧ smoothChirality field 1 1 ψ = -ψ := by
  have hField : field < 0 := neg_lt_zero.mpr (mul_pos (by norm_num) Real.pi_pos)
  have hFlux : field * 1 * 1 = -(2 * Real.pi * (1 : ℕ)) := by simp [field]
  obtain ⟨hFin, hDim, hChiral⟩ :=
    smoothDirac_negative_flux_ker_finrank hField zero_lt_one 1 Nat.zero_lt_one hFlux
  have : FiniteDimensional ℂ (LinearMap.ker (smoothDirac field 1 1)) := hFin
  exact exists_negative_mode_of_finrank_one hDim hChiral

end

end Coelestis.ParticlePhysics
