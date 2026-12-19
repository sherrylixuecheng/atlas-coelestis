import Coelestis.QuantumFieldTheory.WightmanAlgebraicReconstruction
import Mathlib.Algebra.Algebra.Prod

/-! A nonfaithful two-component algebraic state exercises the null quotient. -/

set_option autoImplicit false

open scoped ComplexOrder InnerProductSpace
open PhyslibAlpha.ProbabilisticTheory

namespace Coelestis.QuantumFieldTheory

private noncomputable def firstComponentState : AlgState (ℂ × ℂ) where
  toLinearMap := (AlgHom.fst ℂ ℂ ℂ).toLinearMap
  map_one' := rfl
  map_star' _ := rfl
  nonneg' a := by
    change 0 ≤ star a.1 * a.1
    exact star_mul_self_nonneg _

/-- The second component annihilates the vacuum, and the first component gives
the expected product moment. -/
example :
    ∃ (D : Submodule ℂ firstComponentState.GNS)
      (π : (ℂ × ℂ) →ₐ[ℂ] Module.End ℂ D) (Ω : D),
      π (0, 1) Ω = 0 ∧
      ⟪(Ω : firstComponentState.GNS),
        ((π (2, 7) (π (3, 5) Ω) : D) : firstComponentState.GNS)⟫_ℂ = 6 := by
  obtain ⟨D, π, Ω, _, _, _, hAdj, hMom⟩ :=
    wightman_algebraic_reconstruction firstComponentState
  refine ⟨D, π, Ω, ?_, ?_⟩
  · apply Subtype.ext
    change (((π (0, 1) Ω : D) : firstComponentState.GNS)) = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hStar : star ((0, 1) : ℂ × ℂ) = (0, 1) := by
      change (star (0 : ℂ), star (1 : ℂ)) = (0, 1)
      rw [star_zero, star_one]
    have h := hAdj (0, 1) Ω (π (0, 1) Ω)
    rw [hStar] at h
    rw [← h, ← mul_apply_eq_comp, ← map_mul, hMom]
    change (0 : ℂ) * 0 = 0
    exact mul_zero _
  · rw [← mul_apply_eq_comp, ← map_mul, hMom]
    change (2 : ℂ) * 3 = 6
    norm_num

end Coelestis.QuantumFieldTheory
