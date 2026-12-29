import Coelestis.SolidElectronic.QuantumStressPulayNormalBound
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Two complex levels and a unit reference volume give stress 2, a nonzero
normal velocity, and a strictly larger bound from the unprojected velocity. -/

set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace Topology

namespace CoelestisTest.SolidElectronic

open Coelestis.SolidElectronic

private abbrev Pair := WithLp 2 (ℂ × ℂ)

local instance : FiniteDimensional ℂ Pair :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (ℂ × ℂ)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (ℂ × ℂ)).injective

private noncomputable def first : Pair := WithLp.toLp 2 (1, 0)
private noncomputable def second : Pair := WithLp.toLp 2 (0, 1)

example :
    ∃ (A : Pair →L[ℂ] Pair) (B : NMStrain → ℂ →L[ℂ] Pair) (Ev : NMStrain → ℝ)
      (DB : NMStrain →L[ℝ] ℂ →L[ℂ] Pair),
      IsSelfAdjoint A ∧ HasFDerivAt B DB 0 ∧
      B 0 1 = first ∧ (B 0).rangeᗮ.starProjection (DB nmIdentityStrain 1) = second ∧
      nmStress 1 Ev nmIdentityStrain = 2 ∧ 1 < ‖DB nmIdentityStrain 1‖ := by
  obtain ⟨A, B, Ev, DB, hA, hB, _, hState, hRes, _, hNormal, hStress, _, hStrict⟩ :=
    nm_pulay_normal_bound_attained first second
      (by simp [first]) (by simp [second])
      (by simp [first, second, WithLp.prod_inner_apply, RCLike.inner_apply]) 1 zero_lt_one
  have hNormSecond : ‖second‖ = 1 := by simp [second]
  have hValue : nmStress 1 Ev nmIdentityStrain = 2 := by simpa using hStress
  refine ⟨A, B, Ev, DB, hA, hB, hState, hNormal, hValue, ?_⟩
  rw [hRes, hNormSecond, hValue, mul_one, div_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hStrict
  linarith

end CoelestisTest.SolidElectronic
