import Coelestis.SolidElectronic.QuantumStressPulayFrame
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! An exponential rescaling adds a nonzero trial-space basis velocity to a
fixed trial vector. A nonzero residual in the second ambient direction does
not pair with that velocity. -/

set_option autoImplicit false

noncomputable section

open Filter ContinuousLinearMap InnerProductSpace
open scoped InnerProduct InnerProductSpace Topology

namespace CoelestisTest.SolidElectronic

open Coelestis.SolidElectronic

private abbrev Ambient := WithLp 2 (ℂ × ℂ)

local instance : FiniteDimensional ℂ Ambient :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (ℂ × ℂ)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (ℂ × ℂ)).injective

private def e₁ : Ambient := WithLp.toLp 2 (1, 0)
private def e₂ : Ambient := WithLp.toLp 2 (0, 1)

private def testB : ℂ →L[ℂ] Ambient := toSpanSingleton ℂ e₁
private def testA : Ambient →L[ℂ] Ambient :=
  rankOne ℂ e₂ e₁ + rankOne ℂ e₁ e₂

private def testG (s : ℝ) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp s : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'))

private theorem testG_map (s : ℝ) : (testG s).toContinuousLinearMap = Real.exp s • 1 := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [testG, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_def, Units.val_mk0, smul_apply, one_apply_eq_self]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.exp s) z).symm

example :
    HasDerivAt (fun s : ℝ => testB (testG s ((testG 0).symm 1))) e₁ 0 ∧
      testA (testB 1) = e₂ ∧ e₂ ≠ 0 ∧ 2 * (⟪e₁, e₂⟫_ℂ).re = 0 := by
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have h12 : ⟪e₁, e₂⟫_ℂ = 0 := by
    simp [e₁, e₂, WithLp.prod_inner_apply, RCLike.inner_apply]
  have h21 : ⟪e₂, e₁⟫_ℂ = 0 := by
    simp [e₁, e₂, WithLp.prod_inner_apply, RCLike.inner_apply]
  have hA : testA (testB 1) = e₂ := by
    simp only [testA, testB, toSpanSingleton_apply_one, add_apply, rankOne_apply,
      h11, h21, one_smul, zero_smul, add_zero]
  have hG : HasDerivAt (fun s => (testG s).toContinuousLinearMap) 1 0 := by
    simp_rw [testG_map]
    simpa only [Real.exp_zero, one_smul] using
      ((Real.hasDerivAt_exp 0).smul_const (1 : ℂ →L[ℂ] ℂ))
  have hG0Apply : testG 0 (1 : ℂ) = 1 := by
    change (testG 0).toContinuousLinearMap 1 = 1
    rw [testG_map, Real.exp_zero, one_smul, one_apply_eq_self]
  have hG0 : (testG 0).symm (1 : ℂ) = 1 :=
    (testG 0).injective ((testG 0).apply_symm_apply 1 |>.trans hG0Apply.symm)
  have hEig : ∀ᶠ s : ℝ in 𝓝 0, (testB†) (testA (testB 1)) = (0 : ℂ) • (testB†) (testB 1) := by
    exact Eventually.of_forall fun _ => by
      rw [hA, testB, adjoint_toSpanSingleton, innerSL_apply_apply, h12, zero_smul]
  have h := nm_moving_basis_pulay_change_basis (fun _ => testA) (fun _ => testB)
    testG (fun _ => 0) (fun _ => (1 : ℂ)) 0 0 1 (hasDerivAt_const 0 testB)
    hG continuousAt_const hEig
  dsimp only at h
  have hE₂ : e₂ ≠ 0 := by
    intro he
    have he' := congrArg WithLp.snd he
    norm_num [e₂] at he'
  refine ⟨?_, hA, hE₂, ?_⟩
  · simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, hG0, one_apply_eq_self,
      zero_apply, zero_add, testB, toSpanSingleton_apply_one] using h.2.2.1
  · have hAe₁ : testA e₁ = e₂ := by
      simpa only [testB, toSpanSingleton_apply_one] using hA
    simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, hG0, hG0Apply, one_apply_eq_self,
      zero_apply, zero_add, Complex.ofReal_zero, zero_smul, sub_zero, hAe₁,
      inner_zero_left, Complex.zero_re, mul_zero, testB, toSpanSingleton_apply_one] using h.2.2.2

end CoelestisTest.SolidElectronic
