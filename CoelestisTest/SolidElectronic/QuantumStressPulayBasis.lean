import Coelestis.SolidElectronic.QuantumStressPulayBasis
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A rank-one moving trial space for a constant two-level Hamiltonian has
a nonzero Pulay derivative even though its ambient Hamiltonian is constant. -/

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

private theorem inner11 : ⟪e₁, e₁⟫_ℂ = 1 := by
  simp [e₁]

private theorem inner12 : ⟪e₁, e₂⟫_ℂ = 0 := by
  simp [e₁, e₂, WithLp.prod_inner_apply, RCLike.inner_apply]

private theorem inner21 : ⟪e₂, e₁⟫_ℂ = 0 := by
  simp [e₁, e₂, WithLp.prod_inner_apply, RCLike.inner_apply]

private theorem inner22 : ⟪e₂, e₂⟫_ℂ = 1 := by
  simp [e₂]

private noncomputable def testA : Ambient →L[ℂ] Ambient :=
  rankOne ℂ e₂ e₁ + rankOne ℂ e₁ e₂

private noncomputable def testB (s : ℝ) : ℂ →L[ℂ] Ambient :=
  toSpanSingleton ℂ e₁ + s • toSpanSingleton ℂ e₂

private def testEnergy (s : ℝ) : ℝ := 2 * s / (1 + s ^ 2)

example : HasDerivAt testEnergy 2 0 := by
  have hB : HasDerivAt testB (toSpanSingleton ℂ e₂) 0 := by
    change HasDerivAt (fun s : ℝ => toSpanSingleton ℂ e₁ + s • toSpanSingleton ℂ e₂)
      (toSpanSingleton ℂ e₂) 0
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (toSpanSingleton ℂ e₂)).const_add
        (toSpanSingleton ℂ e₁))
  have hSym : IsSelfAdjoint testA := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [testA, map_add, adjoint_rankOne, add_comm]
  have hBasis (s : ℝ) : testB s 1 = e₁ + (s : ℂ) • e₂ := by
    simp only [testB, add_apply, smul_apply, toSpanSingleton_apply_one]
    exact congrArg (e₁ + ·) (RCLike.real_smul_eq_coe_smul (K := ℂ) s e₂)
  have hA₁ : testA e₁ = e₂ := by
    simp only [testA, add_apply, rankOne_apply, inner11, inner21, one_smul, zero_smul, add_zero]
  have hA₂ : testA e₂ = e₁ := by
    simp only [testA, add_apply, rankOne_apply, inner12, inner22, one_smul, zero_smul, zero_add]
  have hAction (s : ℝ) : testA (testB s 1) = e₂ + (s : ℂ) • e₁ := by
    rw [hBasis, map_add, map_smul, hA₁, hA₂]
  have hAdj (s : ℝ) (v : Ambient) : ((testB s)†) v = ⟪testB s 1, v⟫_ℂ := by
    simpa [RCLike.inner_apply] using adjoint_inner_right (testB s) (1 : ℂ) v
  have hEig : ∀ᶠ s : ℝ in 𝓝 0,
      ((testB s)†) (testA (testB s 1)) = (testEnergy s : ℂ) • ((testB s)†) (testB s 1) := by
    exact Eventually.of_forall fun s => by
      rw [hAdj, hAdj, hAction, hBasis]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, inner11, inner12, inner21, inner22, mul_zero, mul_one,
        zero_add, add_zero, smul_eq_mul, testEnergy, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      have hPos : (0 : ℝ) < 1 + s ^ 2 := by positivity
      have hNZ : (1 : ℂ) + (s : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hPos.ne'
      field_simp [hNZ] <;> ring
  have hB₀ : testB 0 1 = e₁ := by simp only [hBasis, Complex.ofReal_zero, zero_smul, add_zero]
  have hNorm : ⟪testB 0 1, testB 0 1⟫_ℂ = 1 := by rw [hB₀, inner11]
  have hD := nm_moving_basis_pulay_deriv (fun _ => testA) testB testEnergy (fun _ => (1 : ℂ))
    0 0 (toSpanSingleton ℂ e₂) (hasDerivAt_const 0 _) hB continuousAt_const hSym hNorm hEig
  have hE₀ : testEnergy 0 = 0 := by norm_num [testEnergy]
  simpa only [hB₀, hA₁, hE₀, Complex.ofReal_zero, zero_smul, sub_zero, zero_apply,
    inner_zero_right, Complex.zero_re, zero_add, toSpanSingleton_apply_one, inner22,
    Complex.one_re, mul_one] using hD

end CoelestisTest.SolidElectronic
