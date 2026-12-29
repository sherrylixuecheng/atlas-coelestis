import Coelestis.SolidElectronic.QuantumStressPulayOverlap

/-! A scalar pencil with a constant Hamiltonian and a moving overlap has a nonzero
energy derivative entirely from the overlap term. -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped InnerProductSpace Topology

namespace Coelestis.SolidElectronic

private def testH : ℝ → (ℂ →L[ℂ] ℂ) := fun _ => (2 : ℂ) • 1
private def testS (t : ℝ) : ℂ →L[ℂ] ℂ := 1 + t • 1
private def testEv (t : ℝ) : ℝ := 2 / (1 + t)

example : HasDerivAt testEv (-2) 0 := by
  have hS : HasDerivAt testS 1 0 := by
    change HasDerivAt (fun t : ℝ => (1 : ℂ →L[ℂ] ℂ) + t • 1) 1 0
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ →L[ℂ] ℂ)).const_add 1
  have hEq : ∀ᶠ s : ℝ in 𝓝 0, testH s 1 = (testEv s : ℂ) • testS s 1 := by
    have h := (continuous_const.add continuous_id :
      Continuous (fun t : ℝ => 1 + t)).continuousAt (x := 0)
    have hlim₀ : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 (1 + 0)) := h.tendsto
    have hlim : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
      simpa only [add_zero] using hlim₀
    filter_upwards [hlim.eventually_ne (show (1 : ℝ) ≠ 0 by norm_num)] with x hx
    simp only [testH, testS, testEv, smul_apply, add_apply,
      one_apply_eq_self, smul_eq_mul, mul_one, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_one]
    have hcx : (1 : ℂ) + (x : ℂ) ≠ 0 := by exact_mod_cast hx
    field_simp [hcx]
  have hNorm : ⟪(1 : ℂ), testS 0 1⟫_ℂ = 1 := by norm_num [testS, RCLike.inner_apply]
  have hHsym : (testH 0 : ℂ →ₗ[ℂ] ℂ).IsSymmetric := by
    intro x y
    change ⟪testH 0 x, y⟫_ℂ = ⟪x, testH 0 y⟫_ℂ
    simp only [testH, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right]
    exact congrArg (· * ⟪x, y⟫_ℂ) (Complex.conj_ofNat 2)
  have hSsym : (testS 0 : ℂ →ₗ[ℂ] ℂ).IsSymmetric := by
    intro x y
    change ⟪testS 0 x, y⟫_ℂ = ⟪x, testS 0 y⟫_ℂ
    simp [testS]
  have hD := nm_generalized_hellmann_feynman testH testS testEv (fun _ => (1 : ℂ))
    0 0 1 (hasDerivAt_const 0 _) hS continuousAt_const hHsym hSsym hNorm hEq
  simpa [testEv, RCLike.inner_apply] using hD

end Coelestis.SolidElectronic
