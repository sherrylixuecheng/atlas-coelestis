import Mathlib
import CoelestisStatements.QuantumFieldTheory.UnruhAcceleratedTwoPointStrip

/-!
# QF-24 · Subtraction of the accelerated vacuum double pole

The even part of the inverse-interval kernel remaining after subtraction
of the universal inverse-square pole is holomorphic through coincident
rapidity. An odd exponential difference provides an analytic factor with
unit value at the origin. Two divided differences then remove the pole.
Pairing the inverse-square term with test functions is a separate step.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The singular part is exactly (1/z^2) and has no simple pole. -/
theorem unruh_rapidity_holomorphic_remainder :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → unruhRapidityKernel z = 1 / z ^ 2 + R z := by
  let F (z : ℂ) := Complex.exp (z / 2) - Complex.exp (-(z / 2))
  let g := dslope F 0
  have hF : AnalyticAt ℂ F 0 := by
    dsimp [F]
    fun_prop
  have hD : HasDerivAt F 1 0 := by
    have hd := (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
    exact (hd.cexp.fun_sub hd.neg.cexp).congr_deriv (by norm_num [id])
  have hg : AnalyticAt ℂ g 0 := hF.dslope 0
  have hg0 : g 0 = 1 := (dslope_same F 0).trans hD.deriv
  have hFactor (z : ℂ) : z * g z = F z := by
    simpa [g, smul_eq_mul, show F 0 = 0 by simp [F]] using sub_smul_dslope F 0 z
  have hEven (z : ℂ) : g (-z) = g z := by
    by_cases hz : z = 0
    · simp [hz]
    have hNeg : F (-z) = -F z := by simp [F, neg_div, neg_sub]
    apply mul_left_cancel₀ (neg_ne_zero.mpr hz)
    rw [hFactor, hNeg, neg_mul, hFactor]
  let f (z : ℂ) := (g z)⁻¹ ^ 2
  have hf : AnalyticAt ℂ f 0 := (hg.inv (by rw [hg0]; exact one_ne_zero)).pow 2
  have hf0 : f 0 = 1 := by simp [f, hg0]
  have hfDeriv : deriv f 0 = 0 := by
    have h := hf.differentiableAt.hasDerivAt
    have hNeg := h.comp_of_eq 0 (hasDerivAt_id (0 : ℂ)).neg (by simp)
    have he : f ∘ (-(id : ℂ → ℂ)) = f := funext fun z => by
      change (g (-z))⁻¹ ^ 2 = (g z)⁻¹ ^ 2
      rw [hEven]
    rw [he] at hNeg
    have hh := h.unique hNeg
    simp only [one_mul, mul_neg, mul_one] at hh
    linear_combination hh / 2
  let R := dslope (dslope f 0) 0
  refine ⟨R, (hf.dslope 0).dslope 0, ?_⟩
  filter_upwards [hg.continuousAt.eventually_ne (by rw [hg0]; exact one_ne_zero)] with z hgz hz
  have hF2 : F z * Complex.exp (z / 2) = Complex.exp z - 1 := by
    dsimp [F]
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    rw [show z / 2 + z / 2 = z by ring, neg_add_cancel, Complex.exp_zero]
  have hExp := Complex.exp_ne_zero (z / 2)
  have hExp2 : Complex.exp (z / 2) ^ 2 = Complex.exp z := by
    rw [pow_two, ← Complex.exp_add, show z / 2 + z / 2 = z by ring]
  have hRem : z ^ 2 * R z = f z - 1 := by
    have h₁ : z * dslope f 0 z = f z - 1 := by
      simpa [hf0, smul_eq_mul] using sub_smul_dslope f 0 z
    have h₂ : z * R z = dslope f 0 z := by
      simpa [R, hfDeriv, smul_eq_mul] using sub_smul_dslope (dslope f 0) 0 z
    rw [pow_two, mul_assoc, h₂, h₁]
  have hKernel : unruhRapidityKernel z = f z / z ^ 2 := by
    unfold unruhRapidityKernel
    rw [← hF2, ← hFactor, ← hExp2]
    dsimp [f]
    field_simp [hz, hgz, hExp] <;> ring
  rw [hKernel]
  apply (div_eq_iff (pow_ne_zero _ hz)).2
  calc
    f z = 1 + z ^ 2 * R z := by rw [hRem]; ring
    _ = (1 / z ^ 2 + R z) * z ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hz), mul_comm (R z)]

end Coelestis.QuantumFieldTheory
