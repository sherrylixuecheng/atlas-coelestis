import Mathlib

/-!
# CE-10 · Orthogonality and energy identity for Graetz radial modes

For the regular-axis, fixed-temperature-wall boundary conditions, the
radial flux is J = rR' and its derivative is −λ r(1−r²)R. Integrating the
Wronskian gives orthogonality in the correct mixing-cup weight for distinct
separation constants. Integrating RJ gives the energy identity for a single
mode and the Rayleigh quotient when the weighted norm is positive. The
existence and completeness of the radial eigenfunctions remain separate.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ChemicalEngineering

/-- Poiseuille velocity factor times the cylindrical radial Jacobian. -/
def graetzRadialWeight (r : ℝ) : ℝ := r * (1 - r ^ 2)

/-- Distinct separation constants give orthogonality in the Graetz weight. -/
theorem graetz_radial_orthogonality (R S dR dS J K : ℝ → ℝ) («λ» μ : ℝ)
    (hR : Continuous R) (hS : Continuous S)
    (hRd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hSd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt S (dS r) r)
    (hJ : ∀ r ∈ uIcc (0 : ℝ) 1, J r = r * dR r)
    (hK : ∀ r ∈ uIcc (0 : ℝ) 1, K r = r * dS r)
    (hJd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt J (-«λ» * graetzRadialWeight r * R r) r)
    (hKd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt K (-μ * graetzRadialWeight r * S r) r)
    (hJ₀ : J 0 = 0) (hK₀ : K 0 = 0) (hR₁ : R 1 = 0) (hS₁ : S 1 = 0)
    (hDistinct : «λ» ≠ μ) :
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * R r * S r) = 0 := by
  have hDiff (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun x => R x * K x - S x * J x)
        ((«λ» - μ) * (graetzRadialWeight r * R r * S r)) r := by
    apply (((hRd r hr).mul (hKd r hr)).sub ((hSd r hr).mul (hJd r hr))).congr_deriv
    rw [hJ r hr, hK r hr]
    ring
  have hC : Continuous (fun r => («λ» - μ) * (graetzRadialWeight r * R r * S r)) := by
    unfold graetzRadialWeight
    fun_prop
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff (hC.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hInt
  simp only [hR₁, hS₁, hJ₀, hK₀, zero_mul, mul_zero, sub_zero] at hInt
  exact (mul_eq_zero.mp hInt).resolve_left (sub_ne_zero.mpr hDistinct)

/-- The radial energy equals the separation constant times the weighted squared mode. -/
theorem graetz_radial_energy (R dR J : ℝ → ℝ) («λ» : ℝ)
    (hR : Continuous R) (hdR : Continuous dR)
    (hRd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hJ : ∀ r ∈ uIcc (0 : ℝ) 1, J r = r * dR r)
    (hJd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt J (-«λ» * graetzRadialWeight r * R r) r)
    (hJ₀ : J 0 = 0) (hR₁ : R 1 = 0) :
    (∫ r in (0 : ℝ)..1, r * (dR r)^2) =
      «λ» * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (R r)^2) := by
  have hDiff (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun x => R x * J x)
        (r * (dR r)^2 - «λ» * (graetzRadialWeight r * (R r)^2)) r := by
    apply ((hRd r hr).mul (hJd r hr)).congr_deriv
    rw [hJ r hr]
    ring
  have hC1 : Continuous (fun r => r * (dR r)^2) := by fun_prop
  have hC2 : Continuous (fun r => «λ» * (graetzRadialWeight r * (R r)^2)) := by
    unfold graetzRadialWeight
    fun_prop
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff
    ((hC1.sub hC2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hC1.intervalIntegrable _ _) (hC2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hInt
  simp only [hR₁, hJ₀, zero_mul, mul_zero, sub_zero] at hInt
  exact sub_eq_zero.mp hInt

end Coelestis.ChemicalEngineering
