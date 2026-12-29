import Mathlib

/-!
# CE-10 · Graetz SturmOrthogonality

Shared definitions and their proofs for the radial Graetz problem on the unit interval.
These are extracted from the original Graetz modules so both sides use the same
proofs in the operator, Hilbert basis and inlet-vector constructions.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ChemicalEngineering

def graetzRadialWeight (r : ℝ) : ℝ := r * (1 - r ^ 2)

theorem graetzRadialWeight_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ graetzRadialWeight r := by
  exact mul_nonneg hr.1 (sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2))

theorem graetzRadialWeight_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    graetzRadialWeight r ≤ r :=
  mul_le_of_le_one_right hr.1 (sub_le_self _ (sq_nonneg r))

theorem graetzSqrtWeight_le_one {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (graetzRadialWeight r) ≤ 1 :=
  Real.sqrt_le_one.mpr ((graetzRadialWeight_le hr).trans hr.2)

theorem graetz_radial_orthogonality_shared (R S dR dS J K : ℝ → ℝ) («λ» μ : ℝ)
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

end Coelestis.ChemicalEngineering
