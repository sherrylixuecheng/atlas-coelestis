import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EC-23 · Concentration-cell EMF from zero current

For a binary 1:1 electrolyte use log activity as the coordinate u and q = RT/F.
Assume both ion activity gradients share that coordinate. The local zero-current
condition balances the cation contribution k₊(q + φ′) against the anion
contribution k₋(q − φ′), with positive total conductivity. Cation-reversible
electrodes contribute q times the endpoint difference in u. Solving the local
balance and integrating gives the terminal voltage for any interval-integrable
anion transference fraction. Multicomponent junctions and independent ion
activity gradients are outside this model.
-/

namespace Coelestis.Electrochemistry

open Set MeasureTheory

/-- Concentration-cell EMF in terms of the anion fraction of conductivity. -/
theorem transference_emf_of_zero_current (q u₁ u₂ : ℝ) (κp κm φ dφ : ℝ → ℝ)
    (hκ : ∀ u ∈ uIcc u₁ u₂, 0 < κp u + κm u)
    (hφ : ∀ u ∈ uIcc u₁ u₂, HasDerivAt φ (dφ u) u)
    (hCurrent : ∀ u ∈ uIcc u₁ u₂, κp u * (q + dφ u) = κm u * (q - dφ u))
    (hInt : IntervalIntegrable (fun u => κm u / (κp u + κm u)) volume u₁ u₂) :
    (φ u₂ - φ u₁) + q * (u₂ - u₁) =
      2 * q * ∫ u in u₁..u₂, κm u / (κp u + κm u) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => φ u + q * u)
    (f' := fun u => (2 * q) * (κm u / (κp u + κm u))) (fun u hu => by
      have hLocal : dφ u + q = (2 * q) * (κm u / (κp u + κm u)) := by
        field_simp [(hκ u hu).ne']
        linear_combination hCurrent u hu
      simpa only [id_eq, mul_one, hLocal] using (hφ u hu).fun_add ((hasDerivAt_id u).const_mul q)) (hInt.const_mul (2 * q))
  rw [intervalIntegral.integral_const_mul] at h
  linarith

end Coelestis.Electrochemistry
