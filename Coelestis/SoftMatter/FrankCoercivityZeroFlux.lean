import Coelestis.SoftMatter.FrankFrameBoundary
import Mathlib.Tactic

/-!
# PS-15 · Frank coercivity with zero net saddle-splay flux

For a unit director with tangent Cartesian derivative, the squared twist
is the square of the projection of the curl onto the director.
If the integral of the saddle-splay density vanishes, a common lower bound
on the three elastic constants gives the same lower bound on bulk energy
in terms of the integrated Frobenius square of the director gradient.
The integral theorem takes the zero-flux identity as an input. Periodic
box cancellation is available separately in FrankPeriodicBox.
-/

set_option autoImplicit false

open Matrix MeasureTheory

namespace Coelestis.SoftMatter

/-- Identify squared twist directly in the Cartesian frame. -/
theorem frank_twist_sq_cartesian (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hUnit : n ⬝ᵥ n = 1) (hTan : n ᵥ* A = 0) :
    frankTwistSq n A =
      (n 0 * (A 2 1 - A 1 2) + n 1 * (A 0 2 - A 2 0) +
        n 2 * (A 1 0 - A 0 1)) ^ 2 := by
  let c₀ := A 2 1 - A 1 2
  let c₁ := A 0 2 - A 2 0
  let c₂ := A 1 0 - A 0 1
  have hUnit' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, pow_two, add_assoc] using hUnit
  have hCol (i : Fin 3) : n 0 * A 0 i + n 1 * A 1 i + n 2 * A 2 i = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hTan i
  have hRow (i : Fin 3) : (A *ᵥ n) i = A i 0 * n 0 + A i 1 * n 1 + A i 2 * n 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
  have hB₀ : (A *ᵥ n) 0 = n 2 * c₁ - n 1 * c₂ := by
    rw [hRow]
    dsimp [c₁, c₂]
    linear_combination hCol 0
  have hB₁ : (A *ᵥ n) 1 = n 0 * c₂ - n 2 * c₀ := by
    rw [hRow]
    dsimp [c₂, c₀]
    linear_combination hCol 1
  have hB₂ : (A *ᵥ n) 2 = n 1 * c₀ - n 0 * c₁ := by
    rw [hRow]
    dsimp [c₀, c₁]
    linear_combination hCol 2
  have hBend : frankBendSq n A =
      (n 2 * c₁ - n 1 * c₂) ^ 2 + (n 0 * c₂ - n 2 * c₀) ^ 2 +
        (n 1 * c₀ - n 0 * c₁) ^ 2 := by
    simp [frankBendSq, dotProduct, Fin.sum_univ_three, hB₀, hB₁, hB₂, pow_two, add_assoc]
  have hCurl : (Aᵀ * A).trace - (A * A).trace = c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, c₀, c₁, c₂] <;> ring
  change frankTwistSq n A = (n 0 * c₀ + n 1 * c₁ + n 2 * c₂) ^ 2
  rw [frankTwistSq, hCurl, hBend]
  linear_combination -(c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) * hUnit'

/-- Positive lower bounds on all three moduli yield a gradient energy bound at zero net flux. -/
theorem frank_bulk_coercivity_zero_flux {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (n : X → Fin 3 → ℝ) (A : X → Matrix (Fin 3) (Fin 3) ℝ)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1) (hTan : ∀ x, n x ᵥ* A x = 0)
    (K₁ K₂ K₃ k : ℝ) (h₁ : k ≤ K₁) (h₂ : k ≤ K₂) (h₃ : k ≤ K₃)
    (hGradInt : Integrable (fun x => ((A x)ᵀ * A x).trace) μ)
    (hSaddleInt : Integrable (fun x => frankSaddleDensity (A x)) μ)
    (hZero : (∫ x, frankSaddleDensity (A x) ∂μ) = 0)
    (hBulkInt : Integrable (fun x => K₁ * (A x).trace ^ 2 +
      K₂ * frankTwistSq (n x) (A x) + K₃ * frankBendSq (n x) (A x)) μ) :
    k * (∫ x, ((A x)ᵀ * A x).trace ∂μ) ≤
      ∫ x, K₁ * (A x).trace ^ 2 + K₂ * frankTwistSq (n x) (A x) +
        K₃ * frankBendSq (n x) (A x) ∂μ := by
  have hPoint (x : X) :
      k * ((A x)ᵀ * A x).trace ≤
        (K₁ * (A x).trace ^ 2 + K₂ * frankTwistSq (n x) (A x) +
          K₃ * frankBendSq (n x) (A x)) - k * frankSaddleDensity (A x) := by
    have hTwist : 0 ≤ frankTwistSq (n x) (A x) := by
      rw [frank_twist_sq_cartesian (n x) (A x) (hUnit x) (hTan x)]
      exact sq_nonneg _
    have hBend : 0 ≤ frankBendSq (n x) (A x) := by
      unfold frankBendSq dotProduct
      exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hSplayBound := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (A x).trace)
    have hTwistBound := mul_le_mul_of_nonneg_right h₂ hTwist
    have hBendBound := mul_le_mul_of_nonneg_right h₃ hBend
    have hIdentity : ((A x)ᵀ * A x).trace =
        (A x).trace ^ 2 + frankTwistSq (n x) (A x) + frankBendSq (n x) (A x) -
          frankSaddleDensity (A x) := by
      unfold frankTwistSq frankSaddleDensity
      ring
    rw [hIdentity]
    linarith only [hSplayBound, hTwistBound, hBendBound]
  have h := integral_mono (hGradInt.const_mul k) (hBulkInt.sub (hSaddleInt.const_mul k)) hPoint
  simpa only [integral_sub' hBulkInt (hSaddleInt.const_mul k), integral_const_mul,
    hZero, mul_zero, sub_zero] using h

end Coelestis.SoftMatter
