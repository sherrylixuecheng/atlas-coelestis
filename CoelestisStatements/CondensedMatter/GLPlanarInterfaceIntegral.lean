import CoelestisStatements.CondensedMatter.GLPlanarBogomolny
import Mathlib

/-!
# Finite-interval Gibbs energy of a planar Ginzburg–Landau interface (CD-20)

Integrating the pointwise Bogomolny identity produces two nonnegative
square integrals, the coefficient κ⁻²−2 times the gradient integral, and
the explicit endpoint correction. Matched endpoint values of A f² give a
nonnegative Gibbs energy whenever κ⁻²−2 is nonnegative. A first-order
profile with matched endpoint values has exactly the gradient contribution.
This gives the interval energy identity without constructing a profile or
solving the whole-line variational problem.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- The integrated square identity includes the exact endpoint term. -/
theorem glPlanar_integrated_bogomolny (κ l r : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA) :
    let Q := fun x => (dA x - (1 - f x ^ 2) / Real.sqrt 2) ^ 2 +
      (Real.sqrt 2 * df x + A x * f x) ^ 2
    (∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x)) +
      Real.sqrt 2 * (A r * f r ^ 2 - A l * f l ^ 2) =
        (∫ x in l..r, Q x) + ((κ ^ 2)⁻¹ - 2) * (∫ x in l..r, df x ^ 2) := by
  dsimp only
  let correction (x : ℝ) := Real.sqrt 2 * (dA x * f x ^ 2 + 2 * A x * f x * df x)
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hAc : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
  have hCorr : Continuous correction := by
    dsimp [correction]
    fun_prop
  have hDeriv (x : ℝ) : HasDerivAt (fun x => Real.sqrt 2 * (A x * f x ^ 2))
      (correction x) x := by
    refine (((hA x).mul ((hF x).fun_pow 2)).const_mul _).congr_deriv ?_
    dsimp [correction]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hDeriv x) (hCorr.intervalIntegrable (μ := MeasureTheory.volume) l r)
  have hDensity : Continuous (fun x => glPlanarDensity κ (f x) (df x) (A x) (dA x)) := by
    unfold glPlanarDensity
    fun_prop
  have hSq : Continuous (fun x =>
      (dA x - (1 - f x ^ 2) / Real.sqrt 2) ^ 2 + (Real.sqrt 2 * df x + A x * f x) ^ 2) := by
    fun_prop
  have hGrad : Continuous (fun x => ((κ ^ 2)⁻¹ - 2) * df x ^ 2) := by
    fun_prop
  have hInt := congrArg (fun g : ℝ → ℝ => ∫ x in l..r, g x)
    (funext (fun x => glPlanarDensity_bogomolny κ (f x) (df x) (A x) (dA x)))
  change (∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x) + correction x) =
    (∫ x in l..r, ((dA x - (1 - f x ^ 2) / Real.sqrt 2) ^ 2 +
      (Real.sqrt 2 * df x + A x * f x) ^ 2) + ((κ ^ 2)⁻¹ - 2) * df x ^ 2) at hInt
  rw [intervalIntegral.integral_add (hDensity.intervalIntegrable _ _) (hCorr.intervalIntegrable _ _),
    intervalIntegral.integral_add (hSq.intervalIntegrable _ _) (hGrad.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul ((κ ^ 2)⁻¹ - 2) (fun x => df x ^ 2), hFTC] at hInt
  linear_combination hInt

/-- A matched-endpoint first-order profile has no integrated square residual. -/
theorem glPlanar_matched_firstOrder_energy (κ l r : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hBoundary : A r * f r ^ 2 = A l * f l ^ 2)
    (hFirst : ∀ x ∈ Set.uIcc l r, dA x = (1 - f x ^ 2) / Real.sqrt 2 ∧
      Real.sqrt 2 * df x + A x * f x = 0) :
    (∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x)) =
      ((κ ^ 2)⁻¹ - 2) * (∫ x in l..r, df x ^ 2) := by
  have h := glPlanar_integrated_bogomolny κ l r f df A dA hF hA hdf hdA
  dsimp only at h
  have hZero : (∫ x in l..r, ((dA x - (1 - f x ^ 2) / Real.sqrt 2) ^ 2 +
      (Real.sqrt 2 * df x + A x * f x) ^ 2)) = 0 := by
    calc
      _ = ∫ _ in l..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        simp [(hFirst x hx).1, (hFirst x hx).2]
      _ = 0 := by simp
  simpa only [hBoundary, sub_self, mul_zero, add_zero, hZero, zero_add] using h

end Coelestis.CondensedMatter
