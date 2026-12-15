import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Finite-matrix Magnus expansion: exact commuting solution and quadratic coefficient (QD-17)

For pairwise commuting continuous complex matrix generators on the real line, the
exponential of the integrated generator is the unique solution with initial value
one. The derivative follows by translating the commuting exponential to zero.
For arbitrary continuous generators, the second Dyson coefficient minus half the
square of the first is the second Magnus coefficient. The product rule and the
fundamental theorem of calculus split that square into the two time orderings.
The general noncommuting convergence bound of QD-11 requires further analysis.
-/

namespace Coelestis.QuantumDynamics

open scoped Matrix.Norms.Operator
open MeasureTheory NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear Magnus coefficient, also the first Dyson coefficient. -/
noncomputable def magnusFirst (A : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ∫ s in 0..t, A s

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_magnusFirst {A : ℝ → Matrix ι ι ℂ} (hA : Continuous A) (t : ℝ) :
    HasDerivAt (magnusFirst A) (A t) t :=
  intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable _ _)
    hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt

private theorem commute_magnusFirst_left {A : ℝ → Matrix ι ι ℂ} (hA : Continuous A)
    (B : Matrix ι ι ℂ) (hB : ∀ s, Commute B (A s)) (t : ℝ) :
    Commute B (magnusFirst A t) := by
  let L := ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) B
  let R := (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip B
  change L (magnusFirst A t) = R (magnusFirst A t)
  unfold magnusFirst
  rw [← L.intervalIntegral_comp_comm (hA.intervalIntegrable _ _),
      ← R.intervalIntegral_comp_comm (hA.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun s _ => (hB s).eq

/-- For pairwise commuting generators, the exponential of the first Magnus
coefficient solves the linear ODE globally, without a bound on integrated norm. -/
theorem magnusFirst_solves_of_commute (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A)
    (hComm : ∀ s t, Commute (A s) (A t)) :
    exp (magnusFirst A 0) = 1 ∧
      ∀ t, HasDerivAt (fun s => exp (magnusFirst A s))
        (A t * exp (magnusFirst A t)) t := by
  refine ⟨by simp [magnusFirst], fun t => ?_⟩
  have hCommPrimitive (s : ℝ) : Commute (magnusFirst A s) (magnusFirst A t) :=
    commute_magnusFirst_left hA _ (fun u => (commute_magnusFirst_left hA _ (hComm u) s).symm) t
  have hShift := (hasDerivAt_magnusFirst hA t).sub_const (magnusFirst A t)
  have hExp :
      HasFDerivAt exp (1 : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ)
        (magnusFirst A t - magnusFirst A t) := by
    rw [sub_self]
    exact hasFDerivAt_exp_zero
  have hProduct := (hExp.comp_hasDerivAt t hShift).mul_const (exp (magnusFirst A t))
  have heq (s : ℝ) :
      exp (magnusFirst A s - magnusFirst A t) * exp (magnusFirst A t) =
        exp (magnusFirst A s) := by
    simpa only [sub_add_cancel] using
      (Matrix.exp_add_of_commute _ _ ((hCommPrimitive s).sub_left (Commute.refl _))).symm
  exact (hProduct.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (heq s).symm)).congr_deriv rfl

/-- Any solution of the commuting matrix initial-value problem is the exponential
of the integrated generator. -/
theorem magnusFirst_unique_of_commute (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A)
    (hComm : ∀ s t, Commute (A s) (A t)) (U : ℝ → Matrix ι ι ℂ) (hU₀ : U 0 = 1)
    (hU : ∀ t, HasDerivAt U (A t * U t) t) :
    U = fun t => exp (magnusFirst A t) := by
  have hNeg (t : ℝ) : magnusFirst (-A) t = -magnusFirst A t :=
    intervalIntegral.integral_neg
  let V : ℝ → Matrix ι ι ℂ := fun t => exp (-magnusFirst A t)
  have hV : ∀ t, HasDerivAt V (-A t * V t) t := by
    simpa only [hNeg, Pi.neg_apply, V] using
      (magnusFirst_solves_of_commute _ hA.neg (fun s t => (hComm s t).neg_left.neg_right)).2
  have hProduct (t : ℝ) : HasDerivAt (fun s => V s * U s) 0 t := by
    have hC : Commute (A t) (V t) := (commute_magnusFirst_left hA _ (hComm t) t).neg_right.exp_right
    apply ((hV t).mul (hU t)).congr_deriv
    rw [← mul_assoc, ← hC.eq, neg_mul, neg_mul, neg_add_cancel]
  have hAtZero : V 0 * U 0 = 1 := by simp [V, magnusFirst, hU₀]
  funext t
  have hAtT : V t * U t = 1 :=
    (is_const_of_deriv_eq_zero (fun s => (hProduct s).differentiableAt)
      (fun s => (hProduct s).deriv) t 0).trans hAtZero
  have hInv : exp (magnusFirst A t) * V t = 1 := by
    dsimp [V]
    simpa only [add_neg_cancel, exp_zero] using
      (Matrix.exp_add_of_commute _ _ (Commute.refl (magnusFirst A t)).neg_right).symm
  calc
    U t = (exp (magnusFirst A t) * V t) * U t := by rw [hInv, one_mul]
    _ = exp (magnusFirst A t) := by rw [mul_assoc, hAtT, mul_one]

/-- The quadratic Magnus coefficient is the second time-ordered Dyson coefficient
minus half the square of the first, for general continuous matrix generators. -/
theorem magnusSecond_eq_dysonSecond_sub (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (t : ℝ) :
    (1 / 2 : ℝ) • (∫ s in 0..t, A s * magnusFirst A s - magnusFirst A s * A s) =
      (∫ s in 0..t, A s * magnusFirst A s) - (1 / 2 : ℝ) • (magnusFirst A t ^ 2) := by
  have hFirst : Continuous (magnusFirst A) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_magnusFirst hA s).continuousAt
  have hLeft : Continuous (fun s => A s * magnusFirst A s) := hA.mul hFirst
  have hRight : Continuous (fun s => magnusFirst A s * A s) := hFirst.mul hA
  have hSquare :
      (∫ s in 0..t, A s * magnusFirst A s + magnusFirst A s * A s) =
        magnusFirst A t ^ 2 := by
    have hD (s : ℝ) : HasDerivAt (fun u => magnusFirst A u * magnusFirst A u)
        (A s * magnusFirst A s + magnusFirst A s * A s) s :=
      (hasDerivAt_magnusFirst hA s).mul (hasDerivAt_magnusFirst hA s)
    simpa [pow_two, magnusFirst] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
        ((hLeft.add hRight).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_add (hLeft.intervalIntegrable 0 t)
    (hRight.intervalIntegrable 0 t)] at hSquare
  rw [intervalIntegral.integral_sub (hLeft.intervalIntegrable 0 t)
    (hRight.intervalIntegrable 0 t), ← hSquare]
  module

end Coelestis.QuantumDynamics
