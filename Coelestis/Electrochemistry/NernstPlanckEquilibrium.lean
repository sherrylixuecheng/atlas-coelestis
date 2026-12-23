import ComparatorChallenges.NernstPlanckEquilibrium
import Mathlib.Analysis.Calculus.MeanValue

/-!
# EC-32 · Single-species zero-flux Nernst–Planck equilibrium (upstream EC-06 challenge)

On a cell of positive length, assume the potential is differentiable and the
concentration satisfies the reduced single-species zero-flux ODE. The model
takes the mobility factor to be positive and allows zero or signed charge.
Multiplication by the exponential integrating factor makes the derivative
vanish throughout the cell, so the endpoint concentration fixes the profile.
The result concerns the flux of the tracked species in a prescribed potential.
-/

namespace Coelestis.Electrochemistry

open Set ComparatorChallenges.NernstPlanckEquilibrium

/-- The imported zero-flux proposition follows from the integrating-factor identity. -/
theorem nernst_planck_zero_flux_equilibrium : ZeroFluxEquilibrium := by
  intro L κ z c φ φ' model hφ hc x hx
  let f := fun y => c y * Real.exp (κ * z * (φ y - φ 0))
  have hf (y : ℝ) (hy : y ∈ Icc 0 L) : HasDerivAt f 0 y := by
    have hExp := (((hφ y).sub_const (φ 0)).const_mul (κ * z)).exp
    convert (hc y hy).mul hExp using 1; ring
  have hfconst := constant_of_has_deriv_right_zero
    (f := f) (a := 0) (b := L)
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hf y (mem_Icc_of_Ico hy)).hasDerivWithinAt) x hx
  have hProfile : c x * Real.exp (κ * z * (φ x - φ 0)) = c 0 := by
    simpa [f] using hfconst
  rw [Real.exp_neg, ← hProfile]
  exact (mul_inv_cancel_right₀ (Real.exp_pos _).ne' _).symm

end Coelestis.Electrochemistry
