import Coelestis.AMOPhysics.WeisskopfWignerFiniteBathAssembly
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # AM-07 · Two oppositely detuned modes with nonzero coupling -/

set_option autoImplicit false

open Complex

namespace Coelestis.AMOPhysics

private def detuning : Fin 2 → ℝ := ![1, -1]

private def coupling : Fin 2 → ℂ := fun _ => 1

/-- Both bath frequencies contribute. At delay π the kernel equals −2.
The actual atomic amplitude starts at one with zero first derivative
and second derivative −2. -/
example :
    weisskopfWignerFiniteBathKernel detuning coupling Real.pi = -2 ∧
    weisskopfWignerFiniteBathState detuning coupling 0 none = 1 ∧
    deriv (fun t => weisskopfWignerFiniteBathState detuning coupling t none) 0 = 0 ∧
    HasDerivAt (deriv (fun t => weisskopfWignerFiniteBathState detuning coupling t none)) (-2) 0 := by
  have hPositivePhase : Complex.exp (-(I * (Real.pi : ℂ))) = -1 := by
    rw [mul_comm I, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hNegativePhase : Complex.exp (I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm I, Complex.exp_pi_mul_I]
  refine ⟨?_, ?_⟩
  · norm_num [weisskopfWignerFiniteBathKernel, detuning, coupling, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_succ, hPositivePhase, hNegativePhase]
  · have h := weisskopfWigner_finite_bath_initial_curvature detuning coupling
    dsimp only at h
    norm_num [coupling, Fin.sum_univ_two] at h
    exact h

end Coelestis.AMOPhysics
