import Coelestis.ExcitedStates.BornHuang
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Tests for ES-04 · Born–Huang expansion

A single electronic channel in a varying phase has a nonzero second-derivative coupling.
With the phase `exp(i R)`, constant nuclear amplitude, clamped energy `2`, and kinetic
prefactor `3`, the projected molecular Hamiltonian at `R = 0` is `5`.
-/

namespace Coelestis.ExcitedStates.Test

open scoped InnerProductSpace
open Module

private noncomputable def phase (R : ℝ) : ℂ := Complex.exp ((R : ℂ) * Complex.I)

private noncomputable def movingBasis (R : ℝ) : OrthonormalBasis Unit ℂ ℂ :=
  ((Basis.singleton Unit ℂ).isUnitSMul (w := fun _ => phase R)
    (fun _ => isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _))).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]
      intro i j
      have : i = j := Subsingleton.elim _ _
      subst j
      simp [Basis.isUnitSMul_apply, inner_self_eq_norm_sq_to_K, phase,
        Complex.norm_exp_ofReal_mul_I])

private theorem movingBasis_apply (R : ℝ) (i : Unit) : movingBasis R i = phase R := by
  simp [movingBasis, Basis.isUnitSMul_apply]

private theorem phase_deriv (R : ℝ) : HasDerivAt phase (phase R * Complex.I) R := by
  unfold phase
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := R)).mul_const Complex.I).cexp

private theorem phase_second : deriv (deriv phase) 0 = -1 := by
  have hFirst : deriv phase = fun x => phase x * Complex.I := funext fun x => (phase_deriv x).deriv
  rw [hFirst, ((phase_deriv 0).mul_const Complex.I).deriv]
  simp [phase, Complex.I_mul_I]

private theorem movingBasis_smooth :
    ∀ (_ : Unit) (i : Unit), ContDiffAt ℝ 2
      (fun t => movingBasis (bornHuangLine (0 : ℝ) 1 t) i) 0 := by
  intro _ i
  simp only [bornHuangLine, zero_add, smul_eq_mul, mul_one, movingBasis_apply, phase]
  change ContDiffAt ℝ 2 (fun t => Complex.exp (Complex.ofRealCLM t * Complex.I)) 0
  fun_prop

/-- The projection theorem applies even though the electronic basis depends on the nucleus. -/
example :
    ⟪movingBasis 0 (), (2 : ℂ) • bornHuangWavefunction movingBasis (fun _ _ => 1) 0 -
      (3 : ℂ) • deriv (deriv (bornHuangWavefunction movingBasis (fun _ _ => 1))) 0⟫_ℂ = 5 := by
  have h := bornHuang_projectedHamiltonian movingBasis (fun _ _ => 1) (0 : ℝ)
    (fun (_ : Unit) => 1) (fun _ => 3) ((2 : ℂ) • LinearMap.id) (fun _ => 2)
    (fun i => by simp) (fun _ _ => contDiffAt_const) movingBasis_smooth ()
  norm_num [bornHuangLine, smul_eq_mul, movingBasis_apply, phase_second,
    show phase 0 = 1 by simp [phase]] at h ⊢
  exact h

end Coelestis.ExcitedStates.Test
