import Coelestis.QuantumFieldTheory.HaagWickRecursion

/-! # QF-08 · One oscillator gives a nonzero Wick kernel and fourth moment -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MvPolynomial

private noncomputable def oscAnnihilation : Unit → Module.End ℂ (MvPolynomial Unit ℂ) :=
  fun _ => (pderiv ()).toLinearMap

private noncomputable def oscField : Unit → Module.End ℂ (MvPolynomial Unit ℂ) :=
  fun u => oscAnnihilation u + LinearMap.mulLeft ℂ (X ())

private noncomputable def oscVacuum : MvPolynomial Unit ℂ →ₗ[ℂ] ℂ where
  toFun := constantCoeff
  map_add' := map_add constantCoeff
  map_smul' := constantCoeff_smul

private theorem osc_right (u : Unit) : oscAnnihilation u 1 = 0 :=
  pderiv_one

private theorem osc_left (u : Unit) (x : MvPolynomial Unit ℂ) :
    oscVacuum (oscField u x) = oscVacuum (oscAnnihilation u x) := by
  change constantCoeff (oscAnnihilation u x + X () * x) =
    constantCoeff (oscAnnihilation u x)
  simp

private theorem osc_comm (u v : Unit) (x : MvPolynomial Unit ℂ) :
    oscAnnihilation u (oscField v x) = oscField v (oscAnnihilation u x) + (1 : ℂ) • x := by
  simp only [oscField, oscAnnihilation, LinearMap.add_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe]
  simp only [map_add, pderiv_mul, pderiv_X_self, one_mul, one_smul]
  abel

/-- The ordered two-point function of the oscillator vacuum is one. -/
private theorem osc_two_point :
    oscVacuum (haagFieldWord (fun g x => oscField g x) 1 [(), ()]) = 1 :=
  haag_wick_two_point oscField oscAnnihilation 1 oscVacuum (fun _ _ => 1)
    (map_one constantCoeff) osc_right osc_left osc_comm () ()

/-- Each of the three pairings contributes one to the four-point moment. -/
example : oscVacuum (haagFieldWord (fun g x => oscField g x) 1 [(), (), (), ()]) = 3 := by
  rw [haag_wick_recursion oscField oscAnnihilation 1 oscVacuum (fun _ _ => 1)
    osc_right osc_left osc_comm]
  norm_num [haagWickContract, osc_two_point]

end Coelestis.QuantumFieldTheory
