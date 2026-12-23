import ContinuumMechanics.Elastostatics.Variational
import Mathlib.Tactic

/-!
# The Lorenz-gauge wave reduction of Maxwell's equations (EL-52)

In flat Cartesian coordinates the field tensor is the antisymmetrized raised
gradient. Its ordinary divergence equals the wave operator of the potential
minus a raised gradient of its divergence. For a Lorenz-gauge potential the
last term vanishes, leaving the inhomogeneous wave equation componentwise.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset
open scoped ContDiff

/-- In Lorenz gauge the divergence of the field tensor is the wave operator on the potential. -/
theorem lorenz_field_divergence_wave {n : ℕ} (η : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (hLorenz : (fun x => ∑ i, pd (A i) i x) = 0) (j : Fin n) (x : Fin n → ℝ) :
    (∑ i, pd (fun y => η i * pd (A j) i y - η j * pd (A i) j y) i x) =
      ∑ i, η i * pd (pd (A j) i) i x := by
  have hDiff (a b : Fin n) : Differentiable ℝ (pd (A a) b) :=
    (contDiff_pd (hA a) b).differentiable one_ne_zero
  have hTerm (i : Fin n) :
      pd (fun y => η i * pd (A j) i y - η j * pd (A i) j y) i x =
        η i * pd (pd (A j) i) i x - η j * pd (pd (A i) i) j x := by
    have hEq := congrFun (pd_pd_comm (hA i) j i) x
    change (fderiv ℝ (fun y => η i * pd (A j) i y - η j * pd (A i) j y) x)
      (Pi.single i 1) = _
    rw [fderiv_fun_sub ((hDiff j i x).const_mul _) ((hDiff i j x).const_mul _),
      fderiv_const_mul (hDiff j i x), fderiv_const_mul (hDiff i j x)]
    change η i * pd (pd (A j) i) i x - η j * pd (pd (A i) j) i x = _
    rw [hEq]
  have hZero : (∑ i, pd (pd (A i) i) j x) = 0 := by
    have h := congrArg (fun f => pd f j x) hLorenz
    rw [pd_sum _ (fun i => hDiff i i)] at h
    simpa [pd] using h
  simp_rw [hTerm]
  rw [sum_sub_distrib, ← mul_sum, hZero, mul_zero, sub_zero]

end Coelestis.Electromagnetism
