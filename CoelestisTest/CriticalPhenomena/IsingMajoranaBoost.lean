import Coelestis.CriticalPhenomena.IsingMajoranaBoost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false
open Fermionic Matrix Coelestis.CriticalPhenomena

-- At width two the shifted matching exchanges the sites. The negative
-- coupling on the closing bond reverses the off-diagonal coefficient.
example (K : ℝ) :
    let V := isingMajoranaLayer (Equiv.swap (0 : Fin 2) 1) (fun j => if j = 0 then -K else K)
    V * majorana (Sum.inl 0) =
      ((Real.cosh (2 * K) : ℂ) • majorana (Sum.inl 0) -
        (Complex.I * (Real.sinh (2 * K) : ℂ)) • majorana (Sum.inr 1)) * V := by
  simpa [mul_neg, Real.cosh_neg, Real.sinh_neg, sub_eq_add_neg] using
    (ising_majorana_layer_action (Equiv.swap (0 : Fin 2) 1)
      (fun j => if j = 0 then -K else K) 0).1

example : isingMajoranaLayer (Equiv.refl (Fin 2)) (fun _ => 0) = 1 := by
  simp [isingMajoranaLayer, isingMajoranaBoost]

example (K : ℝ) (hK : 0 < K) :
    (Complex.I * (Real.sinh (2 * K) : ℂ)) ≠ 0 := by
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sinh_pos_iff.mpr (by positivity)).ne')
