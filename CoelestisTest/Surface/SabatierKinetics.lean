import Coelestis.Surface.SabatierKinetics

/-! # Steady two-step kinetic checks
Two unequal rate constants give a nontrivial occupancy; equal scaled slopes and
waiting coefficients put the unique optimum at zero. -/
namespace CoelestisTest.Surface

open Coelestis.Surface

example : ∃! θ : ℝ, 0 < θ ∧ θ < 1 ∧ 2 * (1 - θ) = 3 * θ :=
  (sabatier_steady_turnover (kA := 2) (kB := 3) (by norm_num) (by norm_num)).1

example : (3 : ℝ) * (2 / 5) = 1 / (1 / 2 + 1 / 3) :=
  ((sabatier_steady_turnover (kA := 2) (kB := 3) (by norm_num) (by norm_num)).2
    (2 / 5) (by norm_num)).2

example : (1 : ℝ) / (Real.exp 1 + Real.exp (-1)) < 1 / 2 := by
  have h := sabatier_kinetic_optimum (a := 1) (b := 1) (A := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  norm_num at h ⊢
  exact h

end CoelestisTest.Surface
