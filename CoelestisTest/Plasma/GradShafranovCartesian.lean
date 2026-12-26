import Coelestis.Plasma.GradShafranovCartesian

/-!
# Tests for PL-29 · Grad–Shafranov equation from the Cartesian axisymmetric field

* Known answer: the cylindrical radius of `(3, 4, 0)` is `5`.
* Known answer: for the flux `ψ(R, Z) = Z` and `F(ψ) = ψ`, the `x`-component of the curl at
  `(1, 0, 0)` is `F′ (−ψ_Z x₀ / R²) = −1`.
* Non-vacuity: `ψ(R, Z) = Z`, constant `F = 1`, constant pressure and `μ = 1` satisfy every
  hypothesis of `gradShafranov_cartesian_iff` at `(1, 0, 0)` (regular since `ψ_Z = 1`); the
  Grad–Shafranov equation holds there, so the theorem returns the Cartesian force balance.
-/

set_option autoImplicit false

namespace CoelestisTest.Plasma.GradShafranovCartesian

open Coelestis.Plasma

example : cylRadius ![3, 4, 0] = 5 := by
  rw [cylRadius, show ((![3, 4, 0] : Fin 3 → ℝ) 0 ^ 2 + (![3, 4, 0] : Fin 3 → ℝ) 1 ^ 2) = 5 ^ 2 by
    norm_num]
  exact Real.sqrt_sq (by norm_num)

lemma fluxDerivR_snd : fluxDerivR (fun q : ℝ × ℝ => q.2) = fun _ => 0 := by
  funext q
  simp [fluxDerivR, fderiv_snd]

lemma fluxDerivZ_snd : fluxDerivZ (fun q : ℝ × ℝ => q.2) = fun _ => 1 := by
  funext q
  simp [fluxDerivZ, fderiv_snd]

lemma cylRadius_e0 : cylRadius ![1, 0, 0] = 1 := by simp [cylRadius]

/-- Known answer: the curl of the field of `ψ = Z`, `F(ψ) = ψ` at `(1, 0, 0)`. -/
example : partialCurl3 (axisymField (fun q : ℝ × ℝ => q.2) id) ![1, 0, 0] 0 = -1 := by
  rw [(partialCurl3_axisymField (fun q : ℝ × ℝ => q.2) id (fun _ => 1) ![1, 0, 0] contDiff_snd
    (fun s => hasDerivAt_id s) (by rw [cylRadius_e0]; exact one_pos)).1]
  simp [fluxDerivR_snd, fluxDerivZ_snd, cylRadius_e0, gradShafranovOperator]

/-- Non-vacuity: the Grad–Shafranov equation holds for `ψ = Z`, `F = 1`, constant pressure, so
the theorem gives the Cartesian force balance at `(1, 0, 0)`. -/
example : ∀ i, crossProduct ((1 : ℝ)⁻¹ • partialCurl3 (axisymField (fun q : ℝ × ℝ => q.2)
    (fun _ => 1)) ![1, 0, 0]) (axisymField (fun q : ℝ × ℝ => q.2) (fun _ => 1) ![1, 0, 0]) i =
      partialDeriv3 (fun y => (fun _ : ℝ => (0 : ℝ)) ((fun q : ℝ × ℝ => q.2) (cylRadius y, y 2)))
        ![1, 0, 0] i :=
  (gradShafranov_cartesian_iff (fun q : ℝ × ℝ => q.2) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) 1 ![1, 0, 0] contDiff_snd (fun s => hasDerivAt_const s 1)
    (fun s => hasDerivAt_const s 0) one_pos (by rw [cylRadius_e0]; exact one_pos)
    (Or.inr (by simp [fluxDerivZ_snd]))).2
    (by simp [fluxDerivR_snd, fluxDerivZ_snd, gradShafranovOperator])

end CoelestisTest.Plasma.GradShafranovCartesian
