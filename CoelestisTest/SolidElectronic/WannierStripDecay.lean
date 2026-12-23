import Coelestis.SolidElectronic.WannierStripDecay

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- The constant unit orbital supplies a nonzero periodic holomorphic gauge. -/
example (n : ℤ) :
    ‖wannierStripCoeff (fun _ => 1) n‖ ≤ 1 * Real.exp (-1 * |(n : ℝ)|) :=
  norm_wannierStripCoeff_le (fun _ => 1) (by norm_num) (fun _ => rfl)
    (differentiableOn_const 1) (fun _ _ _ => by simp) n

/-- The zero-cell coefficient of the constant unit orbital is one. -/
example : wannierStripCoeff (fun _ => 1) 0 = 1 := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp [wannierStripCoeff, hp]

/-- A dispersing (momentum-dependent) gauge: `u(z) = e^{iz}` is entire and `2π`-periodic, and on
the edges `|Im z| = 1` of the strip it has modulus `e^{−Im z} ≤ e`. The theorem gives
`|w_n| ≤ e · e^{−|n|}` for every cell. -/
example (n : ℤ) :
    ‖wannierStripCoeff (fun z => Complex.exp (Complex.I * z)) n‖ ≤
      Real.exp 1 * Real.exp (-1 * |(n : ℝ)|) :=
  norm_wannierStripCoeff_le _ one_pos
    (fun z => by
      show Complex.exp (Complex.I * (z + 2 * Real.pi)) = Complex.exp (Complex.I * z)
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * (Real.pi : ℂ)),
        Complex.exp_two_pi_mul_I, mul_one])
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul Complex.I)).differentiableOn)
    (fun x y hy => by
      show ‖Complex.exp (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤ Real.exp 1
      rw [Complex.norm_exp]
      have hre : (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)).re = -y := by simp
      rw [hre]
      exact Real.exp_le_exp.2 (by linarith [neg_abs_le y]))
    n

end Coelestis.SolidElectronic
