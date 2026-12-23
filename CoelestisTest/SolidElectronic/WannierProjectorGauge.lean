import Coelestis.SolidElectronic.WannierProjectorGauge

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- A constant rank-one projector gives the unit Wannier coefficient in the home cell. -/
example :
    wannierStripCoeff
      (fun z => wannierProjectorGauge (fun _ => Matrix.of (fun _ _ : Unit => 1)) () z ()) 0 = 1 := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp [wannierProjectorGauge, wannierStripCoeff, hp]

/-- The same constant projector satisfies the strip hypotheses. -/
example (n : ℤ) :
    ‖wannierStripCoeff
      (fun z => wannierProjectorGauge (fun _ => Matrix.of (fun _ _ : Unit => 1)) () z ()) n‖ ≤
      Real.exp (-1 * |(n : ℝ)|) := by
  let P : ℂ → Matrix Unit Unit ℂ := fun _ => Matrix.of (fun _ _ => 1)
  simpa using wannierProjectorGauge_exponential P () (a := 1) (δ := 1) (M := 1)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => rfl)
    (fun _ _ => differentiableOn_const _) (fun _ _ => by simp [P])
    (fun _ _ _ _ => by simp [P]) () n

private theorem expI_periodic :
    Function.Periodic (fun z : ℂ => Complex.exp (Complex.I * z)) (2 * Real.pi : ℂ) := by
  intro z
  simp only
  rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * (Real.pi : ℂ)),
    Complex.exp_two_pi_mul_I, mul_one]

private theorem expNegI_periodic :
    Function.Periodic (fun z : ℂ => Complex.exp (-Complex.I * z)) (2 * Real.pi : ℂ) := by
  intro z
  simp only
  rw [mul_add, Complex.exp_add]
  have h : -Complex.I * (2 * (Real.pi : ℂ)) = -(2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- A dispersing Hermitian rank-one projector
`P(z) = ½ [[1, e^{−iz}], [e^{iz}, 1]]` (idempotent on the real axis, entire and periodic). Its
`(0, 0)` entry is `½`, and on the strip edges `|Im z| = 1` every entry of column `0` is at most
`e`. The fixed-column gauge has Wannier coefficients bounded by `(e/√½) e^{−|n|}`. -/
example (i : Fin 2) (n : ℤ) :
    ‖wannierStripCoeff (fun z => wannierProjectorGauge
      (fun z => !![1 / 2, Complex.exp (-Complex.I * z) / 2; Complex.exp (Complex.I * z) / 2, 1 / 2])
      0 z i) n‖ ≤ (Real.exp 1 / Real.sqrt (1 / 2)) * Real.exp (-1 * |(n : ℝ)|) :=
  wannierProjectorGauge_exponential _ 0 one_pos (by norm_num) (Real.exp_pos 1).le
    (fun z => by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
      · simpa [neg_mul] using expNegI_periodic z
      · exact expI_periodic z)
    (fun a b => by
      fin_cases a <;> fin_cases b <;> simp <;> fun_prop)
    (fun _ _ => by simp)
    (fun x y a hy => by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      fin_cases a
      · simp; linarith
      · simp [Complex.norm_exp]
        have : Real.exp (-y) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [neg_abs_le y])
        have hpos := Real.exp_pos (-y)
        linarith)
    i n

end Coelestis.SolidElectronic
