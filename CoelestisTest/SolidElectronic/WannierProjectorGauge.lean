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

end Coelestis.SolidElectronic
