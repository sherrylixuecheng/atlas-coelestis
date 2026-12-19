import Coelestis.QuantumFieldTheory.ElitzurSource

/-! Witnesses and known answers. -/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

example : finiteGaugeExpectation (fun _ : Bool => 1)
    (fun x => if x then (1 : ℝ) else -1) = 0 := by
  simp [finiteGaugeExpectation, Fintype.sum_bool]

example (δ : ℝ) (hd : 0 ≤ δ) :
    |finiteGaugeExpectation (fun _ : Unit => Real.exp 0) (fun _ => 0)| ≤ (Real.exp δ - 1) * 1 := by
  simpa [finiteGaugeExpectation] using sub_nonneg.mpr (Real.one_le_exp hd)

end Coelestis.QuantumFieldTheory
