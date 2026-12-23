import Coelestis.QuantumFieldTheory.SchwingerPositiveEnergyWeight

/-! The decoupled sweep interchanges the positive-energy component across the crossing. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : schwingerPositiveEnergyWeight 1 0 1 0 = 1 := by
  norm_num [schwingerPositiveEnergyWeight, Complex.normSq_apply]

example : schwingerPositiveEnergyWeight (-1) 0 1 0 = 0 := by
  norm_num [schwingerPositiveEnergyWeight, Complex.normSq_apply]

example : |schwingerPositiveEnergyWeight 1 0 1 0 - Complex.normSq 1| ≤ 2 * |(0 : ℝ)| / 1 :=
  schwinger_positive_energy_weight_error 1 0 (by norm_num) 1 0 (by simp)

/-- Massive known answer: `p = 3`, `M = 4` give `E = 5`; for the spinor `(3/5, 4/5)`
the positive-energy weight is `((8/5)(9/25) + (2/5)(16/25))/2 + (4/5)(12/25) = 4/5`. -/
example : schwingerPositiveEnergyWeight 3 4 ((3 / 5 : ℝ) : ℂ) ((4 / 5 : ℝ) : ℂ) = 4 / 5 := by
  have hE : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [schwingerPositiveEnergyWeight, hE, Complex.normSq_ofReal, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  norm_num

/-- The uniform error bound at the same massive point: `|4/5 - 9/25| ≤ 2·4/3`. -/
example : |schwingerPositiveEnergyWeight 3 4 ((3 / 5 : ℝ) : ℂ) ((4 / 5 : ℝ) : ℂ) -
    Complex.normSq ((3 / 5 : ℝ) : ℂ)| ≤ 2 * |(4 : ℝ)| / 3 :=
  schwinger_positive_energy_weight_error 3 4 (by norm_num) _ _
    (by simp only [Complex.normSq_ofReal]; norm_num)

end Coelestis.QuantumFieldTheory
