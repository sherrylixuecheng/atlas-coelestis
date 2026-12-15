import Coelestis.Inorganic.TanabeSugano

/-! # Known-answer checks for the d² triplet diagram (IC-05) -/

set_option autoImplicit false

namespace Coelestis.Inorganic

/-- In zero field the ³T₁g roots recover the free-ion parent energies. -/
example (B : ℝ) (hB : 0 < B) :
    d2TanabeSuganoLower B 0 = 0 ∧ d2TanabeSuganoUpper B 0 = 15 * B := by
  have h : d2TanabeSuganoGap B 0 = 15 * B := by
    simp [d2TanabeSuganoGap, Real.sqrt_sq (show 0 ≤ 15 * B by positivity)]
  unfold d2TanabeSuganoLower d2TanabeSuganoUpper
  rw [h]
  constructor <;> ring

/-- At B = 3/5 and Dq = 1 the mixed roots are -7 and 10.
The transitions to T₂g, A₂g and upper T₁g have energies 9, 19 and 17. -/
example :
    let B : ℝ := 3 / 5
    let q : ℝ := 1
    0 < B ∧ 0 < q ∧
      2 * q - d2TanabeSuganoLower B q = 9 ∧
      12 * q - d2TanabeSuganoLower B q = 19 ∧
      d2TanabeSuganoUpper B q - d2TanabeSuganoLower B q = 17 := by
  have h : d2TanabeSuganoGap (3 / 5) 1 = 17 := by
    unfold d2TanabeSuganoGap
    rw [show (15 * (3 / 5 : ℝ) + 6 * 1) ^ 2 + 64 * 1 ^ 2 = (17 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [d2TanabeSuganoLower, d2TanabeSuganoUpper, h]

end Coelestis.Inorganic
