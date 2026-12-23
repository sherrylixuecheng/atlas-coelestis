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

private lemma gap_example : d2TanabeSuganoGap (3 / 5) 1 = 17 := by
  unfold d2TanabeSuganoGap
  rw [show (15 * (3 / 5 : ℝ) + 6 * 1) ^ 2 + 64 * 1 ^ 2 = (17 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- IC-05.1 at `B = 3/5`, `Dq = 1`: the secular roots of the `T₁g` block are `−7` and `10`. -/
example : (d2TanabeSuganoT1g (3 / 5) 1 - (-7 : ℝ) • 1).det = 0 ∧
    (d2TanabeSuganoT1g (3 / 5) 1 - (10 : ℝ) • 1).det = 0 := by
  constructor
  · exact (d2_tanabe_sugano_t1g_spectrum _ _ _).mpr
      (Or.inl (by norm_num [d2TanabeSuganoLower, gap_example]))
  · exact (d2_tanabe_sugano_t1g_spectrum _ _ _).mpr
      (Or.inr (by norm_num [d2TanabeSuganoUpper, gap_example]))

/-- IC-05.1 rejects a non-root: `E = 0` is not an eigenvalue at `B = 3/5`, `Dq = 1`. -/
example : (d2TanabeSuganoT1g (3 / 5) 1 - (0 : ℝ) • 1).det ≠ 0 := by
  rw [Ne, d2_tanabe_sugano_t1g_spectrum]
  norm_num [d2TanabeSuganoLower, d2TanabeSuganoUpper, gap_example]

/-- IC-05.2 at `B = 3/5`, `Dq = 1`: `−7 < −6`, `9 < 10`, `−7 < 2`, `2 < 12`. -/
example : d2TanabeSuganoLower (3 / 5) 1 < -6 * 1 ∧ 15 * (3 / 5) < d2TanabeSuganoUpper (3 / 5) 1 ∧
    d2TanabeSuganoLower (3 / 5) 1 < 2 * 1 ∧ (2 : ℝ) * 1 < 12 * 1 :=
  d2_tanabe_sugano_triplet_order _ _ (by norm_num) (by norm_num)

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
