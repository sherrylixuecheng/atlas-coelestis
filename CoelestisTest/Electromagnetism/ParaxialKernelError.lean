import Coelestis.Electromagnetism.ParaxialKernelError

open Coelestis.Electromagnetism


example (z : ℝ) (hz : 0 < z) : z + 0 / (2 * z) - Real.sqrt (z ^ 2 + 0) = 0 := by
  simp [Real.sqrt_sq hz.le]

/-- A 3-4-5 geometry: axial distance `4` and squared transverse offset `9`
give the exact distance `5`. -/
private theorem dist_four_nine : Real.sqrt ((4 : ℝ) ^ 2 + 9) = 5 := by
  rw [show (4 : ℝ) ^ 2 + 9 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Known answer: the paraxial distance error at `z = 4`, `s = 9` is exactly `1/8`. -/
example : (4 : ℝ) + 9 / (2 * 4) - Real.sqrt ((4 : ℝ) ^ 2 + 9) = 1 / 8 := by
  rw [dist_four_nine]
  norm_num

/-- Known answer: the diffraction phase at zero is `1`. -/
example : diffractionPhase 0 = 1 := by
  simp [diffractionPhase]

/-- EL-61 applied at a nonzero transverse offset: the distance error lies in
`[0, 81/512]`, and the exact value `1/8` is consistent with it. -/
example : 0 ≤ (4 : ℝ) + 9 / (2 * 4) - Real.sqrt ((4 : ℝ) ^ 2 + 9) ∧
    (4 : ℝ) + 9 / (2 * 4) - Real.sqrt ((4 : ℝ) ^ 2 + 9) ≤ 9 ^ 2 / (8 * 4 ^ 3) :=
  paraxial_distance_error 4 9 (by norm_num) (by norm_num)

/-- EL-61 amplitude bound at the same point: `1 - 4/5 = 1/5 ≤ 9/32`. -/
example : 0 ≤ 1 - (4 : ℝ) / Real.sqrt ((4 : ℝ) ^ 2 + 9) ∧
    1 - (4 : ℝ) / Real.sqrt ((4 : ℝ) ^ 2 + 9) ≤ 9 / (2 * 4 ^ 2) :=
  paraxial_amplitude_error 4 9 (by norm_num) (by norm_num)

/-- EL-61 phase bound at wavenumber `k = 2` and the same geometry. -/
example : ‖diffractionPhase (2 * Real.sqrt ((4 : ℝ) ^ 2 + 9)) -
      diffractionPhase (2 * (4 + 9 / (2 * 4)))‖ ≤ |(2 : ℝ)| * (9 ^ 2 / (8 * 4 ^ 3)) :=
  paraxial_phase_error 2 4 9 (by norm_num) (by norm_num)
