import Coelestis.GeneralRelativity.ReissnerNordstrom

/-!
# Tests for GR-21 · Reissner–Nordström

* **Lapse known answers.** `f(4) = 9/16` for `M = Q = 1`; for `M = 5`, `Q = 3` the horizons are
  `r = 9` and `r = 1` (`r_± = M ± √(M² − Q²)`); for `Q = M` the lapse is `(1 − M/r)²` (extremal).
* **Non-vacuity.** The point `(t, r, θ, φ) = (0, 4, π/2, 0)` lies in the chart region for
  `M = Q = 1`; a horizon point does not.
* **Normalization of the Maxwell tensor.** Directly from the definitions,
  `T_tt = f · E²/8π` with `E = Q/r²` (where `f > 0`, a static observer measures
  Gaussian energy density `E²/8π`), and at the test point `G_θθ = 8π T_θθ = Q²/r² = 1/16`.
* **Zero charge.** With `Q = 0` the field and its stress tensor vanish and the theorem gives
  `G_{μν} = 0`, the Schwarzschild vacuum.
-/

open GRLab Matrix Real

noncomputable section

namespace Coelestis.GeneralRelativity.Test.ReissnerNordstrom

open Coelestis.GeneralRelativity

private theorem lapse_known : rnLapse 1 1 4 = 9 / 16 := by norm_num [rnLapse]

private theorem lapse_horizons : rnLapse 5 3 9 = 0 ∧ rnLapse 5 3 1 = 0 := by
  constructor <;> norm_num [rnLapse]

private theorem lapse_extremal (M : ℝ) {r : ℝ} (hr : r ≠ 0) : rnLapse M M r = (1 - M / r) ^ 2 := by
  unfold rnLapse; field_simp; ring

/-- Test point `(t, r, θ, φ) = (0, 4, π/2, 0)`. -/
private def testPoint : Fin 4 → ℝ := ![0, 4, π / 2, 0]

private theorem testPoint_mem : testPoint ∈ rnRegion 1 1 := by
  refine ⟨by norm_num [testPoint], ?_, ?_, ?_⟩
  · simp only [testPoint]; norm_num [rnLapse]
  · simp [testPoint, pi_pos]
  · simp [testPoint]; linarith [pi_pos]

private theorem horizon_not_mem : ![0, 2, π / 2, 0] ∉ rnRegion 1 0 := by
  rintro ⟨-, hf, -⟩
  apply hf; norm_num [rnLapse]

/-- `T_tt = f E²/8π` with `E = Q/r²`, computed from the definitions. -/
private theorem stress_tt {M Q : ℝ} {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) :
    emStressEnergy (rnMetric M Q) (emFieldStrength (rnPotential Q)) y 0 0 =
      rnLapse M Q (y 1) * (Q / y 1 ^ 2) ^ 2 / (8 * π) := by
  obtain ⟨hr, hf, hs⟩ := rnRegion_facts hy
  have hpi : π ≠ 0 := pi_ne_zero
  unfold emStressEnergy
  simp only [rn_raise hr hf hs]
  unfold rnMetric
  rw [ssMetric_inv hf hr hs]
  simp only [rn_fieldStrength Q hr, Fin.sum_univ_four, Matrix.diagonal_apply]
  simp [ssMetric_apply, rnUp]
  field_simp
  ring

/-- Known answer at the test point: `G_θθ = Q²/r² = 1/16`. -/
private theorem einstein_testPoint : einstein (rnMetric 1 1) testPoint 2 2 = 1 / 16 := by
  rw [rn_einstein 1 1 testPoint_mem]
  obtain ⟨hr, hf, hs⟩ := rnRegion_facts testPoint_mem
  have hpi : π ≠ 0 := pi_ne_zero
  unfold emStressEnergy
  simp only [rn_raise hr hf hs]
  unfold rnMetric
  rw [ssMetric_inv hf hr hs]
  simp only [rn_fieldStrength 1 hr, Fin.sum_univ_four, Matrix.diagonal_apply]
  simp [ssMetric_apply, rnUp, testPoint]
  field_simp
  ring

/-- With `Q = 0` the Einstein tensor vanishes: Schwarzschild is a vacuum solution. -/
private theorem zero_charge_vacuum (M : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M 0) (μ ν : Fin 4) :
    einstein (rnMetric M 0) y μ ν = 0 := by
  rw [rn_einstein M 0 hy]
  have hr := (rnRegion_facts hy).1
  simp [emStressEnergy, raiseBoth, rn_fieldStrength 0 hr]

end Coelestis.GeneralRelativity.Test.ReissnerNordstrom
