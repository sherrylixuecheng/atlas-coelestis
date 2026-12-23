import Coelestis.Environmental.LogCO2Forcing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for EG-08 · Logarithmic CO₂ radiative-forcing law

1. **The hypotheses can hold together** (the statements are not vacuous): the Myhre forcing
   `F C = 5.35 ln (C / 280)` (pre-industrial reference 280 ppm) and the linear response
   `T C = 0.8 F C` satisfy `hLog` and `hLin`.
2. **Known answers**: with `α = 5.35 W m⁻²` the forcing per doubling `α ln 2` lies between 3.70 and
   3.71 W m⁻²; the forcing at 560 ppm relative to 280 ppm is exactly `5.35 ln 2`; with
   `λ = 0.8 K/(W m⁻²)` the warming per doubling lies between 2.96 and 2.97 K.
-/

namespace Coelestis.Environmental.Test

open Coelestis.Environmental

/-- Myhre et al. forcing relative to 280 ppm, in W m⁻². -/
private noncomputable def myhreF (C : ℝ) : ℝ := 5.35 * Real.log (C / 280)

/-- Linear equilibrium response with `λ = 0.8 K per W m⁻²`. -/
private noncomputable def linT (C : ℝ) : ℝ := 0.8 * myhreF C

private theorem myhreF_hLog : ∀ C, 0 < C → myhreF C = 5.35 * Real.log (C / 280) := fun _ _ => rfl

private theorem linT_hLin : ∀ C, 0 < C → linT C = 0.8 * myhreF C := fun _ _ => rfl

/-- Test 1: the hypotheses of all three theorems hold together. -/
example : (0 : ℝ) < 280 ∧ (∀ C, 0 < C → myhreF C = 5.35 * Real.log (C / 280)) ∧
    (∀ C, 0 < C → linT C = 0.8 * myhreF C) :=
  ⟨by norm_num, myhreF_hLog, linT_hLin⟩

/-- Test 2a (known answer): doubling 280 → 560 ppm gives `5.35 ln 2`, from EG-08.2 with `n = 1`. -/
example : myhreF 560 = 5.35 * Real.log 2 := by
  have h := (co2Forcing_doubling (by norm_num : (0 : ℝ) < 280) myhreF_hLog).2 1
  norm_num at h ⊢
  exact h

/-- Test 2b (known answer): the forcing per doubling `5.35 ln 2` is between 3.70 and 3.71 W m⁻². -/
example : 3.70 < (5.35 : ℝ) * Real.log 2 ∧ (5.35 : ℝ) * Real.log 2 < 3.71 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> nlinarith

/-- Test 2c (known answer): with `λ = 0.8`, every doubling warms by between 2.96 and 2.97 K. -/
example (C : ℝ) (hC : 0 < C) :
    2.96 < linT (2 * C) - linT C ∧ linT (2 * C) - linT C < 2.97 := by
  rw [(co2Warming_per_doubling (by norm_num : (0 : ℝ) < 280) myhreF_hLog linT_hLin).1 C hC]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> nlinarith

end Coelestis.Environmental.Test
