import Coelestis.DefectsDiffusion.ChargedDefectTransitionLevel

/-!
# Tests for charged-defect formation energies and transition levels

1. **Non-vacuity**: a vacancy-like defect with one species removed (`n = −1`, `μ = 2`), bulk
   energy `10`, `E_VBM = 1`, defect energies `E_def(0) = 9`, `E_def(1) = 7`, corrections `0` and
   `0.5`. Its `(+1/0)` level is `ε = 0.5`; the hypothesis `q' < q` holds for `q = 1`, `q' = 0`.
2. **Known answers**: `E_f(0; E_F) = 1` for all `E_F`, `E_f(+1; 0) = 0.5`, `E_f(+1; 1) = 1.5`;
   at `E_F = 0.25 < ε` the `+1` state is more stable, at `E_F = 1 > ε` the neutral state is.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- One-species example data. -/
private noncomputable def vac : DefectData Unit where
  Edef q := if q = 0 then 9 else 7
  Ecorr q := if q = 0 then 0 else 1 / 2
  Ebulk := 10
  n _ := -1
  μ _ := 2
  EVBM := 1

example : formationEnergy vac 0 (5 : ℝ) = 1 := by
  norm_num [formationEnergy, vac]

example : formationEnergy vac 1 0 = 1 / 2 ∧ formationEnergy vac 1 1 = 3 / 2 := by
  norm_num [formationEnergy, vac]

/-- The `(+1/0)` level of the example is `1/2`. -/
example : transitionLevel vac 1 0 = 1 / 2 := by
  norm_num [transitionLevel, formationEnergy, vac]

/-- Below the level the positive state wins (via the theorem), above it the neutral one. -/
example : formationEnergy vac 1 (1 / 4) < formationEnergy vac 0 (1 / 4) := by
  rw [formationEnergy_lt_iff vac (by norm_num : (0 : ℤ) < 1)]
  norm_num [transitionLevel, formationEnergy, vac]

example : formationEnergy vac 0 1 < formationEnergy vac 1 1 := by
  rw [formationEnergy_gt_iff vac (by norm_num : (0 : ℤ) < 1)]
  norm_num [transitionLevel, formationEnergy, vac]

/-- The closed form of the level agrees with the direct computation. -/
example : transitionLevel vac 1 0 = (7 + 1 / 2 - 9 - 0) / ((0 : ℝ) - 1) - 1 := by
  rw [transitionLevel_eq vac (by norm_num)]
  norm_num [vac]

end Coelestis.DefectsDiffusion.Test
