import Coelestis.SolidElectronic.EffectiveMassSlowPotential

/-!
# Tests for the BS-09 weak slowly varying scalar potential (BS-49)

Non-vacuity: the unit box potential `V = 1_{[0,1]}` is integrable and `δ = 2 > 0`, so the
Fourier scaling theorem applies. Known answers: `δ² V(δ x)` at `δ = 2` is `4 V(2x)` for any
`V`; for the box it equals `4` at `x = 1/4` and `0` at `x = 1`.
-/

set_option autoImplicit false

open FourierTransform MeasureTheory

namespace Coelestis.SolidElectronic

/-- The unit box potential on `[0, 1]`. -/
private noncomputable def boxV : ℝ → ℂ := Set.indicator (Set.Icc 0 1) (fun _ => 1)

private theorem boxV_integrable : Integrable boxV :=
  (integrableOn_const (μ := volume) (s := Set.Icc (0 : ℝ) 1) (C := (1 : ℂ))
    measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

example (V : ℝ → ℂ) : effectiveMassSlowPotential 2 V 3 = (4 : ℝ) • V 6 := by
  norm_num [effectiveMassSlowPotential]

/-- Known answers for the scaled box: inside the support and outside it. -/
example : effectiveMassSlowPotential 2 boxV (1 / 4) = 4 ∧
    effectiveMassSlowPotential 2 boxV 1 = 0 := by
  constructor <;> norm_num [effectiveMassSlowPotential, boxV, Set.indicator_apply]

/-- The scaling theorem applied to the box at `δ = 2`. -/
example : (∀ k, (𝓕 (effectiveMassSlowPotential 2 boxV)) k = (2 : ℝ) • (𝓕 boxV) (k / 2)) ∧
    Continuous (𝓕 (effectiveMassSlowPotential 2 boxV)) ∧
    (∀ k, ‖(𝓕 (effectiveMassSlowPotential 2 boxV)) k‖ ≤ (∫ x, ‖boxV x‖) * 2) :=
  fourier_effectiveMassSlowPotential 2 two_pos boxV boxV_integrable

end Coelestis.SolidElectronic
