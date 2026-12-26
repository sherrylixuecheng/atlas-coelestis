import Coelestis.Spectroscopy.ForsterOrientationAverage

/-! Tests for SP-07: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

/-- Two equally likely orientations `κ² = 0, 4`: the static mean lies strictly below the value at
the mean `κ²`. -/
example : 1 / 2 * PhotoLean.Forster.fretEff6 (1 * 0) 1 +
      1 / 2 * PhotoLean.Forster.fretEff6 (1 * 4) 1 <
    PhotoLean.Forster.fretEff6 (1 * (1 / 2 * 0 + 1 / 2 * 4)) 1 := by
  rw [static_efficiency_lt_witness.1, static_efficiency_lt_witness.2]
  norm_num

/-- With a single orientation the static and dynamic efficiencies obey the bound trivially. -/
example (k : ℝ) (hk : 0 ≤ k) :
    ∑ _i : Unit, (1 : ℝ) * PhotoLean.Forster.fretEff6 (1 * k) 1 ≤
      PhotoLean.Forster.fretEff6 (1 * ∑ _i : Unit, (1 : ℝ) * k) 1 :=
  static_efficiency_le_dynamic (w := fun _ : Unit => (1 : ℝ)) (κ := fun _ => k)
    (fun _ => zero_le_one) (by simp) (fun _ => hk) one_pos one_pos

end Coelestis.Spectroscopy
