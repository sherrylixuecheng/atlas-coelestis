import Coelestis.Electrochemistry.MulticomponentJunction

/-! Tests for EC-14: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

/-- A single cation with constant conductivity and activity slope one: the junction voltage is
`-q` over the unit interval. -/
example (q : ℝ) : (fun x : ℝ => -q * x) 1 - (fun x : ℝ => -q * x) 0 = -q := by
  have h := junction_voltage_of_zero_current (ι := Unit) q 0 1 (fun _ => 1) (fun _ _ => 1)
    (fun _ _ => 1) (fun x => -q * x) (fun _ => -q) (fun x _ => by simp)
    (fun x _ => by simpa using (hasDerivAt_id' x).const_mul (-q)) (fun x _ => by simp)
    (by simp)
  simpa using h

/-- Equal terminal compositions do not fix the junction voltage. -/
example : ∃ φA φB : ℝ → ℝ, φA 1 - φA 0 ≠ φB 1 - φB 0 := by
  obtain ⟨-, -, -, -, φA, φB, -, -, -, -, -, h⟩ := junction_profile_dependence
  exact ⟨φA, φB, h⟩

end Coelestis.Electrochemistry
