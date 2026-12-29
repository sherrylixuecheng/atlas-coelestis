import Coelestis.QuantumFieldTheory.GoldstoneLongitudinalWardBudget

set_option autoImplicit false

open Filter
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- Exact continuity at radius one admits a massive level with unit charge
and longitudinal current two. Its first excess charge moment is one. -/
example :
    (∀ _ : Unit, ((((1 : ℝ≥0) : ℝ) + 1 : ℝ) : ℂ) * 1 = (1 : ℂ) * 2 + 0) ∧
      (∑ _ : Unit, ((1 : ℝ≥0) : ℝ) * ‖(1 : ℂ)‖ ^ 2) = 1 := by
  constructor <;> norm_num

/-- The single exactly conserved level obeys the proved estimate, with
one unit of excess moment bounded by three halves. -/
example : (∑ _ : Unit, ((1 : ℝ≥0) : ℝ) * ‖(1 : ℂ)‖ ^ 2) ≤ (3 : ℝ) / 2 := by
  have h := goldstone_excess_moment_le_longitudinal_ward_budget (ι := Unit)
    1 zero_le_one (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 0)
    (fun _ => by norm_num)
  convert h using 1
  norm_num [Complex.norm_ofNat]

end Coelestis.QuantumFieldTheory
