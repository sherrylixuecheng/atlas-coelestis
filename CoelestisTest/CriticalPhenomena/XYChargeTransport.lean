import Coelestis.CriticalPhenomena.XYChargeTransport

section

open Coelestis.CriticalPhenomena.XYFourier

example : moment (∅ : Finset Unit) (fun _ _ : Unit => (0:ℤ)) 1 (fun _ => 1) = 0 := by
  simpa using moment_shift (∅ : Finset Unit) (fun _ _ : Unit => (0:ℤ)) 1 (fun _ => 1) ()

example (x : Unit → ℝ) : Real.cos (phase ((fun _ => 1) - (fun _ => 1)) x) -
    Real.cos (phase ((fun _ => 1) + (fun _ => 1)) x) =
    2 * Real.sin (phase (fun _ => 1) x) * Real.sin (phase (fun _ => 1) x) := by
  exact phase_shift (fun _ => 1) (fun _ => 1) x

end

open Coelestis.CriticalPhenomena.XYFourier

example : pairing (fun i : Fin 2 => (i.val:ℤ)) ![-1,1] = 1 := by
  norm_num [pairing, Fin.sum_univ_two]

example (β : ℝ) (hb : 0 ≤ β) :
    |moment (∅ : Finset Unit) (fun _ _ : Unit => (0:ℤ)) β (fun _ => 1)| ≤ 0 := by
  simpa using moment_decay (∅ : Finset Unit) (fun _ _ : Unit => (0:ℤ)) β 0
    hb le_rfl (by simp) (fun _ => 1) (by simp) 1 (fun _ => 1) (by simp [pairing])

open MeasureTheory in
/-- One bond between two sites with bond charge (1, −1), incident budget B = 1 and
height t = (0, 1), which changes by one across the bond. The dipole charge (−1, 1)
has pairing 1, so its moment is bounded by β times the partition integral. -/
example (β : ℝ) (hb : 0 ≤ β) :
    |moment ({()} : Finset Unit) (fun _ => ![1, -1]) β ![-1, 1]| ≤
      (β * 1) ^ 1 * ∫ x, weight ({()} : Finset Unit) (fun _ => ![1, -1]) β x ∂turns (Fin 2) :=
  moment_decay ({()} : Finset Unit) (fun _ => ![1, -1]) β 1 hb zero_le_one
    (by intro i; fin_cases i <;> simp)
    (fun i : Fin 2 => (i.val : ℤ)) (by intro e _; simp [pairing, Fin.sum_univ_two])
    1 ![-1, 1] (by norm_num [pairing, Fin.sum_univ_two])
