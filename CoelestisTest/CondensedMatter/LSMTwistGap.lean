import Coelestis.CondensedMatter.LSMTwistGap

open Coelestis.CondensedMatter

-- A two-level spectrum with equal energy has orthogonal unit-weight trials.
example : (0 : ℝ) ≤ 2 * Real.pi ^ 2 / (1 : ℝ) := by
  apply lsm_gap_of_twisted_weights (N := 1) (by decide) (fun _ : Unit => (1 : ℂ))
    (by simp) (fun _ => Equiv.refl Unit) (fun _ => ∅)
    false (fun _ => 0) 0 0 (fun _ a => if a then 1 else 0)
  · intro b a
    cases a <;> simp
  · intro b
    simp [Fintype.sum_bool]
  · simp
  · simp
  · simp [lsmOrientedHopping]
  · simp [lsmOrientedHopping]
