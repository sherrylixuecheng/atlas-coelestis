import Coelestis.ContinuumMechanics.KolmogorovTrace

open Coelestis.ContinuumMechanics Set

-- Manufactured scalar increments, testing the two radial identities only.
private noncomputable def forcedTrace : KHMTrace ℝ 0 0 1 where
  u := id
  dt := fun _ => 0
  adv := id
  pressure := fun _ => 0
  lap := fun _ => 0
  force := id
  T := fun s => (2/5) * s^3
  D := fun _ => 0
  momentum := by intros; simp
  stationary := by intros; simp
  pressureWork := by intros; simp
  transport := by
    intro r _
    have h : (fun s : ℝ => s^2 * ((2/5) * s^3)) = fun s => (2/5) * s^5 := by
      funext s
      ring
    rw [h]
    convert ((hasDerivAt_id' r).pow 5).const_mul (2/5 : ℝ) using 1 <;>
      norm_num [Real.inner_apply] <;> ring
  diffusion := by
    intro r _
    simpa using hasDerivAt_const r (0 : ℝ)

example : forcedTrace.T 1 = 2/5 := by norm_num [forcedTrace]

example : |forcedTrace.T 1| ≤ 1/2 := by
  have h := khm_four_thirds forcedTrace 1 1
    (fun s hs => by simpa [forcedTrace, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2)
    (fun s hs => by simp [forcedTrace, Real.norm_eq_abs, abs_of_nonneg hs.1])
    (r := 1) ⟨zero_lt_one, le_rfl⟩
  simpa using h
