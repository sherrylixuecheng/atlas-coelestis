import Coelestis.ContinuumMechanics.KolmogorovLongitudinal

open Coelestis.ContinuumMechanics Set

-- Manufactured radial data with positive viscosity and dissipation.
-- At smooth scales the viscous term exactly cancels the inertial term.
private noncomputable def viscousTrace : KHMTrace ℝ 1 1 1 where
  u := id
  dt := fun _ => 0
  adv := fun _ => 0
  pressure := fun _ => 0
  lap := fun _ => 0
  force := fun _ => 0
  T := fun _ => 0
  D := fun s => (2/3) * s
  momentum := by intros; simp
  stationary := by intros; simp
  pressureWork := by intros; simp
  transport := by
    intro r _
    simpa using hasDerivAt_const r (0 : ℝ)
  diffusion := by
    intro r _
    rw [show (fun s : ℝ => s^2 * ((2/3) * s)) = fun s => (2/3) * s^3 by funext s; ring]
    convert ((hasDerivAt_id' r).pow 3).const_mul (2/3 : ℝ) using 1 <;> norm_num <;> ring

private noncomputable def viscousIso : KHMIsotropy viscousTrace where
  S₃ := fun _ => 0
  D₂ := fun r => (2/15) * r
  B := fun _ => 0
  P := fun r => (4/15) * r
  smooth₃ := by intros; fun_prop
  smooth₂ := by intros; fun_prop
  trace₃ := by intros; simp [viscousTrace]
  trace₂ := by intros; simp [viscousTrace]; ring
  mixed := by intros; simp
  transverse := by
    intro s _
    rw [((hasDerivAt_id' s).const_mul (2/15 : ℝ)).deriv]
    ring

example : viscousIso.S₃ 1 - 6 * viscousIso.D₂ 1 = -(4/5 : ℝ) := by
  norm_num [viscousIso]

-- The transverse component is one third of the longitudinal cubic
-- structure function for a linear profile in the inertial range.
example (s ε : ℝ) :
    -(4/5 : ℝ) * ε * s + 2 * (-(4/15 : ℝ) * ε * s) = -(4/3 : ℝ) * ε * s := by ring

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ν G R U r : ℝ} {A : KHMTrace H ν G R} (I : KHMIsotropy A)
    (hu : ∀ s ∈ Icc 0 R, ‖A.u s‖ ≤ U) (hf : ∀ s ∈ Icc 0 R, A.force s = 0)
    (hr : r ∈ Ioc 0 R) :
    (I.S₃ r - 6 * ν * I.D₂ r) / r = -(4/5 : ℝ) * (ν * G) := by
  have h := khm_four_fifths_error I U 0 hu (fun s hs => by simp [hf s hs]) hr
  rw [mul_zero, zero_mul, zero_div, abs_nonpos_iff] at h
  linarith
