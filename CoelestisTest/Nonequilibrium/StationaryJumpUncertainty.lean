import Coelestis.Nonequilibrium.StationaryJumpUncertainty

open Coelestis.Nonequilibrium Set
open scoped InnerProductSpace

example : (fun t : ℝ => t * 3) 2 = 2 * 3 :=
  network_zero_initial_linear (fun t => t*3) 3 (by norm_num) (by fun_prop)
    (fun t _ => by simpa using (hasDerivAt_id' t).mul_const 3) 2 (by norm_num)

-- Equilibrium on one reversible edge, no net counting weight.
example : JumpMomentLaw (fun _ : Unit => false) (fun _ => true)
    (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => networkScore 1 1)
    (fun _ => 1/2) (1 : ℝ) (fun _ => 0) (fun _ => 0)
    (fun _ _ => 0) (fun _ _ => 0) where
  unit := by simp
  initial := rfl
  score_initial := rfl
  cond_initial := by intros; rfl
  cond_cont := by intros; fun_prop
  cond_deriv := by intros; exact hasDerivAt_const _ _
  forward := by intros; simp [networkScore]
  total := by intros; simp
  mean_cont := by fun_prop
  mean := by intro t _; simpa using hasDerivAt_const t (0 : ℝ)
  bracket_cont := by fun_prop
  bracket := by intro t _; simpa [networkScore] using hasDerivAt_const t (0 : ℝ)
  mixed_cont := by fun_prop
  mixed := by intro t _; simpa using hasDerivAt_const t (0 : ℝ)
