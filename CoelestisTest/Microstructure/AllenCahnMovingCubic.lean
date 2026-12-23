import Coelestis.Microstructure.AllenCahnMovingCubic
import Coelestis.Microstructure.AllenCahnRadialTrapping

namespace Coelestis.Microstructure

open Set

example :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc t (t + 1),
      (fun _ : ℝ × ℝ => (-1 : ℝ)) (t, x) ≤ (fun _ : ℝ × ℝ => (0 : ℝ)) (t, x) := by
  apply allenCahn_moving_cubic_comparison
    (fun _ => -1) (fun _ => 0) (fun _ => 1) (fun p => 1 / p.2)
    (fun t => t) (fun t => t + 1) 1 1
  all_goals try fun_prop
  all_goals intros
  all_goals norm_num [deriv_const']
  all_goals linarith

/-! Two exact standing fronts of the Allen–Cahn equation `u_t = u_xx + (u − u³)` (ε = 1):
`u = w(x − 1)` and `v = w(x + 1)` with `w = allenCahnWave 1`. Both satisfy the sub- and
supersolution inequalities with equality, by the profile ODE, on the moving strip
`[t, t + 1]`; ordering at the initial time and on the lateral boundaries comes from the
monotonicity of `w`, and the theorem propagates it to the interior. -/

private theorem wave_mono {y z : ℝ} (hyz : y ≤ z) : allenCahnWave 1 y ≤ allenCahnWave 1 z :=
  (strictMono_of_deriv_pos (allenCahnWave_deriv_pos one_pos)).monotone hyz

private theorem wave_shift_second (a x : ℝ) :
    deriv (deriv (fun y => allenCahnWave 1 (y - a))) x =
      deriv (deriv (allenCahnWave 1)) (x - a) := by
  rw [ac_wave_shift_deriv]
  exact deriv_comp_sub_const (f := deriv (allenCahnWave 1)) (a := a) (x := x)

private theorem wave_balance (a x : ℝ) :
    deriv (deriv (fun y => allenCahnWave 1 (y - a))) x +
      (allenCahnWave 1 (x - a) - allenCahnWave 1 (x - a) ^ 3) = 0 := by
  rw [wave_shift_second]
  have h := allenCahnWave_ode one_pos (x - a)
  linarith

example :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc t (t + 1),
      allenCahnWave 1 (x - 1) ≤ allenCahnWave 1 (x - -1) := by
  have key := allenCahn_moving_cubic_comparison
    (fun p => allenCahnWave 1 (p.2 - 1)) (fun p => allenCahnWave 1 (p.2 - -1))
    (fun _ => 1) (fun _ => 0) (fun t => t) (fun t => t + 1) 1 1
    one_pos continuous_id (continuous_id.add continuous_const)
    (fun t _ => by linarith) (fun _ => zero_le_one) zero_le_one
    ((ac_wave_regular 1).1.continuous.comp (continuous_snd.sub continuous_const))
    ((ac_wave_regular 1).1.continuous.comp (continuous_snd.sub continuous_const))
    (fun _ => by dsimp only; exact differentiable_const _)
    (fun _ => by dsimp only; exact differentiable_const _)
    (fun _ => (ac_wave_regular 1).1.comp (differentiable_id.sub_const _))
    (fun _ => (ac_wave_regular 1).1.comp (differentiable_id.sub_const _))
    (fun _ => by
      show Differentiable ℝ (deriv (fun y => allenCahnWave 1 (y - 1)))
      rw [ac_wave_shift_deriv]
      exact (ac_wave_regular 1).2.comp (differentiable_id.sub_const _))
    (fun _ => by
      show Differentiable ℝ (deriv (fun y => allenCahnWave 1 (y - -1)))
      rw [ac_wave_shift_deriv]
      exact (ac_wave_regular 1).2.comp (differentiable_id.sub_const _))
    (fun x _ => wave_mono (by linarith))
    (fun t _ => ⟨wave_mono (by linarith), wave_mono (by linarith)⟩)
    (fun t _ x _ => by
      show deriv (fun _ => allenCahnWave 1 (x - 1)) t ≤
        1 * deriv (deriv (fun y => allenCahnWave 1 (y - 1))) x +
          0 * deriv (fun y => allenCahnWave 1 (y - 1)) x +
          1 * (allenCahnWave 1 (x - 1) - allenCahnWave 1 (x - 1) ^ 3)
      rw [deriv_const]
      linarith [wave_balance 1 x])
    (fun t _ x _ => by
      show 1 * deriv (deriv (fun y => allenCahnWave 1 (y - -1))) x +
          0 * deriv (fun y => allenCahnWave 1 (y - -1)) x +
          1 * (allenCahnWave 1 (x - -1) - allenCahnWave 1 (x - -1) ^ 3) ≤
        deriv (fun _ => allenCahnWave 1 (x - -1)) t
      rw [deriv_const]
      linarith [wave_balance (-1) x])
  exact key

end Coelestis.Microstructure
