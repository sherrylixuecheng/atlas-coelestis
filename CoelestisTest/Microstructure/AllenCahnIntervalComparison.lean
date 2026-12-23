import Coelestis.Microstructure.AllenCahnIntervalComparison

/-! # Constant negative difference on a unit cylinder. -/
set_option autoImplicit false
namespace Coelestis.Microstructure

open Set

example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, (-1 : ℝ) ≤ 0 := by
  apply allenCahn_interval_comparison (fun _ => -1) 1 0 1 1 0
    (by norm_num) (by norm_num) (by norm_num) continuous_const
  · intro x
    exact differentiable_const _
  · intro t
    exact differentiable_const _
  · intro t
    simpa only [show deriv (fun _ : ℝ => (-1 : ℝ)) = fun _ => 0 from
      funext fun y => deriv_const y (-1 : ℝ)] using
      (differentiable_const (0 : ℝ) : Differentiable ℝ (fun _ : ℝ => (0 : ℝ)))
  · intros
    norm_num
  · intros
    norm_num
  · intro t ht x hx h
    norm_num at h

/-! An x-dependent heat solution: `f(t, x) = x² + 2t − 3` satisfies `f_t = f_xx` exactly, so
the interior inequality holds as an identity rather than vacuously. It is nonpositive at
`t = 0` and on the lateral boundaries `x = 0, 1` up to `T = 1`, and the comparison theorem
propagates the sign to the whole cylinder. -/

private theorem heat_time (x t : ℝ) : deriv (fun s : ℝ => x ^ 2 + 2 * s - 3) t = 2 := by
  have h := (((hasDerivAt_id t).const_mul 2).const_add (x ^ 2)).sub_const 3
  simpa using h.deriv

private theorem heat_space (t : ℝ) :
    deriv (fun y : ℝ => y ^ 2 + 2 * t - 3) = fun y => 2 * y := by
  funext y
  have h := (((hasDerivAt_id y).pow 2).add_const (2 * t)).sub_const 3
  simpa using h.deriv

private theorem heat_space_second (t x : ℝ) :
    deriv (deriv (fun y : ℝ => y ^ 2 + 2 * t - 3)) x = 2 := by
  rw [heat_space]
  simpa using ((hasDerivAt_id x).const_mul 2).deriv

example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, x ^ 2 + 2 * t - 3 ≤ 0 := by
  have key := allenCahn_interval_comparison (fun p => p.2 ^ 2 + 2 * p.1 - 3) 1 0 1 1 0
    (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
    (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun t => by
      show Differentiable ℝ (deriv (fun y : ℝ => y ^ 2 + 2 * t - 3))
      rw [heat_space]
      fun_prop)
    (fun x hx => by nlinarith [hx.1, hx.2])
    (fun t ht => ⟨by nlinarith [ht.2], by nlinarith [ht.2]⟩)
    (fun t _ x _ _ => by
      show deriv (fun s : ℝ => x ^ 2 + 2 * s - 3) t ≤
        1 * deriv (deriv (fun y : ℝ => y ^ 2 + 2 * t - 3)) x + 0 * (x ^ 2 + 2 * t - 3)
      rw [heat_time, heat_space_second]
      norm_num)
  exact key

end Coelestis.Microstructure
