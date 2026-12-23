import Coelestis.Microstructure.AllenCahnMovingInterval

/-! # MK-14 · A translating strip with nonzero interior drift -/

set_option autoImplicit false

namespace CoelestisTest.Microstructure

open Coelestis.Microstructure Set

/-- Both endpoints move with unit speed. On the active strip, the value −t
obeys the initial and lateral comparisons and the interior inequality. -/
example : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ Icc t (t + 1), -t ≤ 0 := by
  apply allenCahn_moving_interval_comparison (fun p => -p.1)
    (fun t => t) (fun t => t + 1) (fun _ => 1) (fun p => p.2) 2 0
  · norm_num
  · fun_prop
  · fun_prop
  · intro t _
    linarith
  · intro p
    norm_num
  · fun_prop
  · intro x
    fun_prop
  · intro t
    exact differentiable_const _
  · intro t
    have hd : deriv (fun _ : ℝ => -t) = fun _ : ℝ => 0 := by
      funext x
      exact deriv_const x (-t)
    rw [hd]
    exact differentiable_const 0
  · intro x hx
    norm_num
  · intro t ht
    exact ⟨neg_nonpos.mpr ht.1, neg_nonpos.mpr ht.1⟩
  · intro t ht x hx hPos
    have hNeg : 0 < -t := hPos
    linarith [ht.1]

example : (-(1 : ℝ)) < 0 ∧ (2 : ℝ) ∈ Icc 1 (1 + 1) := by
  norm_num

/-! An x-dependent witness with nonzero drift: `f(t, x) = x² + 2t − 3` on the fixed strip
`[0, 1]` with unit diffusion and drift `x`. The interior inequality
`f_t = 2 ≤ f_xx + x f_x = 2 + 2x²` is proved from the derivatives, not from the sign of `f`. -/

private theorem drift_time (x t : ℝ) : deriv (fun s : ℝ => x ^ 2 + 2 * s - 3) t = 2 := by
  have h := (((hasDerivAt_id t).const_mul 2).const_add (x ^ 2)).sub_const 3
  simpa using h.deriv

private theorem drift_space (t : ℝ) :
    deriv (fun y : ℝ => y ^ 2 + 2 * t - 3) = fun y => 2 * y := by
  funext y
  have h := (((hasDerivAt_id y).pow 2).add_const (2 * t)).sub_const 3
  simpa using h.deriv

example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, x ^ 2 + 2 * t - 3 ≤ 0 := by
  have key := allenCahn_moving_interval_comparison (fun p => p.2 ^ 2 + 2 * p.1 - 3)
    (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun p => p.2) 1 0
    one_pos continuous_const continuous_const (fun _ _ => one_pos) (fun _ => zero_le_one)
    (by fun_prop) (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun t => by
      show Differentiable ℝ (deriv (fun y : ℝ => y ^ 2 + 2 * t - 3))
      rw [drift_space]
      fun_prop)
    (fun x hx => by nlinarith [hx.1, hx.2])
    (fun t ht => ⟨by nlinarith [ht.2], by nlinarith [ht.2]⟩)
    (fun t _ x _ _ => by
      show deriv (fun s : ℝ => x ^ 2 + 2 * s - 3) t ≤
        1 * deriv (deriv (fun y : ℝ => y ^ 2 + 2 * t - 3)) x +
          x * deriv (fun y : ℝ => y ^ 2 + 2 * t - 3) x + 0 * (x ^ 2 + 2 * t - 3)
      rw [drift_time, drift_space]
      have h2 : deriv (fun y : ℝ => 2 * y) x = 2 := by
        simpa using ((hasDerivAt_id x).const_mul 2).deriv
      rw [h2]
      nlinarith [sq_nonneg x])
  exact key

end CoelestisTest.Microstructure
