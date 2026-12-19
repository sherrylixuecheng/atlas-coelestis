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

end CoelestisTest.Microstructure
