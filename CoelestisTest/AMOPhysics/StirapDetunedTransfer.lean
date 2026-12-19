import Coelestis.AMOPhysics.StirapDetunedTransfer

/-! AM-20 · A regular genuinely detuned shaped-pulse profile. -/
set_option autoImplicit false
namespace Coelestis.AMOPhysics

-- θ = πt²/2 and Ω = Δ = t give both ratios equal to π.
example (t : ℝ) : HasDerivAt (fun u : ℝ => Real.pi * u ^ 2 / 2) (Real.pi * t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul Real.pi).div_const 2).congr_deriv
  ring

example : ∃ s r Ω Δ : ℝ → ℝ,
    (∀ t, s t * Ω t = r t * Δ t) ∧ Δ 1 ≠ 0 :=
  ⟨fun _ => Real.pi, fun _ => Real.pi, id, id, fun _ => rfl, one_ne_zero⟩

-- The endpoint dark ray has unit target population.
example : (-Real.sin (Real.pi / 2) * (1 : ℝ)) ^ 2 +
    (-Real.sin (Real.pi / 2) * (0 : ℝ)) ^ 2 = 1 := by
  rw [Real.sin_pi_div_two]
  norm_num

end Coelestis.AMOPhysics
