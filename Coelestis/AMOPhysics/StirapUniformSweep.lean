import Mathlib

/-!
# AM-20 · Uniform resonant STIRAP sweep

The pulse pair has constant strength Ω and mixing angle ωt. In the rotating
dark/bright basis let the intermediate amplitude be −i c. Assume the real
resonant evolution equations and initial dark state. The generator preserves
the norm and Ωd + ωc. These two invariants bound leakage at every time,
including the quarter-turn at which d² is the target population. No pulse
shaping, detuning, or general adiabatic theorem is assumed or proved.
-/

set_option autoImplicit false
namespace Coelestis.AMOPhysics

private lemma sweep_constant (f : ℝ → ℝ) (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0

/-- Quadratic leakage bound for any global solution of the rotating-frame ODE. -/
theorem stirap_uniform_leakage (Ω ω : ℝ) (hΩ : 0 < Ω) (d b c : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt d (-ω * b t) t)
    (hb : ∀ t, HasDerivAt b (ω * d t - Ω * c t) t)
    (hc : ∀ t, HasDerivAt c (Ω * b t) t)
    (hd₀ : d 0 = 1) (hb₀ : b 0 = 0) (hc₀ : c 0 = 0) (t : ℝ) :
    0 ≤ 1 - d t ^ 2 ∧ 1 - d t ^ 2 ≤ 4 * (ω / Ω) ^ 2 := by
  have hn : d t ^ 2 + b t ^ 2 + c t ^ 2 = 1 := by
    have h := sweep_constant (fun s => d s ^ 2 + b s ^ 2 + c s ^ 2) (by
      intro s
      convert (((hd s).pow 2).add ((hb s).pow 2)).add ((hc s).pow 2) using 1
      <;> ring) t
    simpa [hd₀, hb₀, hc₀] using h
  have hi : Ω * d t + ω * c t = Ω := by
    have h := sweep_constant (fun s => Ω * d s + ω * c s) (by
      intro s
      convert ((hd s).const_mul Ω).add ((hc s).const_mul ω) using 1
      <;> ring) t
    simpa [hd₀, hc₀] using h
  have he : Ω * (1 - d t ^ 2) = ω * c t * (1 + d t) := by
    linear_combination -(1 + d t) * hi
  have hc' : c t ^ 2 ≤ 1 - d t ^ 2 := by nlinarith [sq_nonneg (b t)]
  have hplus : (1 + d t) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (1 - d t), sq_nonneg (c t)]
  have hle := mul_le_mul hc' hplus (sq_nonneg _) ((sq_nonneg _).trans hc')
  refine ⟨(sq_nonneg _).trans hc', ?_⟩
  rcases ((sq_nonneg _).trans hc').eq_or_lt with hz | hp
  · rw [← hz]; positivity
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hΩ)]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [congrArg (fun x : ℝ => x ^ 2) he, mul_le_mul_of_nonneg_left hle (sq_nonneg ω)]

end Coelestis.AMOPhysics
