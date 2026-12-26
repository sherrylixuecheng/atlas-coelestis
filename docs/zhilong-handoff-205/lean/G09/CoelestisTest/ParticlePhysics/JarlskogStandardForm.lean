import Coelestis.ParticlePhysics.JarlskogStandardForm

/-! PP-06 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics.Test

-- Known answer: δ₁₃ = 0 gives a vanishing invariant for all mixing angles.
example (a b c : ℝ) : (jarlskogQuartet (standParamAsMatrix a b c 0)).im = 0 := by
  rw [jarlskogQuartet_standParam_im, Real.sin_zero, mul_zero]

-- Non-vacuity: equal angles π/4 and phase π/2 give a phase that cannot be removed.
example : ¬ ∃ (α β : Fin 3 → ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ),
    standParamAsMatrix (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) =
      rephase α β (O.map ((↑) : ℝ → ℂ)) := by
  apply standParam_not_real_of_ne_zero
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_pi_div_two]
  positivity

-- The all-ones matrix satisfies the hypotheses of the no-zero lemma.
example : ∃ α β : Fin 3 → ℝ,
    ∀ i j, (rephase α β (Matrix.of fun _ _ => (1 : ℂ)) i j).im = 0 :=
  exists_rephase_real_of_real_plaquettes _ (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => by simp)

end Coelestis.ParticlePhysics.Test
