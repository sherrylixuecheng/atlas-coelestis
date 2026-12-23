import Coelestis.ClassicalMechanics.CoupledTorusPersistence

/-!
Tests for CM-61: a two-mode frequency map that depends on both the
perturbation parameter and the actions, ω(ε, I) = I + ε · (1, 1).
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ClassicalMechanics

/-- The two-mode frequency map ω(ε, I) = I + ε · (1, 1) as a continuous linear map. -/
private noncomputable def freqCLM : ℝ × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ) +
    (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).smulRight (fun _ : Fin 2 => (1 : ℝ))

/-- Reference actions (1, 2). -/
private def actEx : Fin 2 → ℝ := fun i => (i : ℕ) + 1

/-- The action derivative of `freqCLM` is the identity. -/
private lemma freqCLM_comp_inr :
    freqCLM ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) :=
  ContinuousLinearMap.ext fun x => by simp [freqCLM]

private lemma freqCLM_twist (a : Fin 2 → ℝ) :
    (fderiv ℝ freqCLM (0, a) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).IsInvertible := by
  rw [ContinuousLinearMap.fderiv, freqCLM_comp_inr]
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (by simp) (by simp)

/-- Known answer: ω(2, I) = I + (2, 2). -/
example : freqCLM (2, fun i => ((i : ℕ) : ℝ)) = fun i : Fin 2 => ((i : ℕ) : ℝ) + 2 := by
  funext i
  simp [freqCLM]

/-- Non-vacuity of `coupled_frequency_continuation`: every hypothesis is discharged
for the concrete map. -/
example : ∃ act : ℝ → (Fin 2 → ℝ), act 0 = actEx ∧ ContinuousAt act 0 ∧
    ∀ᶠ ε in 𝓝 (0 : ℝ), freqCLM (ε, act ε) = freqCLM (0, actEx) :=
  coupled_frequency_continuation freqCLM actEx freqCLM.contDiff.contDiffAt (freqCLM_twist actEx)

/-- Non-vacuity of `coupled_action_tori_persist` with the open set of actions
the unit ball around (1, 2). -/
example : ∃ act : ℝ → (Fin 2 → ℝ), act 0 = actEx ∧ ContinuousAt act 0 ∧
    ∀ᶠ ε in 𝓝 (0 : ℝ), act ε ∈ Metric.ball actEx 1 ∧
      ∀ θ : Fin 2 → ℝ, ∀ i t,
        HasDerivAt (fun s : ℝ => θ i + s * freqCLM (0, actEx) i)
          (freqCLM (ε, act ε) i) t :=
  coupled_action_tori_persist freqCLM actEx Metric.isOpen_ball
    (Metric.mem_ball_self one_pos) freqCLM.contDiff.contDiffAt (freqCLM_twist actEx)

end Coelestis.ClassicalMechanics
