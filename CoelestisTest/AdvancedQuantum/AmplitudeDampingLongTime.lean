import Coelestis.AdvancedQuantum.AmplitudeDampingLongTime

/-!
# Tests for the long-time limits of qubit amplitude damping (QA-24 extension)

The excited state `|1⟩⟨1|` has unit trace, so the hypotheses `0 < γ` and `tr ρ = 1` hold
together; its ground population is `1 − e^{−γt}`.
-/

open Filter Coelestis.AdvancedQuantum
open scoped Topology

/-- Non-vacuity: the excited state has unit trace. -/
example : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).trace = 1 := by
  simp [Matrix.trace_fin_two]

/-- Known answer: the ground population of the excited state at time `t` is `1 − e^{−γt}`. -/
example (γ t : ℝ) :
    CSD.LF6.dampingChannel γ t (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      1 - (Real.exp (-(γ * t)) : ℂ) := by
  simp [CSD.LF6.dampingChannel_apply_00]

/-- The excited state relaxes to the ground state: its ground population tends to `1`. -/
example : Tendsto (fun t => CSD.LF6.dampingChannel 1 t
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) 0 0) atTop (𝓝 1) :=
  amplitude_damping_ground_tendsto_one one_pos _ (by simp [Matrix.trace_fin_two])

/-- The `(1,0)` coherence of `|+⟩⟨+|` decays to zero. -/
example : Tendsto (fun t => CSD.LF6.dampingChannel 2 t
    (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 1 0) atTop (𝓝 0) :=
  amplitude_damping_coherence10_tendsto_zero two_pos _
