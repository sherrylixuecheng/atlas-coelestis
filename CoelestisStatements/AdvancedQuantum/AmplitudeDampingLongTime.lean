import CsdLean4.LF6.AmplitudeDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long-time limits of qubit amplitude damping (QA-24 extension)

**Theory.** The imported qubit amplitude-damping map (`CSD.LF6.dampingChannel γ t`, QA-24)
sends a `2 × 2` matrix `ρ` to
`[[ρ₀₀ + (1 − e^{−γt}) ρ₁₁, e^{−γt/2} ρ₀₁], [e^{−γt/2} ρ₁₀, e^{−γt} ρ₁₁]]`.
For a positive decay rate `γ`, as `t → ∞`:

* the ground-state population tends to `ρ₀₀ + ρ₁₁ = tr ρ`
  (`amplitude_damping_ground_tendsto`), hence to `1` for a unit-trace state
  (`amplitude_damping_ground_tendsto_one`);
* the `(1,0)` coherence tends to `0` (`amplitude_damping_coherence10_tendsto_zero`).

Together with the imported limits of the excited population and the `(0,1)` coherence
(QA-24.3, QA-24.4), every entry of `Φ_t(ρ)` converges to the corresponding entry of
`(tr ρ) |0⟩⟨0|`.

**Setting and assumptions.** Arbitrary complex `2 × 2` matrices `ρ`, rate `0 < γ` (`hγ`); for the
limit `1`, the explicit hypothesis `ρ.trace = 1` (`hTrace`). Positivity of `ρ` is not needed.

**Version.** Entrywise limits along `Filter.atTop` in `ℂ` for the exact exponential formula of
the imported map (not derived from a GKSL generator).

**Not covered.** Convergence in a matrix norm or of the whole matrix as one limit statement,
rates of convergence, and the generalized amplitude-damping channel (QA-28).

**Proof sketch.** `e^{−γt} → 0` and `e^{−γt/2} → 0` (the imported `CSD.LF6.exp_decay`), and limits
of sums and products of convergent complex functions.

Statement file note: the statement imports the vendored module `CsdLean4.LF6.AmplitudeDamping`
(not only Mathlib) because the theorems are about the imported map itself.

Catalogue: extension of QA-24. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- **Ground population at long times.** For `γ > 0`, `Φ_t(ρ)₀₀ → ρ₀₀ + ρ₁₁` as `t → ∞`. -/
theorem amplitude_damping_ground_tendsto {γ : ℝ} (hγ : 0 < γ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Tendsto (fun t => CSD.LF6.dampingChannel γ t ρ 0 0) atTop (𝓝 (ρ 0 0 + ρ 1 1)) := by
  sorry

/-- **Relaxation to the ground state.** For `γ > 0` and `tr ρ = 1`, `Φ_t(ρ)₀₀ → 1`. -/
theorem amplitude_damping_ground_tendsto_one {γ : ℝ} (hγ : 0 < γ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hTrace : ρ.trace = 1) :
    Tendsto (fun t => CSD.LF6.dampingChannel γ t ρ 0 0) atTop (𝓝 1) := by
  sorry

/-- **Decay of the `(1,0)` coherence.** For `γ > 0`, `Φ_t(ρ)₁₀ → 0`. -/
theorem amplitude_damping_coherence10_tendsto_zero {γ : ℝ} (hγ : 0 < γ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Tendsto (fun t => CSD.LF6.dampingChannel γ t ρ 1 0) atTop (𝓝 0) := by
  sorry

end Coelestis.AdvancedQuantum
