import CoelestisStatements.NuclearPhysics.ExponentialDecayUniqueness
import Delphi.PassiveRCNetwork

/-!
# Mean relaxation of passive RC networks with unequal cells (EL-39)

Theory. Coupled leaky cells `C_i V_i' = -g_i (V_i - E) + Σ_j G_ij (V_j - V_i)`. For identical
cells and symmetric coupling the arithmetic mean relaxes at the single rate `g/C`
(`Delphi.PassiveRC.PassiveRCNetwork.meanVoltage_decay`).

Main results.
* `weighted_mean_relaxation`: for unequal cells with one common ratio `g_i = κ C_i` and symmetric
  coupling, the capacitance-weighted deviation `Σ C_i (V_i - E)` relaxes exactly at rate `κ`,
  whatever the topology.
* `uncoupled_weight_rate_necessary`: conversely, if a weighted deviation relaxes at rate `κ` for
  every state of uncoupled cells, every cell with nonzero weight has `g_i = κ C_i`.
* `unequal_capacitance_mean_not_exponential`: two uncoupled cells with equal leak and capacitances
  `1` and `2`; the arithmetic mean starts at `0` and is later nonzero, so it obeys no relation
  `mean(t) = mean(0) f(t)`.
* `asymmetric_coupling_mean_not_exponential`: with identical cells but one-way coupling the same
  happens, so `hSymm` in `meanVoltage_decay` is needed.

Proof sketch. Symmetric coupling currents sum to zero. Evaluate on unit displacements. Explicit
solutions `exp (-t)`, `-exp (-t/2)` and `exp (-t) - 2 exp (-2t)`, `exp (-t)`.

Not covered: voltage-dependent leaks, unequal rest potentials, cable limits.

Catalogue id: EL-39. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

/-- Drift of a passive network with cell-dependent capacitance and leak and common rest
potential. -/
noncomputable def unequalCellDrift {n : ℕ} (C g : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (E : ℝ)
    (V : Fin n → ℝ) (i : Fin n) : ℝ :=
  (-(g i * (V i - E)) + ∑ j, G i j * (V j - V i)) / C i

/-- **Capacitance-weighted relaxation.** -/
theorem weighted_mean_relaxation {n : ℕ} (C g : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (E κ : ℝ)
    (hC : ∀ i, C i ≠ 0) (hRatio : ∀ i, g i = κ * C i) (hSymm : ∀ i j, G i j = G j i)
    (V : ℝ → Fin n → ℝ)
    (hODE : ∀ t i, HasDerivAt (fun s => V s i) (unequalCellDrift C g G E (V t) i) t) (t : ℝ) :
    ∑ i, C i * (V t i - E) = (∑ i, C i * (V 0 i - E)) * Real.exp (-κ * t) := by
  sorry

/-- **Necessity of a common rate.** Without coupling, relaxation of a weighted deviation at rate
`κ` from every state forces `g_i = κ C_i` wherever the weight is nonzero. -/
theorem uncoupled_weight_rate_necessary {n : ℕ} (C g w : Fin n → ℝ) (E κ : ℝ)
    (hC : ∀ i, C i ≠ 0)
    (hRelax : ∀ V : Fin n → ℝ, ∑ i, w i * unequalCellDrift C g (fun _ _ => 0) E V i =
      -κ * ∑ i, w i * (V i - E)) (i : Fin n) (hw : w i ≠ 0) : g i = κ * C i := by
  sorry

/-- **Unequal capacitances.** The arithmetic mean of two uncoupled cells can start at the rest
value and leave it. -/
theorem unequal_capacitance_mean_not_exponential :
    ∃ V : ℝ → Fin 2 → ℝ,
      (∀ t i, HasDerivAt (fun s => V s i)
        (unequalCellDrift ![1, 2] ![1, 1] (fun _ _ => 0) 0 (V t) i) t) ∧
      Delphi.PassiveRC.meanVoltage (V 0) = 0 ∧ Delphi.PassiveRC.meanVoltage (V 1) ≠ 0 := by
  sorry

/-- **One-way coupling.** For identical cells with `G 0 1 = 1`, `G 1 0 = 0` the arithmetic mean can
start at the rest value and leave it, so symmetry of the coupling is needed in
`meanVoltage_decay`. -/
theorem asymmetric_coupling_mean_not_exponential :
    ∃ (N : Delphi.PassiveRC.PassiveRCNetwork 2) (V : ℝ → Fin 2 → ℝ),
      (∀ t i, HasDerivAt (fun s => V s i) (N.networkDrift (V t) i) t) ∧
      Delphi.PassiveRC.meanVoltage (V 0) - N.cell.E_leak = 0 ∧
      Delphi.PassiveRC.meanVoltage (V 1) - N.cell.E_leak ≠ 0 := by
  sorry

end Coelestis.Electromagnetism
