import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# CE-22 · Rachford–Rice equation for an isothermal flash

**Theory.** In an isothermal two-phase flash, a feed of overall mole fractions `zᵢ` splits into a
vapour fraction `V` with compositions `yᵢ = Kᵢ xᵢ`, where the equilibrium ratios `Kᵢ > 0` are
fixed. Mass balance gives `xᵢ = zᵢ / (1 + V (Kᵢ - 1))`, and `Σ yᵢ - Σ xᵢ = 0` is the
Rachford–Rice equation

`f(V) = Σᵢ zᵢ (Kᵢ - 1) / (1 + V (Kᵢ - 1)) = 0`.

On `[0, 1]` every denominator is positive and `f` is strictly decreasing as soon as some
component with `zᵢ > 0` has `Kᵢ ≠ 1`. Since `f(0) = Σ zᵢ Kᵢ - 1` and `f(1) = 1 - Σ zᵢ / Kᵢ`, the
feed is between its bubble and dew points (`Σ zᵢ Kᵢ > 1` and `Σ zᵢ / Kᵢ > 1`) exactly when the
two-phase root lies in `(0, 1)`; this file proves that the root then exists and is unique.

**Setting and assumptions.** A finite component set `ι`; feed fractions `zᵢ ≥ 0` (hypothesis
`hz`) summing to one (`hSum`); composition-independent equilibrium ratios `Kᵢ > 0` (`hK`). For the
monotonicity statement, a component with `zᵢ > 0` and `Kᵢ ≠ 1` (`hNontriv`); for the root
statement, the bubble- and dew-point inequalities `hBubble`, `hDew`.

**Version.** Fixed `K`-values on the physical interval `0 ≤ V ≤ 1` (the classical Rachford–Rice
setting). The derivative formula `f' = -Σ zᵢ (Kᵢ - 1)² / (1 + V (Kᵢ - 1))²` is not used;
monotonicity is proved term by term.

**Proof sketch.** For `c = Kᵢ - 1` and `V < W` in `[0, 1]`,
`c/(1 + V c) - c/(1 + W c) = c² (W - V) / ((1 + V c)(1 + W c)) ≥ 0`, strictly if `c ≠ 0`.
Then `f(0) > 0 > f(1)`, the intermediate value theorem gives a root, and strict monotonicity
makes it unique.

**Not covered.** Composition-dependent `K`-values (equations of state or activity models),
negative flash (roots outside `[0, 1]`), multiphase flash, and convergence of Newton iteration.

Direction 31 (chemical engineering). Written by Claude Opus 5.5 medium.

This file is a statement only: the proofs are `sorry` and it is never part of the default
build. The proofs live in `Coelestis/ChemicalEngineering/RachfordRice.lean` under the same names.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Set Finset

/-- The Rachford–Rice function `f(V) = Σᵢ zᵢ (Kᵢ - 1) / (1 + V (Kᵢ - 1))`. -/
noncomputable def rachfordRice {ι : Type*} [Fintype ι] (z K : ι → ℝ) (V : ℝ) : ℝ :=
  ∑ i, z i * ((K i - 1) / (1 + V * (K i - 1)))

/-- **Monotonicity of the Rachford–Rice function**: with nonnegative feed fractions, positive
`K`-values and some component with `zᵢ > 0`, `Kᵢ ≠ 1`, `f` is strictly decreasing on `[0, 1]`. -/
theorem rachfordRice_strictAntiOn {ι : Type*} [Fintype ι] {z K : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hK : ∀ i, 0 < K i) (hNontriv : ∃ i, 0 < z i ∧ K i ≠ 1) :
    StrictAntiOn (rachfordRice z K) (Icc 0 1) := by
  sorry

/-- `f(0) = Σ zᵢ Kᵢ - 1` for feed fractions summing to one. -/
theorem rachfordRice_zero {ι : Type*} [Fintype ι] {z K : ι → ℝ} (hSum : ∑ i, z i = 1) :
    rachfordRice z K 0 = ∑ i, z i * K i - 1 := by
  sorry

/-- `f(1) = 1 - Σ zᵢ / Kᵢ` for feed fractions summing to one and positive `K`-values. -/
theorem rachfordRice_one {ι : Type*} [Fintype ι] {z K : ι → ℝ} (hSum : ∑ i, z i = 1)
    (hK : ∀ i, 0 < K i) : rachfordRice z K 1 = 1 - ∑ i, z i / K i := by
  sorry

/-- **Rachford–Rice root.** Between the bubble and dew points (`Σ zᵢ Kᵢ > 1`, `Σ zᵢ / Kᵢ > 1`),
the Rachford–Rice equation has exactly one root `V` in `(0, 1)`. -/
theorem rachfordRice_existsUnique_root {ι : Type*} [Fintype ι] {z K : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hSum : ∑ i, z i = 1) (hK : ∀ i, 0 < K i)
    (hBubble : 1 < ∑ i, z i * K i) (hDew : 1 < ∑ i, z i / K i) :
    ∃! V, V ∈ Ioo (0 : ℝ) 1 ∧ rachfordRice z K V = 0 := by
  sorry

end Coelestis.ChemicalEngineering
