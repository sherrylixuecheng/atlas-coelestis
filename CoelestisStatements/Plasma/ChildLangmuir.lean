import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# PL-01 · Child–Langmuir space-charge-limited current

**Theory.** In a planar vacuum diode whose cathode emits electrons freely, the space charge of
the electrons in the gap limits the current. The limiting current density is
`J = (4 ε₀ / 9) √(2e/m) V^{3/2} / d²` (Child 1911, Langmuir 1913), so `J ∝ V^{3/2} / d²`, and
the potential across the gap is `φ(x) = V (x/d)^{4/3}`.

**Setting (1D steady-state model).** Cathode at `x = 0`, anode at `x = d > 0` held at
potential `V > 0`. Electrons (charge `−e`, mass `m`) leave the cathode at rest and move in
steady state. `J > 0` is the magnitude of the current density, the same at every `x`
(charge continuity). With electron density `n(x)`, velocity `v(x)` and potential `φ(x)`:
* energy conservation, electrons starting at rest at `φ = 0`: `m v² / 2 = e φ`,
* current: `J = n e v`,
* Poisson: `φ'' = n e / ε₀`.
Eliminating `n` and `v` gives the **space-charge equation**
`φ''(x) = (J / ε₀) √(m / (2 e φ(x)))`, meaningful where `φ > 0`. This equation is taken as
the model (`SpaceChargeEq`); its derivation from the three relations above is not formalized.
Space-charge-limited emission means the field vanishes at the cathode: `φ(0) = 0` and
`φ'(0⁺) = 0` (stated as the limit of `φ'` from the right, since the model lives on `[0, d]`).
Derivatives are Mathlib's `deriv`.

**Results.**
* `clProfile_solves_iff`: the power law `V (x/d)^{4/3}` solves the space-charge equation on
  `(0, d]` iff `J` is the Child–Langmuir current `clCurrent`.
* `clProfile_boundary`: the power law meets the boundary conditions `φ(0) = 0`, `φ'(0) = 0`,
  `φ(d) = V`.
* `clCurrent_scaling`: `J(aV, bd) = a^{3/2} / b² · J(V, d)`, i.e. `J ∝ V^{3/2} / d²` with a
  prefactor depending only on `ε₀, e, m`.
* `space_charge_unique`: any solution on `(0, d)` that is continuous on `[0, d]`, positive on
  `(0, d]`, with `φ(0) = 0`, `φ'(0⁺) = 0`, `φ(d) = V`, is the power law, and then `J` is the
  Child–Langmuir current. So the space-charge-limited current is determined by `V` and `d`.

**Not covered.** Derivation of the space-charge equation from Poisson, continuity and energy
conservation; relativistic electrons; non-zero emission velocity; cylindrical and spherical
diodes; currents below the limit (non-zero cathode field); time dependence; multi-dimensional
edge effects.

Catalogue id: PL-01.
-/

namespace Coelestis.Plasma

open Set Filter Topology

/-- The **Child–Langmuir current density** `J = (4 ε₀ / 9) √(2e/m) V^{3/2} / d²`. -/
noncomputable def clCurrent (ε₀ e m V d : ℝ) : ℝ :=
  4 * ε₀ / 9 * Real.sqrt (2 * e / m) * V ^ (3 / 2 : ℝ) / d ^ 2

/-- The **Child–Langmuir potential profile** `φ(x) = V (x/d)^{4/3}`. -/
noncomputable def clProfile (V d : ℝ) (x : ℝ) : ℝ := V * (x / d) ^ (4 / 3 : ℝ)

/-- The **space-charge equation** at `x`: `φ''(x) = (J / ε₀) √(m / (2 e φ(x)))`. -/
def SpaceChargeEq (ε₀ e m J : ℝ) (φ : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv (deriv φ) x = J / ε₀ * Real.sqrt (m / (2 * e * φ x))

theorem hasDerivAt_clProfile (V d x : ℝ) :
    HasDerivAt (clProfile V d) (V * (4 / 3) * (x / d) ^ (1 / 3 : ℝ) / d) x := by
  sorry

theorem deriv_clProfile (V d : ℝ) :
    deriv (clProfile V d) = fun x => V * (4 / 3) * (x / d) ^ (1 / 3 : ℝ) / d := by
  sorry

/-- Formalization result · PL-01.5. -/
theorem deriv2_clProfile {V d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    deriv (deriv (clProfile V d)) x =
      V * (4 / 9) / d ^ 2 * ((x / d) ^ (2 / 3 : ℝ))⁻¹ := by
  sorry

/-- Scientific result · PL-01.6. -/
theorem spaceCharge_clProfile_iff {ε₀ e m V d x : ℝ} (hε : 0 < ε₀) (he : 0 < e) (hm : 0 < m)
    (hV : 0 < V) (hd : 0 < d) (hx : 0 < x) (J : ℝ) :
    SpaceChargeEq ε₀ e m J (clProfile V d) x ↔ J = clCurrent ε₀ e m V d := by
  sorry

/-- **Child–Langmuir law.** The power-law profile `V (x/d)^{4/3}` satisfies the space-charge
equation at every point of `(0, d]` exactly when `J = (4 ε₀ / 9) √(2e/m) V^{3/2} / d²`. -/
theorem clProfile_solves_iff {ε₀ e m V d : ℝ} (hε : 0 < ε₀) (he : 0 < e) (hm : 0 < m)
    (hV : 0 < V) (hd : 0 < d) (J : ℝ) :
    (∀ x ∈ Ioc 0 d, SpaceChargeEq ε₀ e m J (clProfile V d) x) ↔ J = clCurrent ε₀ e m V d := by
  sorry

/-- The power-law profile meets the boundary conditions of the space-charge-limited diode:
`φ(0) = 0`, zero field at the cathode `φ'(0) = 0`, and `φ(d) = V`. -/
theorem clProfile_boundary {V d : ℝ} (hd : 0 < d) :
    clProfile V d 0 = 0 ∧ HasDerivAt (clProfile V d) 0 0 ∧ clProfile V d d = V := by
  sorry

/-- **Scaling** `J ∝ V^{3/2} / d²`: multiplying the voltage by `a` and the gap by `b` multiplies
the Child–Langmuir current by `a^{3/2} / b²`. -/
theorem clCurrent_scaling (ε₀ e m : ℝ) {V d a b : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) :
    clCurrent ε₀ e m (a * V) (b * d) = a ^ (3 / 2 : ℝ) / b ^ 2 * clCurrent ε₀ e m V d := by
  sorry

/-- **Uniqueness.** A potential that solves the space-charge equation in the gap, is continuous
on `[0, d]`, positive on `(0, d]`, vanishes at the cathode with vanishing cathode field
`φ'(0⁺) = 0`, and equals `V` at the anode, is the power law `V (x/d)^{4/3}` on `[0, d]`, and
the current is the Child–Langmuir current. -/
theorem space_charge_unique {ε₀ e m V d J : ℝ} (hε : 0 < ε₀) (he : 0 < e) (hm : 0 < m)
    (hV : 0 < V) (hd : 0 < d) (φ : ℝ → ℝ)
    (hCont : ContinuousOn φ (Icc 0 d))
    (hDiff : ∀ x ∈ Ioo 0 d, DifferentiableAt ℝ φ x)
    (hDiff2 : ∀ x ∈ Ioo 0 d, DifferentiableAt ℝ (deriv φ) x)
    (hPos : ∀ x ∈ Ioc 0 d, 0 < φ x)
    (hEq : ∀ x ∈ Ioo 0 d, SpaceChargeEq ε₀ e m J φ x)
    (hCathode : φ 0 = 0)
    (hField : Tendsto (deriv φ) (𝓝[>] 0) (𝓝 0))
    (hAnode : φ d = V) :
    J = clCurrent ε₀ e m V d ∧ ∀ x ∈ Icc 0 d, φ x = clProfile V d x := by
  sorry

end Coelestis.Plasma
