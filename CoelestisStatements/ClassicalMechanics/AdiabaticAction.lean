import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# First-order adiabatic action in a regular one-degree-of-freedom chart (CM-23)

Use a given canonical action-angle chart and a real lift of the angle. The slow coordinate
satisfies `s(t) = s(0) + ε t`.
For a Hamiltonian of the form `H₀(I,s) + ε K(I,θ,s)`, the velocities are
`I' = ε f`, `θ' = ω + ε g`, `s' = ε`, with `f = -∂θ K`, `ω = ∂I H₀`
and `g = ∂I K`. The normalized frozen action is `I = (2π)⁻¹ ∮ p dq`.

The chart, trajectory and a bounded differentiable correction `Q` solving the first-order
equation `ω ∂θ Q = f` are supplied. For differentiable periodic `K` and smooth nonvanishing
`ω` independent of the angle, the intended correction is `Q = -K/ω`. The correction changes
the action derivative to order `ε²`; a derivative bound and endpoint estimates yield an
explicit drift bound uniform up to time `T/ε`. The theorem is conditional on these chart
data and bounds. It does not construct the chart, establish its validity up to the target
time, or treat separatrix crossings.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- Subtracting the first-order correction bounds the action drift over a fixed
interval in slow time. The constants `B` and `M` respectively bound the correction and its
directional derivative along the slow part of the velocity. -/
theorem adiabatic_action_drift
    (z : ℝ → ℝ × ℝ × ℝ) (f g : ℝ × ℝ × ℝ → ℝ) (ω : ℝ × ℝ → ℝ)
    (Q : ℝ × ℝ × ℝ → ℝ) (DQ : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ))
    {ε T B M t : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (ht : t ∈ Icc 0 (T / ε))
    (hFlow : ∀ u ∈ Icc 0 t, HasDerivAt z
      (ε * f (z u), ω ((z u).1, (z u).2.2) + ε * g (z u), ε) u)
    (hQ : ∀ u ∈ Icc 0 t, HasFDerivAt Q (DQ (z u)) (z u))
    (hFast : ∀ u ∈ Icc 0 t, DQ (z u) (0, ω ((z u).1, (z u).2.2), 0) = f (z u))
    (hSize : ∀ u ∈ Icc 0 t, |Q (z u)| ≤ B)
    (hSlow : ∀ u ∈ Icc 0 t, |DQ (z u) (f (z u), g (z u), 1)| ≤ M) :
    |(z t).1 - (z 0).1| ≤ ε * (2 * B + M * T) := by
  sorry

end Coelestis.ClassicalMechanics

/-!
## CM-23 · The first-order adiabatic corrector `Q = −K/ω` solves the homological equation

**Theory.** Adiabatic invariance of the action for a slowly varying one-degree-of-freedom
system: for `H₀(I, s) + ε K(I, θ, s)` with slow time `s = ε t`, the action changes by `O(ε)`
up to times `T/ε`.

**What changes against CM-23.1 (`adiabatic_action_drift`).** There a differentiable corrector
`Q` with derivative `DQ` solving the first-order (homological) equation `ω ∂θ Q = f` is
supplied by hypothesis (`hQ`, `hFast`). Here the corrector is *constructed* from the
perturbation: with `f = −∂θ K` and frequency `ω(I, s) ≠ 0` independent of the angle,
`Q = −K/ω`, its Fréchet derivative is computed (`hasFDerivAt_adiabaticCorrector`) and it
solves `DQ (0, ω, 0) = f` (`adiabaticCorrector_homological`). The drift bound then holds with
only the size bounds on this explicit `Q` and its slow derivative remaining as hypotheses
(`adiabatic_action_drift_of_perturbation`).

**Setting.** Coordinates `(I, θ, s)` on `ℝ × ℝ × ℝ` (lifted angle), a perturbation `K` with
Fréchet derivative `DK`, a frequency `ω` of `(I, s)` with derivative `Dω` and no zero. The
velocities are `I' = ε f`, `θ' = ω + ε ∂I K`, `s' = ε`.

**Proof sketch.** Chain, inverse and product rules give `DQ`. Along `(0, ω, 0)` the slow
projection `(I, s)` vanishes, so the derivative of `1/ω` drops out and
`DQ (0, ω, 0) = −ω⁻¹ · ω ∂θ K = f`. Then apply `adiabatic_action_drift`.

Not covered: bounds on `Q` and its slow derivative from periodicity and compactness (a
2π-periodic `K` on a compact slow range would give them), the action-angle chart itself, and
separatrix crossing.

Catalogue id: CM-23. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- The slow projection `(I, θ, s) ↦ (I, s)`. -/
noncomputable def adiabaticSlowProjection : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The action forcing `f = −∂θ K`. -/
noncomputable def adiabaticForcing (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ))
    (x : ℝ × ℝ × ℝ) : ℝ :=
  -(DK x (0, 1, 0))

/-- The first-order frequency shift `g = ∂I K`. -/
noncomputable def adiabaticFrequencyShift (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ))
    (x : ℝ × ℝ × ℝ) : ℝ :=
  DK x (1, 0, 0)

/-- The first-order corrector `Q = −K/ω`. -/
noncomputable def adiabaticCorrector (K : ℝ × ℝ × ℝ → ℝ) (ω : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ × ℝ) : ℝ :=
  -(K x * (ω (x.1, x.2.2))⁻¹)

/-- The Fréchet derivative of `Q = −K/ω` from the derivatives of `K` and `ω`. -/
noncomputable def adiabaticCorrectorDeriv (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  -(K x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(ω (x.1, x.2.2) ^ 2)⁻¹)).comp
      ((Dω (x.1, x.2.2)).comp adiabaticSlowProjection)) +
    (ω (x.1, x.2.2))⁻¹ • DK x)

/-- `Q = −K/ω` has the derivative `adiabaticCorrectorDeriv`. -/
theorem hasFDerivAt_adiabaticCorrector (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hK : ∀ x, HasFDerivAt K (DK x) x) (hω : ∀ y, HasFDerivAt ω (Dω y) y)
    (hω0 : ∀ y, ω y ≠ 0) (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (adiabaticCorrector K ω) (adiabaticCorrectorDeriv K DK ω Dω x) x := by
  sorry


/-- **Homological equation.** `Q = −K/ω` solves `DQ (0, ω, 0) = f = −∂θ K`. -/
theorem adiabaticCorrector_homological (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (hω0 : ∀ y, ω y ≠ 0) (x : ℝ × ℝ × ℝ) :
    adiabaticCorrectorDeriv K DK ω Dω x (0, ω (x.1, x.2.2), 0) = adiabaticForcing DK x := by
  sorry


/-- **First-order adiabatic drift with the constructed corrector.** Along the perturbed flow,
with `Q = −K/ω` bounded by `B` and its slow derivative bounded by `M` on the trajectory, the
action drifts by at most `ε (2B + M T)` up to time `T/ε`. -/
theorem adiabatic_action_drift_of_perturbation
    (z : ℝ → ℝ × ℝ × ℝ) (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    {ε T B M t : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (ht : t ∈ Icc 0 (T / ε))
    (hK : ∀ x, HasFDerivAt K (DK x) x) (hω : ∀ y, HasFDerivAt ω (Dω y) y)
    (hω0 : ∀ y, ω y ≠ 0)
    (hFlow : ∀ u ∈ Icc 0 t, HasDerivAt z
      (ε * adiabaticForcing DK (z u),
        ω ((z u).1, (z u).2.2) + ε * adiabaticFrequencyShift DK (z u), ε) u)
    (hSize : ∀ u ∈ Icc 0 t, |adiabaticCorrector K ω (z u)| ≤ B)
    (hSlow : ∀ u ∈ Icc 0 t, |adiabaticCorrectorDeriv K DK ω Dω (z u)
      (adiabaticForcing DK (z u), adiabaticFrequencyShift DK (z u), 1)| ≤ M) :
    |(z t).1 - (z 0).1| ≤ ε * (2 * B + M * T) := by
  sorry


end Coelestis.ClassicalMechanics

/-!
## CM-23 · Periodic perturbation: the corrector bounds from compactness (CM-23.4)

**What changes against CM-23.3.** There the bounds `|Q| ≤ B` and `|DQ (f, g, 1)| ≤ M` on the
constructed corrector `Q = −K/ω` along the trajectory are hypotheses (`hSize`, `hSlow`). Here
they are derived. If `K` is `2π`-periodic in the angle with continuous derivative `DK`, and
`ω` is nonvanishing with continuous derivative `Dω`, then for every compact slow range `S` of
`(I, s)` there are constants `B` and `M`, fixed before the rate `ε`, the time horizon and the
trajectory, such that every trajectory whose slow projection stays in `S` up to time
`t ≤ T/ε` drifts by at most `ε (2B + M T)`. This is the uniform `O(ε)` statement.

**Proof sketch.** Periodicity of `K` gives periodicity of `DK` by uniqueness of the derivative.
Every point then has a representative with angle in `[0, 2π)` on which `Q` and `DQ (f, g, 1)`
take the same values. These representatives lie in the compact image of `S × [0, 2π]`, where
the continuous functions `Q` and `DQ (f, g, 1)` are bounded. Then apply CM-23.3.

Not covered: that the trajectory stays in the slow range `S` (confinement to the chart is
still a hypothesis), the action-angle chart itself, and separatrix crossing.

Catalogue id: CM-23. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- A perturbation `2π`-periodic in the angle has a `2π`-periodic derivative. -/
theorem adiabaticPerturbationDeriv_periodic (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (hK : ∀ x, HasFDerivAt K (DK x) x)
    (hPeriodic : ∀ I θ s, K (I, θ + 2 * Real.pi, s) = K (I, θ, s)) (I θ s : ℝ) :
    DK (I, θ + 2 * Real.pi, s) = DK (I, θ, s) := by
  sorry

/-- Angle reduction: every point has a representative with angle in `[0, 2π)` on which the
perturbation and its derivative take the same values. -/
theorem adiabaticPerturbation_reduce (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (hK : ∀ x, HasFDerivAt K (DK x) x)
    (hPeriodic : ∀ I θ s, K (I, θ + 2 * Real.pi, s) = K (I, θ, s)) (x : ℝ × ℝ × ℝ) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), K (x.1, θ, x.2.2) = K x ∧ DK (x.1, θ, x.2.2) = DK x := by
  sorry

/-- The slow derivative of the corrector along `(f, g, 1)`, written out. -/
theorem adiabaticCorrectorDeriv_apply (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (x v : ℝ × ℝ × ℝ) :
    adiabaticCorrectorDeriv K DK ω Dω x v =
      -(K x * (Dω (x.1, x.2.2) (v.1, v.2.2) * -(ω (x.1, x.2.2) ^ 2)⁻¹) +
        (ω (x.1, x.2.2))⁻¹ * DK x v) := by
  sorry

/-- **First-order adiabatic invariance with periodic perturbation (CM-23.4).** For
`H₀(I, s) + ε K(I, θ, s)` with `K` continuously differentiable and `2π`-periodic in the angle,
and a continuously differentiable nonvanishing frequency `ω(I, s)`, there are constants
`B` and `M`, depending only on `K`, `ω` and a compact slow range `S`, such that every
trajectory of the perturbed flow whose slow projection `(I, s)` stays in `S` up to time
`t ≤ T/ε` has action drift at most `ε (2B + M T)`. -/
theorem adiabatic_action_drift_of_periodic_perturbation (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hK : ∀ x, HasFDerivAt K (DK x) x) (hω : ∀ y, HasFDerivAt ω (Dω y) y)
    (hDKCont : Continuous DK) (hDωCont : Continuous Dω) (hω0 : ∀ y, ω y ≠ 0)
    (hPeriodic : ∀ I θ s, K (I, θ + 2 * Real.pi, s) = K (I, θ, s))
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    ∃ B M : ℝ, 0 ≤ M ∧ ∀ (z : ℝ → ℝ × ℝ × ℝ) (ε T t : ℝ), 0 < ε → t ∈ Icc 0 (T / ε) →
      (∀ u ∈ Icc 0 t, HasDerivAt z
        (ε * adiabaticForcing DK (z u),
          ω ((z u).1, (z u).2.2) + ε * adiabaticFrequencyShift DK (z u), ε) u) →
      (∀ u ∈ Icc 0 t, ((z u).1, (z u).2.2) ∈ S) →
      |(z t).1 - (z 0).1| ≤ ε * (2 * B + M * T) := by
  sorry

end Coelestis.ClassicalMechanics
