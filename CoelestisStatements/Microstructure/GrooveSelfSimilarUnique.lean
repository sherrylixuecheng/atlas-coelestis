import CoelestisStatements.Microstructure.GrooveExistence
import CoelestisStatements.Microstructure.GrooveEnergyDifferentiation

/-!
# MK-22 · Self-similar t^(1/4) Mullins groove, unique in a finite-energy class

Setting: the small-slope surface-diffusion equation `h_t = -B h_xxxx` on the half-line
`x ≥ 0`, `B > 0`, flat initial surface, prescribed root slope `s`, zero root flux
(`h_xxx(0) = 0`) and decay at infinity (`GrooveSolution`).

Version: the linearized (small-slope, isotropic) groove of Mullins (1957). The groove
built in `GrooveExistence` from the biharmonic kernel is
`h(t,x) = (Bt)^(1/4) Y(x/(Bt)^(1/4))` with a C⁴ profile `Y` that solves
`4 Y'''' + Y - η Y' = 0`, has `Y'(0) = s`, `Y'''(0) = 0` and decays. Hence
`h(c⁴t, cx) = c h(t,x)`: width and depth grow as t^(1/4).

Uniqueness class (`GrooveEnergyClass`): a groove solution whose spatial derivatives of
order ≤ 3 decay at infinity, whose derivatives of order ≤ 4 are bounded, locally
uniformly in time, by one bounded integrable envelope on `x > 0`, and whose squared
spatial energy tends to zero as `t → 0⁺`. For two members the difference satisfies the
hypotheses of MK-44.2 (`groove_homogeneous_unique_of_dominated_time`), so they agree on
`t > 0, x > 0`. The constructed groove is a member: its profile and the first four
profile derivatives are `O((1 + η)⁻²)` because the kernel and its first two derivatives
are Schwartz functions.

Proof sketch: scaling `grooveScale B (c⁴t) = c · grooveScale B t`; Schwartz decay of the
kernel gives polynomial decay of `Y, …, Y''''` (the profile itself through the reduced
ODE `Y = ηY' - 4Y''''`); the envelope on the time ball `(t/2, 3t/2)` is
`A · (1 + |x|/L₂)⁻²`; the initial energy is at most `(L C)² ∫ (1+|x|)⁻²` once `L ≤ 1`.

Not covered: uniqueness outside the stated finite-energy class; the nonlinear
(large-slope) groove; evaporation-condensation (t^(1/2)) and volume-diffusion (t^(1/3))
grooving; anisotropic surface energy.
Catalogue ids: MK-22.2–MK-22.6. Written by Claude Opus 5.5 medium; MK-22.6 is a thin wrapper of
`groove_solution_exists` (`GrooveExistence`, GPT-6.2 Sol medium).
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Real Set Filter MeasureTheory
open scoped SchwartzMap Topology

/-- Finite-energy class in which the half-line groove problem is uniquely solvable:
decay of the derivatives of order ≤ 3, a bounded integrable envelope for the derivatives of
order ≤ 4 that is uniform on a time ball around each positive time, and vanishing initial
squared energy. -/
def GrooveEnergyClass (B slope : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  GrooveSolution B slope h ∧
  (∀ t > 0, ∀ k ≤ 3, Tendsto (iteratedDeriv k (h t)) atTop (𝓝 0)) ∧
  (∀ t > 0, ∃ δ, 0 < δ ∧ δ < t ∧ ∃ (b : ℝ → ℝ) (M : ℝ), IntegrableOn b (Ioi 0) ∧
    ∀ x > 0, b x ≤ M ∧ ∀ s ∈ Metric.ball t δ, ∀ k ≤ 4, |iteratedDeriv k (h s) x| ≤ b x) ∧
  Tendsto (fun t => ∫ x in Ioi 0, h t x ^ 2) (𝓝[>] 0) (𝓝 0)

/-- The kernel-built groove is invariant under the surface-diffusion scaling `(t, x) ↦ (c⁴t, cx)`. -/
theorem groove_from_kernel_self_similar (K : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) (s c t x : ℝ)
    (hc : 0 < c) (ht : 0 ≤ t) :
    grooveFromKernel K B s (c ^ 4 * t) (c * x) = c * grooveFromKernel K B s t x := by
  sorry

/-- Two members of the finite-energy class with the same data agree at positive times. -/
theorem groove_energy_class_unique {B slope : ℝ} (hB : 0 ≤ B) {g h : ℝ → ℝ → ℝ}
    (hg : GrooveEnergyClass B slope g) (hh : GrooveEnergyClass B slope h) :
    ∀ t > 0, ∀ x > 0, g t x = h t x := by
  sorry

/-- MK-22 headline. For every `B > 0` and root slope `s` there is a groove solution of the
finite-energy class that is self-similar, `h(t,x) = (Bt)^(1/4) Y(x/(Bt)^(1/4))` with a decaying
C⁴ profile solving `4 Y'''' + Y - η Y' = 0`, `Y'(0) = s`, `Y'''(0) = 0`; it is invariant under
the scaling `(t, x) ↦ (c⁴t, cx)`, so width and depth grow as t^(1/4); and it is the only
solution in the class. -/
theorem groove_self_similar_unique {B : ℝ} (hB : 0 < B) (s : ℝ) :
    ∃ h : ℝ → ℝ → ℝ, GrooveEnergyClass B s h ∧
      (∃ Y : ℝ → ℝ, ContDiff ℝ 4 Y ∧ deriv Y 0 = s ∧ iteratedDeriv 3 Y 0 = 0 ∧
        Tendsto Y atTop (𝓝 0) ∧ (∀ η, 4 * iteratedDeriv 4 Y η + Y η - η * deriv Y η = 0) ∧
        ∀ t x, h t x = (B * t) ^ (1 / 4 : ℝ) * Y (x / (B * t) ^ (1 / 4 : ℝ))) ∧
      (∀ c > 0, ∀ t > 0, ∀ x, h (c ^ 4 * t) (c * x) = c * h t x) ∧
      ∀ g, GrooveEnergyClass B s g → ∀ t > 0, ∀ x > 0, g t x = h t x := by
  sorry

/-- Every member of the finite-energy class is self-similar: width and depth scale as t^(1/4). -/
theorem groove_energy_class_self_similar {B s : ℝ} (hB : 0 < B) {g : ℝ → ℝ → ℝ}
    (hg : GrooveEnergyClass B s g) (c t x : ℝ) (hc : 0 < c) (ht : 0 < t) (hx : 0 < x) :
    g (c ^ 4 * t) (c * x) = c * g t x := by
  sorry

/-- MK-22.6. For every `B > 0` and every root slope `s` the linearized half-line groove problem
has a solution (`GrooveSolution`). Wrapper of `groove_solution_exists` (`GrooveExistence`,
proof by GPT-6.2 Sol medium), formerly MK-22.1. -/
theorem gsu_groove_solution_exists {B : ℝ} (hB : 0 < B) (s : ℝ) :
    ∃ h : ℝ → ℝ → ℝ, GrooveSolution B s h := by
  sorry

end Coelestis.Microstructure
