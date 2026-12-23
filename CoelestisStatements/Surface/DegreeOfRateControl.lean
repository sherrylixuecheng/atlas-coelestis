import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# SF-20 · Campbell's degree of rate control: sum rule and the serial catalytic cycle

**Theory.** For a catalytic mechanism with steps `i` and forward rate constants `kᵢ`, Campbell's
degree of rate control of step `i` is `X_i = (kᵢ / r) ∂r/∂kᵢ`, the derivative being taken with
the equilibrium constant of every step held fixed (so the reverse rate constant `kᵢ/Kᵢ` moves with
`kᵢ`). Multiplying every rate constant by the same factor `t` at fixed equilibrium constants only
rescales time, so the steady turnover rate is homogeneous of degree one in `k`; Euler's relation
then gives the sum rule `Σᵢ X_i = 1`. For an irreversible serial cycle the turnover is
`r = (Σᵢ 1/kᵢ)⁻¹` and `X_i = r/kᵢ`, the fraction of the cycle time spent waiting on step `i`.

**Setting and assumptions.** A finite set of steps; the turnover is a function `r` of the
vector of forward rate constants (equilibrium constants fixed and absorbed into `r`). Explicit
hypotheses: `r` is differentiable at `k`, `r k ≠ 0`, and uniform rescaling of all rate constants
rescales the rate (`hScale : ∀ t > 0, r (t • k) = t * r k`). For the serial cycle all `kᵢ > 0`.

**Version.** The sum rule for rate constants (Campbell 2001; the transition-state free-energy form
of Stegelmann, Andreasen and Campbell 2009 is the same derivative in logarithmic variables and is
not restated). The serial cycle is the irreversible version with first-order steps.

**Proof sketch.** Differentiate `t ↦ r (t • k)` at `t = 1` in two ways: by the chain rule it is
`Dr(k) k = Σᵢ kᵢ ∂r/∂kᵢ`, and by homogeneity it is `r k`. For the serial cycle the partial
derivative of `(Σ 1/kⱼ)⁻¹` in `kᵢ` is `r² / kᵢ²`.

**Not covered.** Degrees of thermodynamic rate control for intermediates, the free-energy
(`−RT ∂ ln r/∂G_i`) formulation, reversible serial cycles, and the derivation of the steady-state
rate from a microkinetic model (it is supplied as the function `r`).

Direction 23 (surface science and catalysis). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Campbell's degree of rate control of step `i`: `X_i = (kᵢ / r) ∂r/∂kᵢ`, with the partial
derivative realized as the Fréchet derivative of `r` at `k` along the `i`-th coordinate. -/
noncomputable def degreeOfRateControl (r : (ι → ℝ) → ℝ) (k : ι → ℝ) (i : ι) : ℝ :=
  k i / r k * fderiv ℝ r k (Pi.single i 1)

/-- Turnover of an irreversible serial catalytic cycle, `r = (Σᵢ 1/kᵢ)⁻¹`. -/
noncomputable def serialTurnover (k : ι → ℝ) : ℝ :=
  (∑ i, (k i)⁻¹)⁻¹

/-- **Sum rule for the degree of rate control.** If the turnover rate is differentiable and
nonzero at `k`, and uniformly rescaling all rate constants by `t > 0` rescales it by `t`, then
the degrees of rate control sum to one. -/
theorem degreeOfRateControl_sum (r : (ι → ℝ) → ℝ) (k : ι → ℝ) (hDiff : DifferentiableAt ℝ r k)
    (hRate : r k ≠ 0) (hScale : ∀ t : ℝ, 0 < t → r (t • k) = t * r k) :
    ∑ i, degreeOfRateControl r k i = 1 := by
  sorry

omit [DecidableEq ι] in
/-- The serial turnover is homogeneous of degree one in the rate constants. -/
theorem serialTurnover_smul (k : ι → ℝ) (t : ℝ) :
    serialTurnover (t • k) = t * serialTurnover k := by
  sorry

omit [DecidableEq ι] in
/-- The serial turnover is differentiable at positive rate constants. -/
theorem serialTurnover_differentiableAt [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i) :
    DifferentiableAt ℝ serialTurnover k := by
  sorry

/-- **Degree of rate control in a serial cycle.** For an irreversible serial catalytic cycle with
positive rate constants, `X_i = r / kᵢ`. -/
theorem serial_degreeOfRateControl [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i) (i : ι) :
    degreeOfRateControl serialTurnover k i = serialTurnover k / k i := by
  sorry

/-- **Serial cycle: degrees of rate control are positive and sum to one.** -/
theorem serial_degreeOfRateControl_pos_sum [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i) :
    (∀ i, 0 < degreeOfRateControl serialTurnover k i) ∧
      ∑ i, degreeOfRateControl serialTurnover k i = 1 := by
  sorry

end Coelestis.Surface
