import CoelestisStatements.AdvancedQuantum.JostExponentialDecay
import CoelestisStatements.AdvancedQuantum.JostBoundStateSimple
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# QA-07 · Levinson's theorem for exponentially decaying s-wave potentials

**Theory.** For the s-wave radial equation `-φ'' + V φ = k² φ` on `[0, ∞)` with a real potential
that decays exponentially, `|V(r)| ≤ C e^{-μ r}` with `μ > 0`, let `F = jostFunctionInf V` be the
Jost function of `JostExponentialDecay` (the limit of the cut-off Jost functions, normalised so
that the free Jost function is `-1`). Then:
* every zero of `F` with `Im k > 0` is `iκ` with `κ² ≤ M` for any bound `M ≥ -V` (bound states),
  and it is simple;
* the regular solution at a zero `iκ`, `κ ≥ 0`, decays like `e^{-κ r}` (normalisable bound state;
  bounded half-bound state at `κ = 0`);
* a threshold zero `F(0) = 0` is simple (complex `V` allowed);
* `F` has finitely many zeros in the closed upper half-plane;
* **Levinson's theorem**: for any continuous argument `θ` of `F` on `(0, ∞)`, `θ` has limits at
  `0+` and `+∞` and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`, `N` the number of zeros in the open
  upper half-plane. With the phase shift `δ = -θ` this is `δ(0) - δ(∞) = π (N + ½·[F(0) = 0])`.

**Setting and assumptions** (explicit hypotheses): `V : ℝ → ℂ` continuous on `[0, ∞)`,
`‖V r‖ ≤ C e^{-μ r}` for `r ≥ 0`, `0 < μ`, and (except for the threshold result and finiteness)
`Im V = 0` on `[0, ∞)`. s-wave only.

**Proof sketch.**
* Zeros on the imaginary axis (Hurwitz, existence half): the cut-off Jost functions `F_R` converge
  uniformly on a small closed disc around a zero `k₀` of `F` on whose boundary `F ≠ 0` (isolated
  zeros; `F ≢ 0` because `F → -1`). If `F_R` had no zero in the disc, the maximum modulus principle
  for `1/F_R` would give `|F_R(k₀)| ≥ min_{∂D}|F|/2`, contradicting `F_R(k₀) → 0`. The zeros of
  `F_R` in the upper half-plane are `iκ` with `κ² < M` (QA-44); letting the disc shrink gives
  `Re k₀ = 0` and `(Im k₀)² ≤ M`.
* Decay at a zero `iκ`: `F_t(iκ) = F_t - F = ∫_t^∞ e^{-κ s} V φ`, and
  `(e^{κ r} φ)' = -e^{2κ r} F_r(iκ)`. A bound `|φ| ≤ A e^{a r}` with `a < κ + μ` therefore improves
  to `|φ| ≤ A' e^{max(a - μ/2, -κ) r}`; starting from Gronwall's `|φ| ≤ r e^{κ r} K`, finitely many
  steps give `|φ| ≤ A e^{-κ r}`.
* Derivative identity for the cut-off Jost function at any `k` (energy Wronskian):
  `φ(R) e^{-ikR} (F_R'(k) - iR F_R(k)) = e^{-ikR} F_R(k) ∂ₖφ(R) + i φ(R)² + 2k ∫₀ᴿ φ²`.
* Simplicity at `iκ`, `κ > 0`: if `F'(iκ) = 0`, then `F_R'(iκ) → 0` (Weierstrass), and with the
  decay, `|F_R(iκ)| ≤ c e^{-(2κ+μ)R}` and the Cauchy estimate for `∂ₖφ(R)`, the identity forces
  `∫₀ᴿ φ² → 0`; but `∫₀¹ φ² > 0`.
* Threshold: if `F(0) = F'(0) = 0`, the identity at `k = 0` gives `φ(0, R) → 0`; then
  `φ(r) = -∫_r^∞ φ'` with `|φ'(t)| = |F_t(0)| ≤ C sup|φ| e^{-μ t}/μ` forces `φ = 0` on `[r₁, ∞)`,
  contradicting uniqueness for the radial equation.
* Finiteness: the zeros in the closed upper half-plane lie in a compact set inside the strip of
  analyticity; an accumulation point would force `F ≡ 0`.
* Count: the round-2 winding argument (`JostLevinson`), copied here with differentiability required
  only on the closed upper half-plane.

**Not covered.** Higher partial waves for non-compact potentials; potentials with only
`∫ r|V| < ∞` (no exponential decay); the Jost solution `f(k, r)` itself; the phase shift read off
the wave function (the compact-support version is QA-07.5).

Catalogue: QA-07.27–QA-07.31 (drafts). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- **Bound states on the imaginary axis.** For a real potential with `|V(r)| ≤ C e^{-μ r}`, every
zero `k` of the Jost function with `Im k > 0` has `Re k = 0`, and `(Im k)² ≤ M` for every `M` with
`-V ≤ M` on `[0, ∞)`. -/
theorem jostFunctionInf_upper_zero_eq (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (M : ℝ) (hM : ∀ r, 0 ≤ r → -(V r).re ≤ M)
    (k : ℂ) (hk : 0 < k.im) (hZero : jostFunctionInf V k = 0) :
    k.re = 0 ∧ k.im ^ 2 ≤ M := by
  sorry

/-- **Decay at a zero on the imaginary axis.** If `F(iκ) = 0` with `κ ≥ 0`, the regular solution
of every cut-off obeys `|φ(iκ, s)| ≤ A e^{-κ s}` on `[0, R]`, with `A` independent of `R`: the
bound state is normalisable (`κ > 0`), and the threshold solution is bounded (`κ = 0`). -/
theorem regularSolution_bound_state_decay (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hZero : jostFunctionInf V (I * κ) = 0) :
    ∃ A : ℝ, ∀ R s, 0 ≤ s → s ≤ R →
      ‖regularSolution R V (I * κ) s‖ ≤ A * Real.exp (-(κ * s)) := by
  sorry

/-- For every `k` (complex potential):
`φ(k,R) e^{-ikR} (F_R'(k) - iR F_R(k)) = e^{-ikR} F_R(k) ∂ₖφ(k,R) + i φ(k,R)² + 2k ∫₀ᴿ φ(k,r)² dr`.
At a zero of `F_R` this is the derivative formula of `JostBoundStateSimple`. -/
theorem jostFunction_deriv_identity (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    regularSolution R V k R * exp (-(I * k * R)) *
        (deriv (jostFunction R V) k - I * R * jostFunction R V k) =
      exp (-(I * k * R)) * jostFunction R V k * deriv (fun q => regularSolution R V q R) k +
        I * regularSolution R V k R ^ 2 +
          2 * k * ∫ r in (0 : ℝ)..R, regularSolution R V k r ^ 2 := by
  sorry

/-- **Bound states are simple zeros.** For a real potential with `|V(r)| ≤ C e^{-μ r}`, a zero of
the Jost function at `k = iκ`, `κ > 0`, is simple: `F'(iκ) ≠ 0`. -/
theorem jostFunctionInf_bound_state_simple (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (κ : ℝ) (hκ : 0 < κ)
    (hZero : jostFunctionInf V (I * κ) = 0) :
    deriv (jostFunctionInf V) (I * κ) ≠ 0 := by
  sorry

/-- **Threshold.** For a (possibly complex) potential with `|V(r)| ≤ C e^{-μ r}`, a zero of the
Jost function at `k = 0` is simple: `F'(0) ≠ 0`. -/
theorem jostFunctionInf_threshold_simple (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hZero : jostFunctionInf V 0 = 0) :
    deriv (jostFunctionInf V) 0 ≠ 0 := by
  sorry

/-- **Finiteness.** For a (possibly complex) potential with `|V(r)| ≤ C e^{-μ r}`, the Jost
function has finitely many zeros in the closed upper half-plane. -/
theorem jostFunctionInf_zeros_finite (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    Set.Finite {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} := by
  sorry

/-- A continuous argument of the Jost function on `(0, ∞)` exists (real potential with
`|V(r)| ≤ C e^{-μ r}`). -/
theorem jostFunctionInf_continuous_arg_exists (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
      ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I) := by
  sorry

/-- **Levinson's theorem** for a real potential continuous on `[0, ∞)` with
`|V(r)| ≤ C e^{-μ r}`, `μ > 0` (s-wave). For any continuous argument `θ` of the Jost function on
`(0, ∞)`, `θ` has limits at `0+` and `+∞` and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`, with `N` the
number of zeros of `F` in the open upper half-plane (bound states). -/
theorem jostFunctionInf_levinson (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf V k = 0} : ℝ) +
        (if jostFunctionInf V 0 = 0 then 1 / 2 else 0)) := by
  sorry

end Coelestis.AdvancedQuantum
