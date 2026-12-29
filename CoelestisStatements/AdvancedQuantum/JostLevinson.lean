import CoelestisStatements.AdvancedQuantum.JostBoundStateSimple
import CoelestisStatements.AdvancedQuantum.JostHighEnergy
import CoelestisStatements.AdvancedQuantum.JostThresholdSimple
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex

/-!
# QA-07 · Levinson's theorem for compactly supported s-wave potentials

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a real potential
supported in `[0, R]`, let `F(k)` be the Jost function of QA-43 (normalised so that the free Jost
function is `-1`). Let `θ` be any continuous argument of `F` on `(0, ∞)`, i.e.
`F(k) = |F(k)| e^{iθ(k)}`; up to sign and an additive constant this is the phase shift. Then `θ`
has limits at `0+` and at `+∞`, and
`θ(∞) - θ(0+) = π (N + ε/2)`,
where `N` is the number of zeros of `F` in the open upper half-plane (the bound states) and
`ε = 1` if `F(0) = 0` (a zero-energy resonance) and `ε = 0` otherwise. With the phase shift
`δ = -θ` this is Levinson's theorem `δ(0) - δ(∞) = π (N + ½·[F(0) = 0])`. A continuous argument
exists (`jostFunction_continuous_arg_exists`).

**Setting and assumptions.** `0 ≤ R`; `V : ℝ → ℂ` continuous and real-valued on `[0, R]`; values
outside `[0, R]` are not used. This is the compactly supported, s-wave, labelled version of
Levinson's theorem.

**Proof sketch.** No contour integral is used. Let `s` be the finite zero set of `F` in the closed
upper half-plane (QA-44 and `F ≠ 0` on the real axis away from `0`), `m = #s`, and
`H(k) = -F(k) (k + i)^m / ∏_{w ∈ s} (k - w)`, extended at each `w ∈ s` by the derivative of `F`.
Every zero is simple (QA-44.6–.9, QA-63), so `H` is continuous and nonvanishing on the closed
upper half-plane, and `H → 1` at infinity (`JostHighEnergy`). The closed half-plane is convex,
hence simply connected, so `H = exp L` with `L` continuous (covering-space lifting for `exp`).
Near infinity `L - Log H` is a constant in `2πiℤ` on a connected set, so `Im L` has the same
limit at `+∞` and `-∞` along the real axis. Comparing `Im L` with `θ`, the reflection symmetry
`F(-k) = conj F(k)` and explicit limits of `arg(k + i) - arg(k - w)` give the count: each `w` in
the open upper half-plane contributes `2π` and `w = 0` contributes `π` to `2(θ(∞) - θ(0+))`.

**Results.**
* `jostFunction_continuous_arg_exists`: a continuous argument of `F` on `(0, ∞)` exists.
* `jostFunction_levinson`: the Levinson count above.

**Not covered.** Potentials without compact support; higher partial waves; complex potentials.

Catalogue: partial QA-07, built on QA-43, QA-44 (with QA-44.6–.9 proposed), QA-63.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- A continuous argument of the Jost function on `(0, ∞)` exists, for a real potential. -/
theorem jostFunction_continuous_arg_exists (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
      ∀ k : ℝ, 0 < k → jostFunction R V k = ‖jostFunction R V k‖ * exp (θ k * I) := by
  sorry

/-- **Levinson's theorem** for a real continuous potential supported in `[0, R]` (s-wave). For
any continuous argument `θ` of the Jost function on `(0, ∞)`, `θ` has limits at `0+` and `+∞`
and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`, with `N` the number of zeros of `F` in the open
upper half-plane (bound states). -/
theorem jostFunction_levinson (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (θ : ℝ → ℝ)
    (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunction R V k = ‖jostFunction R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunction R V k = 0} : ℝ) +
        (if jostFunction R V 0 = 0 then 1 / 2 else 0)) := by
  sorry

end Coelestis.AdvancedQuantum
