import Mathlib

/-!
# QA-07 · Levinson count with a threshold zero of any order (partial waves `ℓ ≥ 1`)

**Theory.** Levinson's theorem for the `ℓ`-th partial wave of a real short-range potential reads
`δ_ℓ(0) - δ_ℓ(∞) = π (N_ℓ + ½·[zero-energy half-bound state])`, where the half-bound-state term
can occur only for `ℓ = 0`; for `ℓ ≥ 1` a zero-energy solution is normalisable and counts as a
bound state (Poliatzky, arXiv:hep-th/9304008, §4.1, Eqs. (69)–(72)). In terms of the Jost
function `F_ℓ(k)`, the whole difference is a winding count of `F_ℓ` along the real axis, and the
threshold enters only through the **order of the zero of `F_ℓ` at `k = 0`**: order `1` for an
s-wave half-bound state, order `2` for a zero-energy bound state with `ℓ ≥ 1`, order `0` without a
zero-energy solution. This module proves the counting step for an arbitrary threshold order.

**Setting and assumptions** (all explicit hypotheses of `levinson_count_threshold_order`).
`F = k^m G` with `G` entire and `G(0) ≠ 0` (zero of exact order `m` at threshold);
reflection symmetry `F(-k) = conj F(k)` on the real axis (real potential);
`F → -1` as `|k| → ∞` in the closed upper half-plane (the normalisation of the free Jost
function used in QA-43/QA-07); finitely many zeros in the open upper half-plane, all simple;
no zero on the positive real axis.

**Conclusion.** For every continuous argument `θ` of `F` on `(0, ∞)`, `θ` has limits at `0+` and
`+∞`, and `θ(∞) - θ(0+) = π (N + m/2)` with `N` the number of zeros in the open upper half-plane.
With the phase shift `δ = -θ` (up to an additive constant), `δ(0) - δ(∞) = π (N + m/2)`.
`levinson_count_even_threshold` specialises to `m ∈ {0, 2}`, the `ℓ ≥ 1` case: then
`θ(∞) - θ(0+) = π · #{zeros in the closed upper half-plane}`, i.e. a zero-energy state counts
as one bound state and there is no half-integer term.

**Proof sketch.** `P(k) = G(k) (k + i)^m` is entire, satisfies the same symmetry (the identity
extends to `k = 0` by continuity), tends to `-1`, has the same zeros as `F` in the open upper
half-plane, all simple, and `P(0) ≠ 0`. The winding count without threshold zero (the argument of
`JostLevinson`, reproduced here because its lemmas are private there) applies to `P` with the
continuous argument `θ + m · arg(k + i)`. Since `arg(k + i)` runs from `π/2` to `0`, this adds
`m π/2`.

**Not covered.** The construction of the `ℓ ≥ 1` Jost function itself for a compactly supported
potential and the proof that it has the listed properties (entire, high-energy limit, simple
bound-state zeros, threshold zero of order `0` or `2`). These are the remaining QA-07 work for
higher partial waves. Potentials without compact support; complex potentials.

Statement file (proofs are `sorry`). Catalogue: partial QA-07 (proposed QA-07.6, QA-07.7). Written by Claude Opus 5.5 medium; the
private winding-count lemmas are copied from `AdvancedQuantum.JostLevinson` (same writer).
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- **Levinson count with a threshold zero of order `m`.** Let `F = k^m G` with `G` entire and
`G(0) ≠ 0`, `F(-k) = conj F(k)` on the real axis, `F → -1` at infinity in the closed upper
half-plane, finitely many zeros in the open upper half-plane, all simple, and no zero on the
positive real axis. Then any continuous argument `θ` of `F` on `(0, ∞)` has limits at `0+` and
`+∞`, and `θ(∞) - θ(0+) = π (N + m/2)`, `N` the number of zeros in the open upper half-plane. -/
theorem levinson_count_threshold_order (F G : ℂ → ℂ) (m : ℕ) (hG : Differentiable ℂ G)
    (hFG : ∀ k, F k = k ^ m * G k) (hG0 : G 0 ≠ 0)
    (hsym : ∀ k : ℝ, F (-(k : ℂ)) = conj (F k))
    (hlim : Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 < k.im ∧ F k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → F k = 0 → deriv F k ≠ 0)
    (hreal : ∀ k : ℝ, 0 < k → F k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → F k = ‖F k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ F k = 0} : ℝ) + m / 2) := by
  sorry

/-- **Levinson count for an even threshold (partial waves `ℓ ≥ 1`).** Under the hypotheses of
`levinson_count_threshold_order` with threshold order `m = 0` (no zero-energy solution) or `m = 2`
(a zero-energy bound state, the `ℓ ≥ 1` threshold behaviour), any continuous argument `θ` of `F`
on `(0, ∞)` satisfies `θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F k = 0}`: a zero-energy state counts
as a bound state and there is no half-integer term. -/
theorem levinson_count_even_threshold (F G : ℂ → ℂ) (m : ℕ) (hm : m = 0 ∨ m = 2)
    (hG : Differentiable ℂ G) (hFG : ∀ k, F k = k ^ m * G k) (hG0 : G 0 ≠ 0)
    (hsym : ∀ k : ℝ, F (-(k : ℂ)) = conj (F k))
    (hlim : Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)))
    (hfin : Set.Finite {k : ℂ | 0 < k.im ∧ F k = 0})
    (hsimple : ∀ k : ℂ, 0 < k.im → F k = 0 → deriv F k ≠ 0)
    (hreal : ∀ k : ℝ, 0 < k → F k ≠ 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → F k = ‖F k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ F k = 0} : ℝ) := by
  sorry

/-- A continuous function on the positive real axis without zeros there has a continuous argument. -/
theorem exists_continuous_arg_Ioi (F : ℂ → ℂ) (hc : ContinuousOn (fun k : ℝ => F k) (Ioi 0))
    (hne : ∀ k : ℝ, 0 < k → F k ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧ ∀ k : ℝ, 0 < k → F k = ‖F k‖ * exp (θ k * I) := by
  sorry

end Coelestis.AdvancedQuantum
