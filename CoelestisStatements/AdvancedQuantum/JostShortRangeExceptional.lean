import CoelestisStatements.AdvancedQuantum.JostShortRangeLevinson

/-!
# QA-07 · Levinson's theorem for short-range s-wave potentials: the exceptional case

**Theory.** For the s-wave radial equation `-φ'' + V φ = k² φ` on `[0, ∞)` with a real potential,
continuous on `[0, ∞)`, with `∫₀^∞ r |V(r)| dr < ∞` and `∫₀^∞ r² |V(r)| dr < ∞`, let
`F = jostFunctionInf V` (normalised so that the free Jost function is `-1`). Then:
* (complex `V` allowed) `(F(k) - F(0))/k → -i ∫₀^∞ s V(s) φ(0, s) ds` as `k → 0` within the
  closed upper half-plane, where `φ(0, ·)` is the zero-energy regular solution;
* if `F(0) = 0` (zero-energy resonance, half-bound state), that moment is nonzero, so
  `F(k) ~ c k` with `c ≠ 0`;
* the zeros of `F` in the closed upper half-plane are finite (exceptional case included);
* **Levinson's theorem**: for any continuous argument `θ` of `F` on `(0, ∞)`, `θ` has limits at
  `0+` and `+∞` and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`; in the exceptional case
  `θ(∞) - θ(0+) = π (N + 1/2)`. With the phase shift `δ = -θ` this is
  `δ(0) - δ(∞) = π (N + 1/2)`, matching Aktosun–Weder, arXiv:1206.2986, Theorem 9.3,
  eq. (9.16) `δ_S(0+) = π(𝒩 + μ/2)` with `δ_S(+∞) = 0` and, in the scalar case, `μ = 1` in the
  exceptional case (read in the ar5iv HTML version on 2026-12-28).

**Setting and assumptions** (explicit hypotheses): `V : ℝ → ℂ` continuous on `[0, ∞)`,
`IntegrableOn (fun r => r * ‖V r‖) (Ioi 0)`, and the **extra second-moment hypothesis**
`IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0)`; `Im V = 0` for finiteness and the count.
s-wave only. The source (Aktosun–Weder, Corollary 6.2, `det J(k) = c₁ k^μ [1 + o(1)]` under
`∫ (1 + x)|V| < ∞`) needs only the first moment; the second moment is added here because it
makes `k ↦ e^{iks} φ(k, s)` uniformly Lipschitz with constant `O(s²)`, which gives the
threshold slope by dominated convergence. The first-moment-only exceptional case is not covered.

**Proof sketch.**
* `F(k) = -1 - ∫₀^∞ e^{iks} V(s) φ(k, s) ds` on `Im k ≥ 0` (limit of the cut-off identity).
* Cauchy estimate on the circle of radius `1/s` with the Gronwall bound
  `|φ(z, s)| ≤ s e^{|Im z| s} e^P` gives `|∂ₖ(e^{iks} φ(k, s))| ≤ e^{2+P} s²` on `Im k ≥ 0`, hence
  `|h_s(k) - h_s(0)| ≤ e^{2+P} s² |k|`; dominated convergence (dominant `s²|V|`) and the evenness
  of `φ` in `k` give the threshold slope `-i ∫ s V φ(0, s)`.
* If `F(0) = 0` and the moment vanished: `∫ V φ₀ = -1` and `R φ₀'(R) - φ₀(R) = ∫₀ᴿ s V φ₀`
  give `φ₀(R) = ∫_R^∞ (s - R) V φ₀`, so `|φ₀(R)| ≤ ∫_R^∞ s|V||φ₀|`. This bounds `φ₀` by
  `e^P ∫ s²|V|`, then halves the bound on `[r₁, ∞)` with `∫_{r₁}^∞ s|V| ≤ 1/2`, so `φ₀ = 0`
  there, contradicting uniqueness for the radial equation.
* Finiteness: an accumulation point of zeros is a zero; not in the open half-plane (identity
  theorem), not real nonzero (QA-07.36), and not `0`, where `F(k)/k → c ≠ 0`.
* Count: the round-11 winding argument, with the factor of `H` at a threshold zero defined by the
  limit `c` of `F(k)/k` instead of `F'(0)` (no differentiability at `0` is needed).

**Not covered.** The exceptional case under the first moment alone; Bargmann's bound; higher
partial waves; the Jost solution `f(k, r)` itself.

Catalogue: QA-07.41–QA-07.43 (drafts). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum
/-- **Threshold slope** for `∫ r|V| < ∞` and `∫ r²|V| < ∞`: as `k → 0` in the closed upper
half-plane, `(F(k) - F(0))/k → -i ∫₀^∞ s V(s) φ(0, s) ds`, where `φ(0, s)` is the zero-energy
regular solution (`regularSolution s V 0 s` needs no cut-off beyond `s`). Complex `V` allowed. -/
theorem jostFunctionInf_threshold_slope_shortRange (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0)) :
    Tendsto (fun k => (jostFunctionInf V k - jostFunctionInf V 0) / k)
      (𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0)
      (𝓝 (-I * ∫ s in Ioi (0 : ℝ), (s : ℂ) * V s * regularSolution s V 0 s)) := by
  sorry

/-- **Threshold slope is nonzero at a zero-energy resonance.** If `F(0) = 0` (with
`∫ r|V| < ∞`, `∫ r²|V| < ∞`, complex `V` allowed), then `∫₀^∞ s V(s) φ(0, s) ds ≠ 0`. -/
theorem jostFunctionInf_threshold_moment_ne_zero_shortRange (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hZero : jostFunctionInf V 0 = 0) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) * V s * regularSolution s V 0 s) ≠ 0 := by
  sorry

/-- **Threshold behaviour at a zero-energy resonance.** For `∫ r|V| < ∞`, `∫ r²|V| < ∞` and
`F(0) = 0` (complex `V` allowed), `F(k) ~ c k` as `k → 0` in the closed upper half-plane, with
`c = -i ∫₀^∞ s V(s) φ(0, s) ds ≠ 0`. -/
theorem jostFunctionInf_threshold_asymptotics_shortRange (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hZero : jostFunctionInf V 0 = 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun k => jostFunctionInf V k / k) (𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0) (𝓝 c) := by
  sorry

/-- **Finitely many zeros** for a real potential with `∫ r|V| < ∞` and `∫ r²|V| < ∞`, including
the exceptional case `F(0) = 0`: the Jost function has finitely many zeros in the closed upper
half-plane. -/
theorem jostFunctionInf_zeros_finite_moment2 (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) :
    Set.Finite {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf V k = 0} := by
  sorry

/-- **Levinson's theorem for short-range potentials with a second moment, including the
exceptional case.** For a real potential continuous on `[0, ∞)` with `∫₀^∞ r|V| < ∞` and
`∫₀^∞ r²|V| < ∞` (s-wave), any continuous argument `θ` of the Jost function on `(0, ∞)` has
limits at `0+` and `+∞`, and `θ(∞) - θ(0+) = π (N + ½·[F(0) = 0])`, with `N` the number of zeros
of `F` in the open upper half-plane (bound states). With the phase shift `δ = -θ` this is
`δ(0) - δ(∞) = π (N + ½·[F(0) = 0])`. -/
theorem jostFunctionInf_levinson_moment2 (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf V k = 0} : ℝ) +
        (if jostFunctionInf V 0 = 0 then 1 / 2 else 0)) := by
  sorry

/-- **Levinson's theorem in the exceptional case** (zero-energy resonance, `F(0) = 0`), for a
real potential continuous on `[0, ∞)` with `∫₀^∞ r|V| < ∞` and `∫₀^∞ r²|V| < ∞` (s-wave): any
continuous argument `θ` of the Jost function on `(0, ∞)` has limits at `0+` and `+∞`, and
`θ(∞) - θ(0+) = π (N + 1/2)`, `N` the number of bound states. -/
theorem jostFunctionInf_levinson_exceptional_moment2 (V : ℝ → ℂ) (hV : ContinuousOn V (Ici 0))
    (hInt : MeasureTheory.IntegrableOn (fun r => r * ‖V r‖) (Ioi 0))
    (hInt2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖V r‖) (Ioi 0))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (h0 : jostFunctionInf V 0 = 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunctionInf V k = ‖jostFunctionInf V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf V k = 0} : ℝ) + 1 / 2) := by
  sorry

end Coelestis.AdvancedQuantum
