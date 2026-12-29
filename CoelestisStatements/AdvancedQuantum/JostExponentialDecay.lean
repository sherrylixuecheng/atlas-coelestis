import CoelestisStatements.AdvancedQuantum.JostHighEnergy

/-!
# QA-07 · The s-wave Jost function of an exponentially decaying potential

**Theory.** For the s-wave radial equation `-φ'' + V φ = k² φ` on `[0, ∞)` with a potential that
decays exponentially, `|V(r)| ≤ C e^{-μ r}` with `μ > 0`, the Jost function `F(k)` is analytic in
the strip `Im k > -μ/2`, continuous up to the real axis, tends to its free value at high energy in
the closed upper half-plane, and (for real `V`) has no real zero `k ≠ 0`. These are the analytic
inputs of Levinson's theorem beyond compact support. The strip `Im k > -μ/2` matches
Correia–Gopalka–Isabella–Wolz, *Analyticity of the black hole S-matrix*, arXiv:2511.11794,
App. A, Eq. (130) (Jost solutions analytic for `Im ω > -μ/2` when `V ∼ e^{-μ|x|}`), read in the
arXiv HTML version on 2026-12-28.

**Construction (truncation route).** `jostFunction R V` (QA-43) is the Jost function of the
cut-off potential `V·1_[0,R]`: `F_R(k) = W(φ, e^{ikr})(R) = -1 - ∫₀ᴿ e^{iks} V φ`. We define
`jostFunctionInf V k = lim_{R → ∞} F_R(k)` and prove that the limit exists, with a rate, on the
strip. In the free convention of QA-43 the free Jost function is `-1`.

**Setting and assumptions** (explicit hypotheses): `V : ℝ → ℂ` continuous on `[0, ∞)`,
`‖V r‖ ≤ C e^{-μ r}` for `r ≥ 0`, `0 < μ`. Complex values are allowed except in the reflection
symmetry and the real-axis bound, which assume `Im V = 0`.

**Proof sketch.**
* Cut-offs agree: `φ_R = φ_{R'}` on `[0, R]` (uniqueness of QA-43).
* Gronwall: from the Volterra equation and `|sin(kx)/k| ≤ x e^{|Im k| x}`,
  `ψ = e^{-|Im k| r}|φ|` obeys `ψ(t) ≤ t(1 + ∫₀ᵗ |V|ψ)`; then `(1 + ∫₀ᵗ|V|ψ) e^{-∫₀ᵗ s|V|}` is
  antitone, so `|φ(k, r)| ≤ r e^{|Im k| r} e^{∫₀ʳ s|V|} ≤ r e^{|Im k| r} e^{C(1/μ + 1/μ²)}`.
* Tail: `F_{R'} - F_R = -∫_R^{R'} e^{iks} V φ`, and the integrand is at most
  `C e^{C(1/μ+1/μ²)} (1 + s) e^{-νs}` when `|Im k| - Im k + ν ≤ μ`. Hence the cut-off Jost
  functions are Cauchy, uniformly on `{|Im k| - Im k + ν < μ}`; these open sets cover the strip.
* Locally uniform limits of entire functions are holomorphic (Mathlib).
* High energy: `|F - F_R| ≤ ε/2` uniformly on `Im k ≥ 0` for one large `R`, then QA-07's
  compact-support high-energy limit for that `R`.
* Real axis: for real `V` and real `k ≠ 0`, `φ` is real and `E = k²φ² + φ'²` obeys
  `|E'| = |2Vφφ'| ≤ (|V|/|k|) E`, so `|F_R(k)|² = E(R) ≥ exp(-∫₀ᴿ|V|/|k|)`, uniformly in `R`.

**Not covered.** The Jost solution `f(k, r)` on `[r, ∞)` itself and the identity
`F = W(φ, f)` (the truncation route avoids it); zeros in the upper half-plane (bound states,
simplicity, finiteness), the threshold behaviour, and the Levinson count for these potentials;
higher partial waves; the integral representation `F = -1 - ∫₀^∞ e^{iks} V φ`.

Catalogue: QA-07.21–QA-07.26 (drafts; `regularSolution_eq_of_le` is an unnumbered helper). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- The Jost function of a potential on `[0, ∞)`: the limit as `R → ∞` of the Jost functions
`jostFunction R V k = W(φ, e^{ikr})(R)` of the cut-off potentials `V·1_[0,R]`. -/
noncomputable def jostFunctionInf (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  limUnder atTop (fun R : ℝ => jostFunction R V k)

/-- The regular solutions built from two cut-offs `R ≤ R'` agree on `[0, R]`. -/
theorem regularSolution_eq_of_le {R R' : ℝ} (V : ℝ → ℂ) (hR : 0 ≤ R) (hRR : R ≤ R')
    (hV : ContinuousOn V (Icc 0 R')) (k : ℂ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    regularSolution R V k r = regularSolution R' V k r ∧
      regularSolutionDeriv R V k r = regularSolutionDeriv R' V k r := by
  sorry

/-- Gronwall bound for the regular solution:
`|φ(k, r)| ≤ r e^{|Im k| r} exp(∫₀ʳ s |V(s)| ds)` on `[0, R]`, for every complex `k`. -/
theorem regularSolution_norm_le_gronwall (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤
      r * Real.exp (|k.im| * r) * Real.exp (∫ s in (0 : ℝ)..r, s * ‖V s‖) := by
  sorry

/-- For a potential with `|V(r)| ≤ C e^{-μ r}` on `[0, ∞)`, the regular solution of every
cut-off obeys `|φ(k, r)| ≤ r e^{|Im k| r} e^{C(1/μ + 1/μ²)}`, uniformly in the cut-off. -/
theorem regularSolution_norm_le_exp_decay (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (R : ℝ) (hR : 0 ≤ R) (k : ℂ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖regularSolution R V k r‖ ≤
      r * Real.exp (|k.im| * r) * Real.exp (C * (1 / μ + 1 / μ ^ 2)) := by
  sorry

/-- Cauchy estimate for the cut-off Jost functions of a potential with `|V(r)| ≤ C e^{-μ r}`:
for `|Im k| - Im k + ν ≤ μ` (that is `ν ≤ μ` and `Im k ≥ -(μ - ν)/2`) and `0 ≤ R ≤ R'`,
`|F_{R'}(k) - F_R(k)| ≤ C e^{C(1/μ + 1/μ²)} e^{-νR}((1 + R)/ν + 1/ν²)`. -/
theorem jostFunction_sub_norm_le_exp_decay (V : ℝ → ℂ) (C μ ν : ℝ) (hμ : 0 < μ) (hν : 0 < ν)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (k : ℂ) (hk : |k.im| - k.im + ν ≤ μ) {R R' : ℝ} (hR : 0 ≤ R) (hRR : R ≤ R') :
    ‖jostFunction R' V k - jostFunction R V k‖ ≤
      C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) *
        (Real.exp (-(ν * R)) * ((1 + R) / ν + 1 / ν ^ 2)) := by
  sorry

/-- Convergence of the cut-off Jost functions, with an explicit rate: for `|Im k| - Im k + ν ≤ μ`,
`F_R(k) → F(k)` as `R → ∞`, and `|F(k) - F_R(k)| ≤ C e^{C(1/μ+1/μ²)} e^{-νR}((1+R)/ν + 1/ν²)`. -/
theorem jostFunctionInf_tendsto (V : ℝ → ℂ) (C μ ν : ℝ) (hμ : 0 < μ) (hν : 0 < ν)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (k : ℂ) (hk : |k.im| - k.im + ν ≤ μ) :
    Tendsto (fun R : ℝ => jostFunction R V k) atTop (𝓝 (jostFunctionInf V k)) ∧
      ∀ R, 0 ≤ R → ‖jostFunctionInf V k - jostFunction R V k‖ ≤
        C * Real.exp (C * (1 / μ + 1 / μ ^ 2)) *
          (Real.exp (-(ν * R)) * ((1 + R) / ν + 1 / ν ^ 2)) := by
  sorry

/-- The cut-off Jost functions converge locally uniformly on the strip `Im k > -μ/2`. -/
theorem jostFunctionInf_tendstoLocallyUniformlyOn (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    TendstoLocallyUniformlyOn (fun R : ℝ => jostFunction R V) (jostFunctionInf V) atTop
      {k : ℂ | -(μ / 2) < k.im} := by
  sorry

/-- **Analyticity strip.** For a potential continuous on `[0, ∞)` with `|V(r)| ≤ C e^{-μ r}`, the
Jost function is holomorphic (hence analytic) on the strip `Im k > -μ/2`. -/
theorem jostFunctionInf_analyticOnNhd (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    DifferentiableOn ℂ (jostFunctionInf V) {k : ℂ | -(μ / 2) < k.im} ∧
      AnalyticOnNhd ℂ (jostFunctionInf V) {k : ℂ | -(μ / 2) < k.im} := by
  sorry

/-- The Jost function is continuous on the closed upper half-plane, real axis included. -/
theorem jostFunctionInf_continuousOn (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    ContinuousOn (jostFunctionInf V) {k : ℂ | 0 ≤ k.im} := by
  sorry

/-- High-energy limit: `F(k) → -1` as `|k| → ∞` in the closed upper half-plane. -/
theorem jostFunctionInf_tendsto_neg_one (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r))) :
    Tendsto (jostFunctionInf V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  sorry

/-- Reflection symmetry for a real potential: `F(-k̄) = conj F(k)` on the strip `Im k > -μ/2`. -/
theorem jostFunctionInf_conj (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℂ) (hk : -(μ / 2) < k.im) :
    jostFunctionInf V (-conj k) = conj (jostFunctionInf V k) := by
  sorry

/-- Energy lower bound on the real axis for a real potential on `[0, R]`: for real `k ≠ 0`,
`|F_R(k)|² = k² φ(R)² + φ'(R)² ≥ exp(-(∫₀ᴿ |V|)/|k|)`. -/
theorem jostFunction_norm_sq_ge (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℝ) (hk : k ≠ 0) :
    Real.exp (-((∫ s in (0 : ℝ)..R, ‖V s‖) / |k|)) ≤ ‖jostFunction R V k‖ ^ 2 := by
  sorry

/-- **No real zeros.** For a real potential continuous on `[0, ∞)` with `|V(r)| ≤ C e^{-μ r}`,
`|F(k)|² ≥ exp(-C(1/μ + 1/μ²)/|k|)` for every real `k ≠ 0`; in particular `F(k) ≠ 0`. -/
theorem jostFunctionInf_ne_zero_of_real (V : ℝ → ℂ) (C μ : ℝ) (hμ : 0 < μ)
    (hV : ContinuousOn V (Ici 0)) (hC : ∀ r, 0 ≤ r → ‖V r‖ ≤ C * Real.exp (-(μ * r)))
    (hReal : ∀ r, 0 ≤ r → (V r).im = 0) (k : ℝ) (hk : k ≠ 0) :
    Real.exp (-(C * (1 / μ + 1 / μ ^ 2) / |k|)) ≤ ‖jostFunctionInf V k‖ ^ 2 ∧
      jostFunctionInf V k ≠ 0 := by
  sorry

end Coelestis.AdvancedQuantum
