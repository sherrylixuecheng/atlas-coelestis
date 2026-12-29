import CoelestisStatements.Electromagnetism.LienardWiechertWave

/-!
# EL-14 · Lorenz gauge condition for the Liénard–Wiechert potentials, as distributions

**Theory.** The Liénard–Wiechert potentials of a point charge satisfy the Lorenz gauge condition
`c⁻² ∂ₜΦ + ∇·A = 0` as distributions on space-time, including across the worldline.

**Version.** Distributional, in the same setting as EL-14.16/EL-14.17: compactly supported smooth
complex test fields `ψ` on `ℝ × Space 3` (Physlib's `𝓓(⊤, ℂ)`), `EuclideanSpace ℝ (Fin 3)`
identified with `Space 3` by the coordinate isometry `lwSpace`, and the pairing written as the
iterated integral `∫ dx ∫ dt` (space outer). Sign convention: the distribution
`c⁻² ∂ₜΦ + ∇·A` acts on `ψ` as `-∫ dx ∫ dt (c⁻² Φ ∂ₜψ + Σᵢ Aᵢ ∂ᵢψ)`; the theorem states that the
integral vanishes. `∂ₜψ` is the ordinary derivative along the time line and `∂ᵢψ` the ordinary
derivative along the `i`-th coordinate line. The trajectory is differentiable everywhere with
global Lipschitz bound `k < c`; `c > 0`, `ε₀ > 0`. No second derivative of `z` is assumed (the
pointwise EL-14.18 needs `z̈` at the retarded time; the distributional form does not).

**Proof sketch.** Write `A = c⁻² Φ ż(t_r)`, so the integrand is `c⁻² Φ(x, t) · Dψ(t, x)(1, ż(t_r))`.
The one-dimensional change of variables `t = s + |x - z s|/c` (as in EL-14.4) turns the time
integral at almost every `x` (EL-14.13) into `∫ ds (c⁻² K / |x - z s|) Dψ(s + |x - z s|/c, x)(1, ż s)`.
Fubini along the measure-preserving shear `(s, v) ↦ (s, z s + v)`, with domination by `|v|⁻¹` on a
ball times a bounded interval in `s` (support bound from `k < c`), exchanges the order to
`∫ dv (c⁻² K / |v|) ∫ ds d/ds [ψ(s + |v|/c, z s + v)]`. The inner integral of a derivative of a
compactly supported function vanishes. This is the point-source continuity equation
`∂ₜρ + ∇·J = 0` transported by the retarded kernel; no integration by parts near the worldline is
needed.

**Not covered.** The joint `(x, t)` Lebesgue integral in place of the iterated one.

Catalogue: EL-14.19 (`lw_lorenz_gauge_distrib`).
-/

namespace Coelestis.Electromagnetism

open MeasureTheory TopologicalSpace Filter
open scoped NNReal InnerProductSpace Distributions Topology

set_option autoImplicit false

-- ==== R-EL14 distributional gauge (Claude Opus 5.5 medium, 2026-12-26) ====

/-- **Lorenz gauge condition for the Liénard–Wiechert potentials, as distributions.**
For a differentiable trajectory with Lipschitz bound `k < c` and every compact space-time test
field `ψ`, `∫ dx ∫ dt (c⁻² Φ_LW ∂ₜψ + Σᵢ A_LW,i ∂ᵢψ)(x, t) = 0`; that is,
`c⁻² ∂ₜΦ_LW + ∇·A_LW = 0` in the sense of distributions. -/
theorem lw_lorenz_gauge_distrib (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, ((((c ^ 2)⁻¹ * lwScalarField z x c ε₀ q t : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace x)) t +
      ∑ i, (lwVectorField z x c ε₀ q t i : ℂ) *
        deriv (fun r : ℝ => ψ (t, lwSpace (x + r • EuclideanSpace.single i (1 : ℝ)))) 0) = 0 := by
  sorry

end Coelestis.Electromagnetism
