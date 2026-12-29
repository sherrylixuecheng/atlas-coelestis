import CoelestisStatements.Electromagnetism.LienardWiechert
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# EL-14 · Lorenz gauge condition for the Liénard–Wiechert potentials

**Theory.** The Liénard–Wiechert potentials of a point charge satisfy the Lorenz gauge condition
`c⁻² ∂ₜΦ + ∇·A = 0`.

**Version.** Pointwise, at every event `(x, t)` off the worldline (`x ≠ z(t_r)`), where the
velocity `ż` is differentiable at the retarded time `t_r`. The divergence is the sum of the three
coordinate partial derivatives `∂A_i/∂x_i`, each an ordinary derivative along the coordinate line.
The trajectory is differentiable everywhere with global Lipschitz bound `k < c`; `c > 0`, `ε₀ > 0`.
The potentials are `lwScalarField` and `lwVectorField` of `Electromagnetism.LienardWiechert`.

**Extra assumption.** `DifferentiableAt ℝ (deriv z) t_r`: the acceleration at the retarded time
exists. It is needed because `∇·A` differentiates `ż(t_r(x, t))`.

**Proof sketch.** Along any curve `r ↦ (Y r, T r)` through `(x, t)` with velocity `(h, θ)`, the
retarded time has derivative `σ = κ⁻¹ (θ - w·h/(c R))` (EL-14.11). The chain rule gives the
derivatives of `R = |x - z(t_r)|`, of `w·ż(t_r)` and of `ż(t_r)` (rate `σ a`, `a = z̈(t_r)`). Taking
`(h, θ) = (0, 1)` and `(e_i, 0)` and summing gives
`c⁻² ∂ₜΦ + ∇·A = (K / (c² D²)) (-(∂ₜD + v·∇D) + D a·∇t_r) = 0`, a rational identity in the
coordinates, with `D = R - w·v/c`.

**Not covered.** The distributional form of the gauge condition on test fields.

Catalogue: EL-14.18 (`lw_lorenz_gauge`).
-/

namespace Coelestis.Electromagnetism

open scoped NNReal InnerProductSpace

set_option autoImplicit false

-- ==== R-EL14 gauge (Claude Opus 5.5 medium, 2026-12-26) ====

/-- **Lorenz gauge condition for the Liénard–Wiechert potentials.** At an event `(x, t)` off the
worldline, where `z` is twice differentiable at the retarded time,
`c⁻² ∂ₜΦ_LW + ∇·A_LW = 0`, with the divergence the sum of the coordinate partial derivatives
`∂A_i/∂x_i`. -/
theorem lw_lorenz_gauge (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ t : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t)) :
    (c ^ 2)⁻¹ * deriv (fun τ => lwScalarField z x c ε₀ q τ) t +
      ∑ i, deriv (fun r : ℝ =>
        lwVectorField z (x + r • EuclideanSpace.single i (1 : ℝ)) c ε₀ q t i) 0 = 0 := by
  sorry

end Coelestis.Electromagnetism
