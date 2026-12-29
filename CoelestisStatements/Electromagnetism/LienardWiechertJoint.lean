import CoelestisStatements.Electromagnetism.LienardWiechertGaugeDistribution
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# EL-14 · Liénard–Wiechert potentials as space-time functions: local integrability and joint pairings

**Theory.** The Liénard–Wiechert potentials `Φ_LW`, `A_LW` of a point charge are locally integrable
functions on space-time, so they define distributions; tested against compactly supported smooth
fields, the inhomogeneous wave equations (EL-14.16/EL-14.17) and the Lorenz gauge condition
(EL-14.19) hold with the joint Lebesgue integral over `ℝ³ × ℝ`.

**Version.** `Φ_LW` and `A_LW` are `lwScalarField`, `lwVectorField` as functions of `(x, t)` on
`EuclideanSpace ℝ (Fin 3) × ℝ` with Lebesgue measure; local integrability is Mathlib's
`LocallyIntegrable`. The trajectory is differentiable everywhere with global Lipschitz bound
`k < c`; `c > 0`, `ε₀ > 0`. The joint pairings use the same test fields `𝓓(⊤, ℂ)`, the same
identification `lwSpace` and the same differential operators as EL-14.16, EL-14.17 and EL-14.19.

**Proof sketch.** Joint measurability of `Φ_LW` follows from the continuity of the retarded time
(EL-14.9) and the measurability of `ż`. For a bounded measurable weight `H` supported in a box,
Tonelli and the one-dimensional change of variables `t = s + |x - z s|/c` at almost every `x`
(EL-14.13) turn `∫∫ |Φ_LW H|` into `∫ dy ∫ ds |H| K / |y - z s|`, which is finite by the shear
`(s, v) ↦ (s, z s + v)` and the integrability of `|v|⁻¹` on a ball. Fubini (`integral_prod`) then
turns the iterated identities into joint ones.

Catalogue: EL-14.20 (`lw_potentials_locallyIntegrable`); the joint-integral forms
`lw_scalar_wave_equation_joint`, `lw_vector_wave_equation_joint` and `lw_lorenz_gauge_distrib_joint`
restate EL-14.16, EL-14.17 and EL-14.19 and are not numbered separately.
-/

namespace Coelestis.Electromagnetism

open MeasureTheory TopologicalSpace Filter
open scoped NNReal InnerProductSpace Distributions Topology Laplacian ENNReal

set_option autoImplicit false

-- ==== R-EL14 joint space-time integrals (Claude Opus 5.5 medium, 2026-12-26) ====

/-- **Local integrability of the Liénard–Wiechert potentials.** For a differentiable trajectory
with Lipschitz bound `k < c`, the scalar and vector potentials are locally integrable functions of
the event `(x, t) ∈ ℝ³ × ℝ`, singular worldline included. -/
theorem lw_potentials_locallyIntegrable (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) :
    LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwScalarField z p.1 c ε₀ q p.2) ∧
      LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwVectorField z p.1 c ε₀ q p.2) := by
  sorry

/-- **EL-14.16 with the joint space-time integral.** -/
theorem lw_scalar_wave_equation_joint (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace p.1)) p.2 -
        Δ (fun y => ψ (p.2, y)) (lwSpace p.1)) * (lwScalarField z p.1 c ε₀ q p.2 : ℂ) =
      ((q / ε₀ : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) := by
  sorry

/-- **EL-14.17 with the joint space-time integral.** -/
theorem lw_vector_wave_equation_joint (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (i : Fin 3) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace p.1)) p.2 -
        Δ (fun y => ψ (p.2, y)) (lwSpace p.1)) * (lwVectorField z p.1 c ε₀ q p.2 i : ℂ) =
      ((q / (ε₀ * c ^ 2) : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) * (deriv z s i : ℂ) := by
  sorry

/-- **EL-14.19 with the joint space-time integral.** -/
theorem lw_lorenz_gauge_distrib_joint (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      ((((c ^ 2)⁻¹ * lwScalarField z p.1 c ε₀ q p.2 : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace p.1)) p.2 +
      ∑ i, (lwVectorField z p.1 c ε₀ q p.2 i : ℂ) *
        deriv (fun r : ℝ => ψ (p.2, lwSpace (p.1 + r • EuclideanSpace.single i (1 : ℝ)))) 0) =
      0 := by
  sorry

end Coelestis.Electromagnetism
