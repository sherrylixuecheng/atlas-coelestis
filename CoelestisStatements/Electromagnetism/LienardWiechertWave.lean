import CoelestisStatements.Electromagnetism.LienardWiechert
import CoelestisStatements.Electromagnetism.LienardWiechertGauge
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.ClosedForm.MasslessSpace

/-!
# EL-14 · Liénard–Wiechert potentials solve the inhomogeneous wave equations (link to EL-08)

**Theory.** The Liénard–Wiechert potentials of a point charge `q` on a trajectory `z` are the
retarded solutions of the inhomogeneous wave equations in Lorenz gauge,
`c⁻² ∂ₜ² Φ - Δ Φ = ρ / ε₀` and `c⁻² ∂ₜ² A - Δ A = μ₀ J`, with `ρ = q δ³(x - z(t))`,
`J = q ż(t) δ³(x - z(t))` and `μ₀ = 1 / (ε₀ c²)`.

**Version.** Distributional, on compactly supported smooth complex test fields on
`ℝ × Space 3` (Physlib's `𝓓(⊤, ℂ)`), with the test field paired against the potential as the
iterated integral `∫ dx ∫ dt` (space outer). Trajectory differentiable everywhere with global
Lipschitz bound `k < c`; any `c > 0`, `ε₀ > 0`. The vector equation is stated componentwise.
The potentials are `lwScalarField` and `lwVectorField` of `Electromagnetism.LienardWiechert`
(EL-14.4–EL-14.15).

**Setting and assumptions.** `EuclideanSpace ℝ (Fin 3)` is identified with Physlib's
`Space 3` by the coordinate isometry `lwSpace`. The wave operator acts classically on the test
field: `c⁻² deriv (deriv ·)` in time minus Mathlib's Laplacian `Δ` in space.

**Proof sketch.** For `c = 1`, Physlib's massless advanced solution `G_adv` (EL-08) inverts the
wave operator on test fields (`advancedSolution_testOperator`). Kirchhoff's closed form
(`solution_zero_mass_three`) and polar coordinates (`Space.integral_volume_eq_spherical_integral`)
turn `G_adv φ (s, y)` into `∫ dv φ(s + |v|, y + v) / (4π|v|)`. Fubini along the measure-preserving
shear `(s, v) ↦ (s, z s + v)` exchanges the worldline and space integrals; the integrand is
dominated by `|v|⁻¹` on a ball times a bounded interval in `s` (the support is bounded because
`k < 1`). The one-dimensional change of variables `t = s + |x - z s|` (EL-14.4) gives the
Liénard–Wiechert field at almost every `x` (the worldline is Lebesgue-null, EL-14.13). General `c`
follows by rescaling time, `τ = c t`, in the trajectory and the test field.

**Not covered.** The Lorenz gauge condition for the Liénard–Wiechert pair, the joint
`(x, t)` Lebesgue integral in place of the iterated one, and fields `E`, `B` (EL-13).

Catalogue: EL-14.16 (`lw_scalar_wave_equation`), EL-14.17 (`lw_vector_wave_equation`).
Source of the kernel identity used: C. Galeriu, arXiv:2302.13404, Eqs. (1)–(3).
-/

namespace Coelestis.Electromagnetism

open MeasureTheory TopologicalSpace
open scoped NNReal InnerProductSpace Distributions Laplacian

set_option autoImplicit false

/-- The identification of the Atlas coordinate space `EuclideanSpace ℝ (Fin 3)` with Physlib's
`Space 3` (same coordinates). -/
noncomputable abbrev lwSpace : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] Space 3 := Space.basis.repr.symm

/-- **Liénard–Wiechert scalar potential solves the inhomogeneous wave equation.**
For a differentiable trajectory with Lipschitz bound `k < c`, the potential `Φ_LW` satisfies
`c⁻² ∂ₜ² Φ_LW - Δ Φ_LW = ρ / ε₀` with `ρ = q δ³(x - z(t))`, as distributions: for every compact
space-time test field `ψ`, `∫ dx ∫ dt (c⁻² ∂ₜ²ψ - Δψ)(t, x) Φ_LW(x, t) = (q / ε₀) ∫ ds ψ(s, z s)`. -/
theorem lw_scalar_wave_equation (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) * (lwScalarField z x c ε₀ q t : ℂ) =
      ((q / ε₀ : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) := by
  sorry

/-- **Liénard–Wiechert vector potential solves the inhomogeneous wave equation.**
Componentwise `c⁻² ∂ₜ² A_i - Δ A_i = μ₀ J_i` with `μ₀ = 1 / (ε₀ c²)` and
`J = q ż(t) δ³(x - z(t))`, as distributions:
`∫ dx ∫ dt (c⁻² ∂ₜ²ψ - Δψ)(t, x) A_i(x, t) = (q / (ε₀ c²)) ∫ ds ψ(s, z s) ż_i(s)`. -/
theorem lw_vector_wave_equation (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ} {k : ℝ≥0}
    (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : Differentiable ℝ z) (i : Fin 3) (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, (((c ^ 2)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) * (lwVectorField z x c ε₀ q t i : ℂ) =
      ((q / (ε₀ * c ^ 2) : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (z s)) * (deriv z s i : ℂ) := by
  sorry

end Coelestis.Electromagnetism
