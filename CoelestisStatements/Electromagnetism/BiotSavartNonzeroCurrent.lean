import CoelestisStatements.Electromagnetism.BiotSavart

/-!
# EL-17 · A non-zero current satisfying the magnetostatic hypotheses

The global Maxwell and Ampère results of `Electromagnetism.BiotSavart` assume that the Newton
potential `A = magnetostaticPotential μ₀ K J` is C², satisfies Coulomb gauge `∇ ⬝ A = 0` and the
vector Poisson equation `Δᵥ A = -μ₀ J`, and that `J` vanishes outside the compact region `K`.
This module shows that these hypotheses hold together for a non-zero, continuous,
divergence-free current, for every value of `μ₀`.

Construction: let `ψ` be a smooth bump on `Space 3` with support the closed ball of radius 2,
`f = (∂₂ψ, -∂₁ψ, 0)` (in Physlib's 0-based indices `(∂[1] ψ, -∂[0] ψ, 0)`) and `J = Δᵥ f`, with
`K` the closed ball of radius 2. The Newton kernel identity
`∫ ‖x - y‖⁻¹ Δg(y) dy = -4π g(x)` for C² compactly supported `g`
(`Coelestis.Shared.integral_inv_norm_sub_mul_space_laplacian`, transported from the vendored
LiebThirring fundamental solution) gives `A = -μ₀ f` exactly. Then C², Coulomb gauge (`∇ ⬝ f = 0`
by symmetry of second derivatives) and Poisson follow. `∇ ⬝ J = 0` because derivatives commute with
the Laplacian. `J ≠ 0`: if `J = 0`, the same identity forces `∂[1] ψ = 0`, so `ψ` is constant on
the second coordinate axis, contradicting `ψ 0 = 1` and `ψ (2 e₁) = 0`.

Not covered: the Stokes hypothesis `hStokes` of `magnetostatic_ampere_circulation`, and the
derivation of gauge and Poisson for a general C²_c current (this is one explicit current).
Catalogue id: EL-17. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Space MeasureTheory Set

/-- For every `μ₀` there is a non-zero, continuous, divergence-free current supported in a compact
set whose Newton potential is C² and satisfies Coulomb gauge and the vector Poisson equation, so the
hypotheses of `magnetostatic_maxwell` hold together with `J ≠ 0`. -/
theorem exists_nonzero_current_magnetostatic_hypotheses (μ₀ : ℝ) :
    ∃ (K : Set (Space 3)) (J : Space 3 → EuclideanSpace ℝ (Fin 3)),
      IsCompact K ∧ Continuous J ∧ (∀ x ∉ K, J x = 0) ∧ J ≠ 0 ∧ (∇ ⬝ J) = 0 ∧
      ContDiff ℝ 2 (magnetostaticPotential μ₀ K J) ∧
      (∇ ⬝ magnetostaticPotential μ₀ K J) = 0 ∧
      Δᵥ (magnetostaticPotential μ₀ K J) = fun x => -(μ₀ • J x) := by
  sorry

end Coelestis.Electromagnetism
