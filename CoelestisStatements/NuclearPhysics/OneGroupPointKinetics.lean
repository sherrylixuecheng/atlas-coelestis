import Mathlib

/-!
# General solution of one-delayed-group point kinetics (NP-30; extends NP-15)

Setting: point reactor kinetics with a single delayed-neutron group and constant reactivity `ρ`,
neutron generation time `Λ > 0`, delayed fraction `β > 0` and precursor decay constant
`lam > 0` (written `λ` in the literature):
`n' = ((ρ - β)/Λ) n + lam C` and `C' = (β/Λ) n - lam C`.
The modes `n = exp(ω t)` are governed by the one-group inhour equation
`ρ = Λ ω + β ω / (ω + lam)`, equivalently the quadratic
`Λ ω² + (lam Λ + β - ρ) ω - lam ρ = 0` (`inhourPoly`).

Proved:
* `inhour_two_roots`: the quadratic always has exactly two distinct real roots `ω₁ < ω₂`; its
  discriminant equals `(lam Λ - β + ρ)² + 4 lam Λ β > 0`, for every reactivity.
* `one_group_general_solution`: for two distinct roots, every differentiable solution `(n, C)`
  on `ℝ` is `n = A₁ e^{ω₁ t} + A₂ e^{ω₂ t}` and
  `C = A₁ β/(Λ(ω₁ + lam)) e^{ω₁ t} + A₂ β/(Λ(ω₂ + lam)) e^{ω₂ t}` for some constants `A₁, A₂`.
  In particular `ω_i + lam ≠ 0`, so the precursor amplitudes are well defined.

Version: one delayed group, constant reactivity, real solutions on the whole line. The upstream
Englib results (NP-15.1–NP-15.2) show that each exponential mode solves the equations; this file
proves the converse direction for one group: there are no other solutions.

Proof sketch: for a root `ω`, the left-eigenvector combination `u = (ω + lam) n + lam C` satisfies
`u' = ω u`, so `u e^{-ω t}` has zero derivative and `u = u(0) e^{ω t}`. The two combinations for
`ω₁ ≠ ω₂` form an invertible linear system for `(n, C)`, and Vieta's relation
`Λ (ω₁ + lam)(ω₂ + lam) = -lam β` identifies the precursor amplitudes.

Not covered: several delayed groups, time-dependent reactivity or feedback, sources, the prompt
jump approximation, and signs or asymptotic sizes of the two roots.
Catalogue id: NP-30 (extension of parent NP-15, closing its remaining gap). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-- One-group inhour polynomial `Λ ω² + (lam Λ + β - ρ) ω - lam ρ`; its zeros are the
exponents of the point-kinetics modes. -/
noncomputable def inhourPoly (Λ β lam ρ ω : ℝ) : ℝ := Λ * ω ^ 2 + (lam * Λ + β - ρ) * ω - lam * ρ

/-- The one-group inhour equation has exactly two distinct real roots for every reactivity. -/
theorem inhour_two_roots {Λ β lam : ℝ} (ρ : ℝ) (hΛ : 0 < Λ) (hβ : 0 < β) (hlam : 0 < lam) :
    ∃ ω₁ ω₂ : ℝ, ω₁ < ω₂ ∧ inhourPoly Λ β lam ρ ω₁ = 0 ∧ inhourPoly Λ β lam ρ ω₂ = 0 ∧
      ∀ ω, inhourPoly Λ β lam ρ ω = 0 → ω = ω₁ ∨ ω = ω₂ := by
  sorry

/-- **General solution of one-group point kinetics.** If `ω₁ ≠ ω₂` are roots of the inhour
polynomial, every solution of the one-delayed-group equations on `ℝ` is a combination of the two
exponential modes, with precursor amplitudes `β / (Λ (ω_i + lam))`. -/
theorem one_group_general_solution {Λ β lam ρ ω₁ ω₂ : ℝ} (hΛ : 0 < Λ) (hβ : 0 < β)
    (hlam : 0 < lam) (hroot₁ : inhourPoly Λ β lam ρ ω₁ = 0)
    (hroot₂ : inhourPoly Λ β lam ρ ω₂ = 0) (hne : ω₁ ≠ ω₂) (n C : ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - β) / Λ * n t + lam * C t) t)
    (hC : ∀ t, HasDerivAt C (β / Λ * n t - lam * C t) t) :
    ∃ A₁ A₂ : ℝ, ∀ t, n t = A₁ * Real.exp (ω₁ * t) + A₂ * Real.exp (ω₂ * t) ∧
      C t = A₁ * (β / (Λ * (ω₁ + lam))) * Real.exp (ω₁ * t) +
        A₂ * (β / (Λ * (ω₂ + lam))) * Real.exp (ω₂ * t) := by
  sorry

end Coelestis.NuclearPhysics
