import CoelestisStatements.DefectsDiffusion.NernstEinstein

/-!
# PS-05 · A force somewhere is necessary for the zero-flux derivation of `D = B k T`

Theory: one-dimensional drift-diffusion flux of a Boltzmann profile in a potential `φ`.

Results. In a constant potential the flux vanishes for every pair `(D, B)`, so equilibrium gives
no information on `D`. For a differentiable potential, zero flux everywhere is equivalent to
`D = B k T` or `φ' = 0` everywhere; the hypothesis `∃ x, φ' x ≠ 0` of
`zeroFlux_iff_einstein_of_potential` is thus exactly the missing alternative.

Proof idea: both terms of the flux carry the factor `φ'`; otherwise use the existing equivalence.
Catalogue id: PS-05. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- If the force vanishes everywhere, the Boltzmann profile carries no flux for any `D`, `B`. -/
theorem particleFlux_eq_zero_of_forceFree {n₀ q k T D B : ℝ} {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hForce : ∀ x, deriv φ x = 0) (x : ℝ) :
    particleFlux D B q (boltzmannProfile n₀ q k T φ) φ x = 0 := by
  sorry

/-- Zero flux in a differentiable potential means the Einstein relation or no force at all. -/
theorem zeroFlux_iff_einstein_or_forceFree {n₀ q k T D B : ℝ} {φ : ℝ → ℝ} (hk : 0 < k)
    (hT : 0 < T) (hn₀ : 0 < n₀) (hq : q ≠ 0) (hφ : Differentiable ℝ φ) :
    (∀ x, particleFlux D B q (boltzmannProfile n₀ q k T φ) φ x = 0) ↔
      D = B * k * T ∨ ∀ x, deriv φ x = 0 := by
  sorry

/-- Counterexample to dropping the force hypothesis: zero flux with `D = 2`, `B k T = 1`. -/
theorem zeroFlux_constantPotential_not_einstein :
    (∀ x, particleFlux 2 1 1 (boltzmannProfile 1 1 1 1 (fun _ => 0)) (fun _ => 0) x = 0) ∧
      (2 : ℝ) ≠ 1 * 1 * 1 := by
  sorry

end Coelestis.DefectsDiffusion
