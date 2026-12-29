import CoelestisStatements.Plasma.GradShafranovCartesian

/-!
# Grad–Shafranov equation at positive-radius critical points (PL-11)

For prescribed differentiable flux profiles the Cartesian force balance
at a positive-radius flux critical point is automatic: the field and its
curl are toroidal and the pressure gradient vanishes. If the profiles are
C¹ and balanced regular points accumulate there, the scalar equation
extends by continuity from those regular points. A quadratic flux with
zero toroidal and pressure profiles shows that pointwise balance alone is
insufficient. This treats magnetic flux critical points with R > 0. The
coordinate axis R = 0 and existence of flux profiles are outside the scope.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- The scalar Grad–Shafranov equation's residual for given flux profiles. -/
noncomputable def gradShafranovResidual (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ)
    (q : ℝ × ℝ) : ℝ :=
  gradShafranovOperator q.1 (fluxDerivR ψ q)
    (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) +
    F (ψ q) * deriv F (ψ q) + μ * q.1 ^ 2 * deriv p (ψ q)

/-- A positive-radius flux critical point is pointwise force-balanced for
any differentiable toroidal and pressure flux profiles. -/
theorem gradShafranov_critical_point_balance
    (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ) (x : Fin 3 → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : Differentiable ℝ F) (hp : Differentiable ℝ p)
    (hR : 0 < cylRadius x) (hCritical : fderiv ℝ ψ (cylRadius x, x 2) = 0) :
    ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) i =
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i := by
  sorry

/-- The scalar equation holds at any positive-radius limit of regular
Cartesian force-balanced points when the flux is C² and the profiles are C¹. -/
theorem gradShafranov_of_regular_balance_limit
    (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ) (x : Fin 3 → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : ContDiff ℝ 1 F) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hR : 0 < cylRadius x)
    (hLimit : x ∈ closure {y : Fin 3 → ℝ | 0 < cylRadius y ∧
      (fluxDerivR ψ (cylRadius y, y 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius y, y 2) ≠ 0) ∧
      ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) y) (axisymField ψ F y) i =
        partialDeriv3 (fun z => p (ψ (cylRadius z, z 2))) y i}) :
    gradShafranovResidual ψ F p μ (cylRadius x, x 2) = 0 := by
  sorry

/-- At (1, 0, 0), the flux ψ(R,Z) = Z² with zero toroidal and pressure
profiles is critical and satisfies pointwise balance, with residual 2. -/
theorem gradShafranov_critical_point_counterexample :
    let ψ : ℝ × ℝ → ℝ := fun q => q.2 ^ 2
    let F : ℝ → ℝ := 0
    let p : ℝ → ℝ := 0
    let x : Fin 3 → ℝ := ![1, 0, 0]
    cylRadius x = 1 ∧ fderiv ℝ ψ (cylRadius x, x 2) = 0 ∧
      (∀ i, crossProduct (partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) i =
        partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i) ∧
      gradShafranovResidual ψ F p 1 (cylRadius x, x 2) = 2 := by
  sorry

end Coelestis.Plasma
