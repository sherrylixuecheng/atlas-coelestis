import CoelestisStatements.SolidElectronic.EffectiveMassTaylorWindow

/-!
# BS-09 · Projecting a finite microscopic fibre equation

A single-band trial vector solves the coupled fibre equations up to a
defect perpendicular to the selected band at each momentum. Projection
derives the overlap kernel, including its phase, before the Taylor bound.
This does not estimate leakage out of the band or pass to the continuum.
-/

open Set
open scoped InnerProductSpace
set_option autoImplicit false
namespace Coelestis.SolidElectronic

/-- The one-band estimate needs no separate scalar eigen-equation. -/
theorem effective_mass_fibre_residual {K H : Type*} [Fintype K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (f : K → ℂ)
    (u : ℝ → H) (hu : ∀ p, ‖u p‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (energy M : ℝ) (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ k t, t ∈ uIcc (0 : ℝ) (p k) → |iteratedDeriv 3 ε t| ≤ M)
    (A : K → H →ₗ[ℂ] H) (hband : ∀ k, A k (u (p k)) = (ε (p k) : ℂ) • u (p k))
    (r : K → H) (hr : ∀ k, ⟪u (p k), r k⟫_ℂ = 0)
    (hEq : ∀ k, A k (f k • u (p k)) + ∑ q, V (p k - p q) • (f q • u (p q)) =
      (energy : ℂ) • (f k • u (p k)) + r k) (k : K) :
    ‖envelopeAction p (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V
        (fun _ _ => 1) f k - (energy : ℂ) * f k‖ ≤
      (M * |p k| ^ 3 / 6) * ‖f k‖ +
        ∑ q, ‖V (p k - p q)‖ * ((L : ℝ) * |p k - p q|) * ‖f q‖ := by
  sorry

end Coelestis.SolidElectronic
