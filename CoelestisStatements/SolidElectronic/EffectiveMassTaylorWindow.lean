import CoelestisStatements.SolidElectronic.EffectiveMassBlochOverlap
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-!
# BS-09 · Effective-mass residual from a smooth stationary dispersion

A bound on the third derivative in a momentum window gives an explicit
cubic error for the quadratic effective-mass dispersion. This removes
the independent Taylor-remainder hypothesis from the finite one-band
envelope estimate. The periodic Bloch frame and projected equation
are still supplied. Deriving projection and the continuum limit
from the microscopic Hamiltonian remains open.
-/

open Set
open scoped InnerProductSpace
set_option autoImplicit false
namespace Coelestis.SolidElectronic

/-- Lagrange remainder with the curvature as inverse mass. -/
theorem effective_mass_taylor_cubic (ε : ℝ → ℝ) (M p : ℝ)
    (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ t ∈ uIcc (0 : ℝ) p, |iteratedDeriv 3 ε t| ≤ M) :
    |envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0) p - ε p| ≤ M * |p| ^ 3 / 6 := by
  sorry

/-- The finite momentum residual controlled by the local third derivative
and the first transfer moment of the potential. -/
theorem effective_mass_bloch_cubic_residual {K H : Type*} [Fintype K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (f : K → ℂ)
    (u : ℝ → H) (hu : ∀ p, ‖u p‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (energy M : ℝ) (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ k t, t ∈ uIcc (0 : ℝ) (p k) → |iteratedDeriv 3 ε t| ≤ M)
    (hEigen : ∀ k, envelopeAction p ε V (fun k q => ⟪u (p k), u (p q)⟫_ℂ) f k =
      (energy : ℂ) * f k) (k : K) :
    ‖envelopeAction p (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V
        (fun _ _ => 1) f k - (energy : ℂ) * f k‖ ≤
      (M * |p k| ^ 3 / 6) * ‖f k‖ +
        ∑ q, ‖V (p k - p q)‖ * ((L : ℝ) * |p k - p q|) * ‖f q‖ := by
  sorry

end Coelestis.SolidElectronic
