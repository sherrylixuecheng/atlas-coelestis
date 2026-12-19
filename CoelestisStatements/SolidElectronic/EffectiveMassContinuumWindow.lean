import CoelestisStatements.SolidElectronic.EffectiveMassTaylorWindow
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# BS-09 · Continuum effective-mass residual on a compact momentum window

Take a one-dimensional compact momentum window with Lebesgue measure and
a continuum fibre equation with scalar convolution potential. Project its
given continuous solution onto a normalized Lipschitz Bloch band. The
quadratic effective-mass action differs from the projected energy by
explicit dispersion, Bloch-overlap and band-complement contributions.
This estimate takes the continuum fibre equation and band as inputs.
-/

open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- Continuum-momentum quadratic dispersion plus a scalar convolution
restricted to the specified window. -/
noncomputable def continuumEnvelopeAction (a b : ℝ) (ε : ℝ → ℝ)
    (V : ℝ → ℂ) (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  (ε p : ℂ) * f p + ∫ q in Icc a b, V (p - q) * f q

/-- The continuum fibre equation controls the residual of the quadratic
one-band action. The off-band input is the explicit norm of the actual
orthogonal complement of the given solution. -/
theorem effective_mass_continuum_window_residual
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a b : ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (u ψ : ℝ → H)
    (hV : Continuous V) (hψ : Continuous ψ)
    (hu : ∀ q, ‖u q‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (energy M p : ℝ) (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ t ∈ uIcc (0 : ℝ) p, |iteratedDeriv 3 ε t| ≤ M)
    (A : H →ₗ[ℂ] H) (hA : A.IsSymmetric)
    (hband : A (u p) = (ε p : ℂ) • u p)
    (hEq : A (ψ p) + (∫ q in Icc a b, V (p - q) • ψ q) = (energy : ℂ) • ψ p) :
    let f := fun q => ⟪u q, ψ q⟫_ℂ
    let χ := fun q => ψ q - f q • u q
    ‖continuumEnvelopeAction a b (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V f p -
        (energy : ℂ) * f p‖ ≤
      (M * |p| ^ 3 / 6) * ‖f p‖ +
        ∫ q in Icc a b, ‖V (p - q)‖ * ((L : ℝ) * |p - q| * ‖f q‖ + ‖χ q‖) := by
  sorry

end Coelestis.SolidElectronic
