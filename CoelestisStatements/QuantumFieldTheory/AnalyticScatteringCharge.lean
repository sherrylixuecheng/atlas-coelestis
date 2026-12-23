import Mathlib
import CoelestisStatements.QuantumFieldTheory.QuadraticScatteringCharge

/-!
# QF-21 · Analytic angular channels remove the nonzero-amplitude assumption

In each connected real angular channel conservation is assumed only after
multiplication by the amplitude. One nonzero amplitude anywhere in a channel
forces an analytic charge defect to vanish throughout that channel, even at
nodes. Apply this to the finite set of quadratic-charge tests. The existence
of such channels and the general Lie-algebra classification are not proved.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.QuantumFieldTheory

/-- A continuous amplitude suffices when the charge defect is analytic. -/
theorem scattering_channel_charge {A : ℝ → ℂ} {D : ℝ → ℝ}
    (ha : Continuous A) (hd : AnalyticOnNhd ℝ D univ)
    (hn : ∃ t, A t ≠ 0) (hw : ∀ t, A t * (D t : ℂ) = 0) (x : ℝ) : D x = 0 := by
  sorry

/-- Each tested direction may be a zero of its own scattering amplitude. -/
theorem analytic_quadratic_charge_isotropic
    (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x)
    (hc : ∀ p, (p ∈ range QuadraticScatteringCharge.axis ∨
      ∃ i j, i ≠ j ∧ p = QuadraticScatteringCharge.mixed i j) →
      ∃ (A : ℝ → ℂ) (D : ℝ → ℝ), Continuous A ∧ AnalyticOnNhd ℝ D univ ∧
        (∃ t, A t ≠ 0) ∧ (∀ t, A t * (D t : ℂ) = 0) ∧
        D 1 = QuadraticScatteringCharge.pairCharge B p -
          QuadraticScatteringCharge.pairCharge B (QuadraticScatteringCharge.axis 0)) :
    ∀ i j : Fin 3, B (QuadraticScatteringCharge.axis i) (QuadraticScatteringCharge.axis j) =
      if i = j then B (QuadraticScatteringCharge.axis 0) (QuadraticScatteringCharge.axis 0)
      else 0 := by
  sorry

/-- At a live amplitude point the charge defect vanishes before analytic continuation. -/
theorem scattering_channel_charge_at_live_point {A : ℝ → ℂ} {D : ℝ → ℝ}
    (hw : ∀ t, A t * (D t : ℂ) = 0) {t : ℝ} (hA : A t ≠ 0) : D t = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
