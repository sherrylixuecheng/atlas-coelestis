import Physlib.QuantumMechanics.PoschlTeller.Scattering
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Transmission amplitude of the integer Pöschl–Teller well (VR-10)

Theory: the scattering wave is `P_k(tanh κx) e^{ikx}`; its limiting coefficients on the right and
on the left are `P_k(1)` and `P_k(-1)`. Their quotient is the transmission amplitude.
Assumptions: integer depth `N`, `κ > 0`, real wavenumber `k`.
Results: `T(k) = ∏_{j=1}^{N} (k + i j κ)/(k - i j κ)` and `|T(k)| = 1`.
Proof sketch: use the two product formulas of physlib and multiply each factor by `i`.
Not covered: non-integer depth, the partial-wave normalization of a transfer matrix.
Catalogue id: VR-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.VibrationRotation

open QuantumMechanics Complex

/-- Ratio of the outgoing to the incoming plane-wave coefficient. -/
noncomputable def poschlTellerTransmission (Q : PoschlTeller) (k : ℝ) : ℂ :=
  (Q.polyScattering k Q.N).eval 1 / (Q.polyScattering k Q.N).eval (-1)

/-- Explicit transmission amplitude, with poles at `k = i j κ`. -/
theorem poschlTellerTransmission_eq_prod (Q : PoschlTeller) (k : ℝ) :
    poschlTellerTransmission Q k = ∏ j ∈ Finset.range Q.N,
      ((k : ℂ) + ((j : ℂ) + 1) * Q.κ * I) / ((k : ℂ) - ((j : ℂ) + 1) * Q.κ * I) := by
  sorry

/-- The potential transmits with unit probability at every real wavenumber. -/
theorem norm_poschlTellerTransmission (Q : PoschlTeller) (k : ℝ) :
    ‖poschlTellerTransmission Q k‖ = 1 := by
  sorry

end Coelestis.VibrationRotation
