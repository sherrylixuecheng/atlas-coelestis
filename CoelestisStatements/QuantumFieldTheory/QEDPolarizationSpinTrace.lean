import CoelestisStatements.ParticlePhysics.PartonDiracRepresentation

/-!
# QF-13 · Even spin numerator of massless vacuum polarization

After the Feynman shift, the two propagator numerators have slashed
momenta `ℓ - xq` and `ℓ + (1-x)q`. Averaging the trace at opposite
loop momenta cancels both mixed terms. With the actual Dirac slash
matrices, the remaining two traces reduce to Minkowski contractions.
This is the numerator before the transverse projection, regulator,
loop integration and charge normalization.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Coelestis.ParticlePhysics
open scoped Lorentz.Vector

/-- Shifted massless fermion-loop numerator with two vector currents. -/
noncomputable def qedShiftedPolarizationTrace (L Q J K : Matrix (Fin 4) (Fin 4) ℂ) (x : ℂ) : ℂ :=
  Matrix.trace ((L - x • Q) * J * (L + (1 - x) • Q) * K)

/-- Sign averaging removes the terms with exactly one loop-momentum factor. -/
theorem qed_polarization_even_trace (L Q J K : Matrix (Fin 4) (Fin 4) ℂ) (x : ℂ) :
    (qedShiftedPolarizationTrace L Q J K x +
      qedShiftedPolarizationTrace (-L) Q J K x) / 2 =
      Matrix.trace (L * J * L * K) - x * (1 - x) * Matrix.trace (Q * J * Q * K) := by
  sorry

/-- Even part of the shifted vacuum-polarization spin numerator in signature (+,−,−,−). -/
theorem qed_polarization_dirac_trace (l q j k : Lorentz.Vector) (x : ℝ) :
    (qedShiftedPolarizationTrace (partonSlash l) (partonSlash q) (partonSlash j)
      (partonSlash k) x +
    qedShiftedPolarizationTrace (-partonSlash l) (partonSlash q) (partonSlash j)
      (partonSlash k) x) / 2 =
      4 * ((⟪l, j⟫ₘ : ℂ) * ⟪l, k⟫ₘ - (⟪l, l⟫ₘ : ℂ) * ⟪j, k⟫ₘ +
        (⟪l, k⟫ₘ : ℂ) * ⟪j, l⟫ₘ) -
      4 * (x : ℂ) * (1 - x) *
        ((⟪q, j⟫ₘ : ℂ) * ⟪q, k⟫ₘ - (⟪q, q⟫ₘ : ℂ) * ⟪j, k⟫ₘ +
          (⟪q, k⟫ₘ : ℂ) * ⟪j, q⟫ₘ) := by
  sorry

end Coelestis.QuantumFieldTheory
