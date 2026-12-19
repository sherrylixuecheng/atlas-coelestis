import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# QF-67: Schwinger term from the static Pauli parameter integral

In on-shell spinor QED with a massless photon, F₂(0) is the static Pauli
form factor, with the Dirac charge normalized by F₁(0) = 1. For the one-loop
term take the parameter representation of Eichmann,
[*Renormalization of QED*](https://cftp.ist.utl.pt/~gernot.eichmann/2015-qft/qft-11.pdf#page=13),
(11.72)–(11.73) as input. Here m > 0 is the fermion pole mass, alpha is
the on-shell fine-structure constant, and z is the photon parameter.

The on-shell denominator at zero momentum transfer is (1-z)²m².
The inner interval has length 1-z, which cancels the remaining denominator
for z ≠ 1. At z = 1 the inner interval collapses and only a null
endpoint differs from the resulting polynomial. The QED vertex projection
and renormalization conditions enter through the supplied parameter formula.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The supplied static one-loop Pauli contribution in the massless-photon case. -/
noncomputable def schwingerPauliParameterIntegral (alpha m : ℝ) : ℝ :=
  (alpha / Real.pi) *
    (∫ z in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1 - z),
      m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2))

/-- Evaluating the static one-loop Pauli parameter integral gives Schwinger's term. -/
theorem schwinger_pauli_parameter_integral (alpha m : ℝ) (hm : 0 < m) :
    schwingerPauliParameterIntegral alpha m = alpha / (2 * Real.pi) := by
  unfold schwingerPauliParameterIntegral
  have hslice : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      (∫ _ in (0 : ℝ)..(1 - z), m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2)) = z := by
    intro z hz
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ne_of_gt hm, sub_ne_zero.mpr hz.2.ne']
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hslice, integral_id]
  ring

end Coelestis.QuantumFieldTheory
