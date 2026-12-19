import CoelestisStatements.QuantumFieldTheory.QEDSpacelikeLoopAssembly

/-!
# QF-13 draft · Exchanging the spacelike one-loop prescription and spatial integration

For a massless off-diagonal spinor loop with zero external energy, the
three Pauli–Villars species have squared masses 0, M and 2M and weights
1, −2 and 1. At finite M, first integrate real Lorentzian energy against
the common +iε prescription. The resulting function of spatial momentum
is integrable for ε > 0. Its integral converges to the integral of the
energy boundary value. Wick rotation, an exact majorant from the
zero-prescription Euclidean Pauli–Villars kernel, and dominated
convergence justify this order of integration. Reference subtraction
recovers the polarization used in the one-loop charge and beta function.
The Lorentzian integral here is iterated, with energy first.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- The finite-prescription Pauli–Villars integral over real energy at fixed
spatial momentum. -/
noncomputable def qedPVSpacelikeRegulatedEnergyFirst
    (i j : Fin 3) (q : Lorentz.Vector) (M ε : ℝ) (k : Fin 3 → ℝ) : ℂ :=
  ∫ t : ℝ, qedSpacelikeSpeciesEnergy i j q 0 k ε t -
    2 * qedSpacelikeSpeciesEnergy i j q M k ε t +
    qedSpacelikeSpeciesEnergy i j q (2 * M) k ε t

/-- The spatial integral can be formed at positive ε before taking the
prescription limit, with the same value as the integrated energy boundary. -/
theorem qed_spacelike_pv_prescription_exchange {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hqTime : q (Sum.inl 0) = 0)
    (hq : 0 < qedPVQSq q) {M : ℝ} (hM : 0 ≤ M) :
    (∀ ε : ℝ, 0 < ε → Integrable (qedPVSpacelikeRegulatedEnergyFirst i j q M ε)) ∧
    Tendsto (fun ε : ℝ => ∫ k, qedPVSpacelikeRegulatedEnergyFirst i j q M ε k)
      (𝓝[>] 0) (𝓝 (∫ k, qedPVSpacelikeEnergyFirst i j q M k)) := by
  sorry

/-- Remove the Wick Jacobian through the imaginary part, then use the
same loop measure and off-diagonal projection as at the prescription boundary. -/
noncomputable def qedPVSpacelikeRegulatedScalar
    (i j : Fin 3) (q : Lorentz.Vector) (M ε : ℝ) : ℝ :=
  (∫ k, qedPVSpacelikeRegulatedEnergyFirst i j q M ε k).im /
    (2 * Real.pi) ^ 4 / -(q (Sum.inr i) * q (Sum.inr j))

/-- At fixed Pauli–Villars scale the integrated Lorentzian loop gives the
reference-subtracted polarization after removing the energy prescription.
Taking the regulator-mass limit subsequently gives the running charge and
its one-loop beta function on the positive branch. -/
theorem qed_spacelike_pv_prescription_charge_beta {i j : Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (e₀ t : ℝ)
    (hqTime₀ : q₀ (Sum.inl 0) = 0) (hqTime : q (Sum.inl 0) = 0)
    (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hoff : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (hBranch : 0 < e₀⁻¹ ^ 2 - qedPolarizationLog t) :
    (∀ M : ℝ, 0 < M →
      Tendsto (fun ε => qedPVSpacelikeRegulatedScalar i j q₀ M ε -
        qedPVSpacelikeRegulatedScalar i j q M ε)
      (𝓝[>] 0) (𝓝 (qedPVSubtractedPolarization t M))) ∧
    Tendsto (qedPVRunningCharge e₀ t)
      atTop (𝓝 (qedOneLoopCharge e₀ t)) ∧
    HasDerivAt (qedOneLoopCharge e₀)
      ((qedOneLoopCharge e₀ t) ^ 3 / (12 * Real.pi ^ 2)) t := by
  sorry

end Coelestis.QuantumFieldTheory
