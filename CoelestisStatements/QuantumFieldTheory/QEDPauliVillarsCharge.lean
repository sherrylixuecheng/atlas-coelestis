import CoelestisStatements.QuantumFieldTheory.QEDPauliVillarsWard
import CoelestisStatements.QuantumFieldTheory.QEDVacuumPolarizationBeta

/-!
# QF-13 draft · Massless Euclidean QED charge from the subtracted Pauli–Villars scalar

The charge-factored, angularly reduced Euclidean tensor has auxiliary squared
masses M and 2M. At each interior Feynman parameter the radial cutoff is removed
at fixed M > 0. Compare the scalar at Q² = 1 and Q² = exp(2t), where t is log
scale relative to the reference. The massless logarithms leave 2t and the heavy
logarithms have a uniform O(1/M) remainder on the parameter interval.

The one-loop matching prescription adds the change of the charge-factored
scalar (target minus reference) to the reference inverse charge squared. The
positive square-root branch gives the charge. The beta function is the
derivative of the limiting charge on this branch. The prescription is an
input from perturbative charge renormalization. A Minkowski loop derivation
and higher-loop matching are outside this model.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Scalar density, reference minus target, after radial cutoff removal. -/
noncomputable def qedPVSubtractedDensity (t M x : ℝ) : ℝ :=
  let w := x * (1 - x)
  (1 / (2 * Real.pi ^ 2)) * (w * (qedPVRadial w M -
    qedPVRadial (Real.exp (2 * t) * w) M))

/-- Reference-subtracted Pauli–Villars scalar. -/
noncomputable def qedPVSubtractedPolarization (t M : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, qedPVSubtractedDensity t M x

/-- Charge under reference matching on the positive inverse-square branch. -/
noncomputable def qedPVRunningCharge (e₀ t M : ℝ) : ℝ :=
  (Real.sqrt (e₀⁻¹ ^ 2 - qedPVSubtractedPolarization t M))⁻¹

/-- The normalized off-diagonal cutoff tensors give the subtracted density
when the radial cutoff tends to infinity at fixed regulator masses. -/
theorem qed_pv_reference_density_radial_limit {i j : Fin 1 ⊕ Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (t : ℝ) {x M : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hM : 0 < M) (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ i * q₀ j ≠ 0) (hoff : q i * q j ≠ 0) :
    Tendsto (fun Λ =>
      qedPVPolarizationCutoff q₀ i j (x * (1 - x)) M Λ / -(q₀ i * q₀ j) -
      qedPVPolarizationCutoff q i j (x * (1 - x)) M Λ / -(q i * q j))
      atTop (𝓝 (qedPVSubtractedDensity t M x)) := by
  sorry

/-- The heavy-mass limit recovers the massless one-loop polarization logarithm. -/
theorem qed_pv_reference_polarization_limit (t : ℝ) :
    Tendsto (qedPVSubtractedPolarization t) atTop (𝓝 (qedPolarizationLog t)) := by
  sorry

/-- On the limiting positive branch the regulated charges eventually have
positive inverse square, converge, and their limiting trajectory has the
one-loop beta function. -/
theorem qed_pv_charge_limit_beta (e₀ t : ℝ)
    (hBranch : 0 < e₀⁻¹ ^ 2 - qedPolarizationLog t) :
    (∀ᶠ M in atTop, 0 < e₀⁻¹ ^ 2 - qedPVSubtractedPolarization t M) ∧
    Tendsto (qedPVRunningCharge e₀ t) atTop (𝓝 (qedOneLoopCharge e₀ t)) ∧
    HasDerivAt (qedOneLoopCharge e₀) ((qedOneLoopCharge e₀ t) ^ 3 / (12 * Real.pi ^ 2)) t := by
  sorry

/-- At the reference scale, matching gives the chosen positive charge at every regulator value. -/
theorem qed_pv_running_charge_reference {e₀ : ℝ} (he₀ : 0 < e₀) (M : ℝ) :
    qedPVRunningCharge e₀ 0 M = e₀ := by
  sorry

end Coelestis.QuantumFieldTheory
