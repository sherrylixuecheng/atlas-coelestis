import CoelestisStatements.QuantumFieldTheory.QEDSpacelikeWick

/-!
# QF-13 draft · Energy-first spacelike Pauli–Villars loop

The original Feynman representation has zero external energy. The +iε limit
is taken at fixed spatial momentum away from two Lebesgue-null exceptions.
On the Euclidean product measure, the three species are combined before
unbounded integration. Radial bounds control the unsymmetrized kernel at
the massless endpoints. Fubini, translation and reflection give the even
off-diagonal coefficient and its unit-scale subtraction. The existing
one-loop charge matching prescription gives the beta function.

The integration on the Lorentzian side uses fixed-spatial energy boundary
values. The prescription limit precedes the spatial integral.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Absolute joint integrability of centered Pauli–Villars kernels with a
numerator bounded by the sum of the common denominator and the radius. -/
theorem qed_centered_pv_joint_integrable
    (N : ℝ × EuclideanSpace ℝ (Fin 1 ⊕ Fin 3) → ℝ) (hN : Measurable N)
    {C S M : ℝ} (hC : 0 ≤ C) (hS : 0 < S) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ l,
      ‖N (x, l)‖ ≤ C * (‖l‖ ^ 2 + x * (1 - x) * S + ‖l‖)) :
    Integrable (fun z => N z * qedPVInverseSquare
      (‖z.2‖ ^ 2 + z.1 * (1 - z.1) * S) M)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  sorry

/-- The Feynman routing is measure preserving on the parameter–momentum
product: the translation may depend on the Feynman parameter. -/
theorem qed_euclidean_joint_routing
    (q : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) :
    MeasurePreserving
      (fun z : ℝ × EuclideanSpace ℝ (Fin 1 ⊕ Fin 3) => (z.1, z.2 + z.1 • q))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  sorry

abbrev QEDLoopMomentum := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)

/-- The off-diagonal numerator in the original loop routing. -/
noncomputable def qedLoopNumerator (i j : Fin 3) (q k : QEDLoopMomentum) : ℝ :=
  4 * (k (Sum.inr i) * (k (Sum.inr j) + q (Sum.inr j)) +
    (k (Sum.inr i) + q (Sum.inr i)) * k (Sum.inr j))

/-- The pointwise combined Euclidean kernel with the original routing. -/
noncomputable def qedPVUnshiftedOffDiagonal
    (i j : Fin 3) (q : QEDLoopMomentum) (M : ℝ) (z : ℝ × QEDLoopMomentum) : ℝ :=
  qedLoopNumerator i j q z.2 * qedPVInverseSquare
    (z.1 * ‖z.2 + q‖ ^ 2 + (1 - z.1) * ‖z.2‖ ^ 2) M

/-- Absolute integrability of the unshifted, unsymmetrized off-diagonal
Pauli–Villars combination in the parameter and all four Euclidean momenta. -/
theorem qed_euclidean_unshifted_pv_joint_integrable (i j : Fin 3)
    (q : QEDLoopMomentum) (hq : q ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (qedPVUnshiftedOffDiagonal i j q M)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  sorry

/-- Both Euclidean integration orders agree with the integral of the
translated and reflected component used in the radial Ward reduction. -/
theorem qed_euclidean_pv_fubini_radial {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : 0 < qedPVQSq q) {M : ℝ} (hM : 0 ≤ M) :
    IntegrableOn (fun x => ∫ l, qedPVCenteredOffDiagonal i j q x M l) (Ioo (0 : ℝ) 1) ∧
    (∫ k : QEDLoopMomentum, ∫ x in Ioo (0 : ℝ) 1,
      qedPVUnshiftedOffDiagonal i j (Lorentz.Vector.equivEuclid 3 q) M (x, k)) =
    ∫ x in Ioo (0 : ℝ) 1, ∫ l, qedPVCenteredOffDiagonal i j q x M l := by
  sorry

/-- The original Euclidean propagator pair, summed over the three species
with coefficients 1, −2, 1 before any unbounded integration. -/
noncomputable def qedPVOriginalEuclidean (i j : Fin 3) (q : QEDLoopMomentum)
    (M : ℝ) (k : QEDLoopMomentum) : ℝ :=
  let G := fun s => 1 / ((‖k + q‖ ^ 2 + s) * (‖k‖ ^ 2 + s))
  qedLoopNumerator i j q k * (G 0 - 2 * G M + G (2 * M))

/-- The Feynman parameter gives the original Pauli–Villars propagator
combination at each momentum away from the two massless poles. -/
theorem qed_euclidean_pv_combine (i j : Fin 3) (k q : QEDLoopMomentum)
    (hk : k ≠ 0) (hkq : k + q ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    (∫ x in Ioo (0 : ℝ) 1, qedPVUnshiftedOffDiagonal i j q M (x, k)) =
      qedPVOriginalEuclidean i j q M k := by
  sorry

/-- The full, unsubtracted Euclidean loop is absolutely integrable after
combining the three Pauli–Villars species. Its value is the integral of the
centered off-diagonal radial component. -/
theorem qed_euclidean_pv_original_radial {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : 0 < qedPVQSq q) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (qedPVOriginalEuclidean i j (Lorentz.Vector.equivEuclid 3 q) M) ∧
    (∫ k, qedPVOriginalEuclidean i j (Lorentz.Vector.equivEuclid 3 q) M k) =
      ∫ x in Ioo (0 : ℝ) 1, ∫ l, qedPVCenteredOffDiagonal i j q x M l := by
  sorry

/-- Euclidean energy and spatial coordinates carry the product Lebesgue measure. -/
noncomputable def qedEnergySpaceCoordinates :
    ℝ × (Fin 3 → ℝ) ≃ᵐ QEDLoopMomentum :=
  ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.prodCongr
      (MeasurableEquiv.refl (Fin 3 → ℝ))).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin 3 => ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 ((Fin 1 ⊕ Fin 3) → ℝ)))

theorem qed_energy_space_coordinates_preserving :
    MeasurePreserving qedEnergySpaceCoordinates := by
  sorry

/-- The two spatial momenta where one massless energy vanishes lie in a
pair of singletons, hence are negligible for Lebesgue integration. -/
theorem qed_massless_spatial_exceptional_null (q : Fin 3 → ℝ) :
    ∀ᵐ k : Fin 3 → ℝ ∂volume, k ≠ 0 ∧ k + q ≠ 0 := by
  sorry

/-- The energy boundary value is taken at fixed spatial momentum. The
spatial integral is formed only after this limit. -/
noncomputable def qedPVSpacelikeEnergyFirst
    (i j : Fin 3) (q : Lorentz.Vector) (M : ℝ) (k : Fin 3 → ℝ) : ℂ :=
  let Q := Lorentz.Vector.equivEuclid 3 q
  Complex.I * (↑(∫ t : ℝ, qedPVOriginalEuclidean i j Q M (qedEnergySpaceCoordinates (t, k))) : ℂ)

/-- The prescription-free Euclidean energy representation integrated over
spatial momentum gives the same scalar component as the radial reduction. -/
theorem qed_euclidean_energy_first_radial {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : 0 < qedPVQSq q) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (qedPVSpacelikeEnergyFirst i j q M) ∧
    (∫ k, qedPVSpacelikeEnergyFirst i j q M k) =
      Complex.I * (↑(∫ x in Ioo (0 : ℝ) 1, ∫ l,
        qedPVCenteredOffDiagonal i j q x M l) : ℂ) := by
  sorry

/-- The original fermion pair in the frame with zero external energy.
The mass argument is squared mass. Both propagators carry the same +iε. -/
noncomputable def qedSpacelikeSpeciesEnergy
    (i j : Fin 3) (q : Lorentz.Vector) (s : ℝ) (k : Fin 3 → ℝ) (ε t : ℝ) : ℂ :=
  let Q := Lorentz.Vector.equivEuclid 3 q
  let a := (∑ n : Fin 3, k n ^ 2) + s
  let b := (∑ n : Fin 3, (k n + q (Sum.inr n)) ^ 2) + s
  let N := qedLoopNumerator i j Q (qedEnergySpaceCoordinates (0, k))
  qedTwoPropagatorEnergy N a b ε t

/-- For almost every spatial momentum, the real-axis energy integral of the
Pauli–Villars sum tends to its Wick-rotated representation. -/
theorem qed_spacelike_pv_energy_boundary_ae (i j : Fin 3)
    (q : Lorentz.Vector) (hqTime : q (Sum.inl 0) = 0) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ k : Fin 3 → ℝ ∂volume,
      Tendsto (fun ε : ℝ => ∫ t : ℝ, qedSpacelikeSpeciesEnergy i j q 0 k ε t -
        2 * qedSpacelikeSpeciesEnergy i j q M k ε t +
        qedSpacelikeSpeciesEnergy i j q (2 * M) k ε t)
        (𝓝[>] 0) (𝓝 (qedPVSpacelikeEnergyFirst i j q M k)) := by
  sorry

/-- Remove the overall Wick Jacobian, divide by the loop measure convention
and extract the coefficient from a nonzero spatial off-diagonal component. -/
noncomputable def qedPVSpacelikeScalar (i j : Fin 3) (q : Lorentz.Vector) (M : ℝ) : ℝ :=
  (∫ k, qedPVSpacelikeEnergyFirst i j q M k).im /
    (2 * Real.pi) ^ 4 / -(q (Sum.inr i) * q (Sum.inr j))

/-- The reference-minus-target difference of the original energy-first
loop coefficients agrees with the charge-matching polarization. -/
theorem qed_spacelike_pv_subtraction {i j : Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (t : ℝ) {M : ℝ} (hM : 0 < M)
    (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hoff : q (Sum.inr i) * q (Sum.inr j) ≠ 0) :
    qedPVSpacelikeScalar i j q₀ M - qedPVSpacelikeScalar i j q M =
      qedPVSubtractedPolarization t M := by
  sorry

/-- Reference matching of the energy-first loop gives the cubic beta
function for the massless one-loop running charge on its positive branch. -/
theorem qed_spacelike_pv_charge_beta {i j : Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (e₀ t : ℝ)
    (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hoff : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (hBranch : 0 < e₀⁻¹ ^ 2 - qedPolarizationLog t) :
    Tendsto (fun M => (Real.sqrt (e₀⁻¹ ^ 2 -
      (qedPVSpacelikeScalar i j q₀ M - qedPVSpacelikeScalar i j q M)))⁻¹)
      atTop (𝓝 (qedOneLoopCharge e₀ t)) ∧
    HasDerivAt (qedOneLoopCharge e₀)
      ((qedOneLoopCharge e₀ t) ^ 3 / (12 * Real.pi ^ 2)) t := by
  sorry

end Coelestis.QuantumFieldTheory
