import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elastic electron scattering with recoil (NP-21)

In the lab frame take a target initially at rest with mass M and incoming
and outgoing massless lepton energies E and E′. Write s = sin²(θ/2),
d = k·k′ = Q²/2 and Q² = −(k−k′)² in the (+,−,−,−) convention.
The elastic shell gives d = M(E−E′), and the massless lepton momenta give
d = 2EE′s. These scalar relations are inputs.

Use the spin-summed, initial-lepton-spin-averaged Born trace contracted
against the target current built from J = p + p′. The scalar charge
numerator and laboratory phase-space prefactor are supplied in their
invariant forms. In the spin-1/2 case the supplied on-shell target
tensor is A J⊗J + G_M²(q⊗q − Q²g), with A = (G_E²+τG_M²)/(1+τ)
and τ = Q²/(4M²); the lepton tensor is transverse and has trace −4d.
The resulting algebra gives the Mott factor and the Rosenbluth form,
including a formula finite at backward scattering.

The form factors are supplied at the transfer under consideration.
The density Fourier transform, spinor trace and phase-space derivations,
two-photon exchange and Coulomb distortion are outside this calculation.
-/

namespace Coelestis.NuclearPhysics

/-- Charge-current contraction L(J,J) with J = p + p′, in lab invariants.
Here k·J = 2ME−d, k′·J = 2ME′+d and J² = 4M²+2d. -/
noncomputable def elasticChargeNumerator (M E E' d : ℝ) : ℝ :=
  4 * (2 * M * E - d) * (2 * M * E' + d) - 2 * d * (4 * M^2 + 2 * d)

/-- Convert the spin-averaged current numerator to the lab differential cross
section, in natural units. The factor (2d)² is Q⁴. -/
noncomputable def elasticBornCrossSection (α M E E' d numerator : ℝ) : ℝ :=
  α^2 / (4 * M^2 * (2 * d)^2) * (E' / E)^2 * numerator

/-- The massless laboratory elastic shell fixes the scattered energy. -/
theorem elastic_electron_recoil (M E E' s : ℝ)
    (hM : 0 < M) (hE : 0 < E) (hs : 0 ≤ s)
    (hShell : M * (E - E') = 2 * E * E' * s) :
    E' = E / (1 + 2 * E * s / M) := by
  have hDenom : 0 < 1 + 2 * E * s / M := by positivity
  apply (eq_div_iff hDenom.ne').2
  field_simp
  linear_combination -hShell

/-- The spin-zero Born cross section is the recoil-corrected Mott factor
times the supplied squared modulus of the charge form factor. -/
theorem mott_spin_zero_cross_section (α M E E' s d formSq : ℝ)
    (hM : 0 < M) (hE : 0 < E) (hE' : 0 < E') (hs : 0 < s)
    (hShell : d = M * (E - E')) (hTransfer : d = 2 * E * E' * s) :
    elasticBornCrossSection α M E E' d (formSq * elasticChargeNumerator M E E' d) =
      α^2 / (4 * E^2 * s^2) * (E' / E) * (1 - s) * formSq := by
  have hNumerator : elasticChargeNumerator M E E' d = 16 * M^2 * E * E' * (1 - s) := by
    unfold elasticChargeNumerator
    linear_combination -8 * d * hShell - 8 * M^2 * hTransfer
  rw [hNumerator, hTransfer]
  unfold elasticBornCrossSection
  field_simp
  ring

/-- The supplied spin-1/2 Born numerator yields the Rosenbluth cross section.
The first form applies also at θ = π. Away from θ = π the normalized angular
dependence has the intercept A and slope 2τG_M² in s/(1−s) = tan²(θ/2). -/
theorem rosenbluth_spin_half_cross_section (α M E E' s d GE GM : ℝ)
    (hM : 0 < M) (hE : 0 < E) (hE' : 0 < E') (hs : 0 < s)
    (hShell : d = M * (E - E')) (hTransfer : d = 2 * E * E' * s) :
    let τ := d / (2 * M^2)
    let A := (GE^2 + τ * GM^2) / (1 + τ)
    let K := α^2 / (4 * E^2 * s^2) * (E' / E)
    let σ := elasticBornCrossSection α M E E' d
      (A * elasticChargeNumerator M E E' d + 8 * d^2 * GM^2)
    σ = K * ((1 - s) * A + 2 * τ * s * GM^2) ∧
      (s ≠ 1 → σ = (K * (1 - s)) * (A + 2 * τ * GM^2 * (s / (1 - s)))) := by
  dsimp only
  have hCharge := mott_spin_zero_cross_section α M E E' s d
    ((GE^2 + d / (2 * M^2) * GM^2) / (1 + d / (2 * M^2))) hM hE hE' hs hShell hTransfer
  have hMagnetic : elasticBornCrossSection α M E E' d (8 * d^2 * GM^2) =
      (α^2 / (4 * E^2 * s^2) * (E' / E)) * (2 * (d / (2 * M^2)) * s * GM^2) := by
    rw [hTransfer]
    unfold elasticBornCrossSection
    field_simp
    ring
  have hCrossSection :
      elasticBornCrossSection α M E E' d
        (((GE^2 + d / (2 * M^2) * GM^2) / (1 + d / (2 * M^2))) *
          elasticChargeNumerator M E E' d + 8 * d^2 * GM^2) =
        (α^2 / (4 * E^2 * s^2) * (E' / E)) *
          ((1 - s) * ((GE^2 + d / (2 * M^2) * GM^2) / (1 + d / (2 * M^2))) +
            2 * (d / (2 * M^2)) * s * GM^2) := by
    simp only [elasticBornCrossSection, mul_add] at hCharge hMagnetic ⊢
    rw [hCharge, hMagnetic]
    ring
  refine ⟨hCrossSection, ?_⟩
  intro hAngle
  have hCos : 1 - s ≠ 0 := sub_ne_zero.mpr hAngle.symm
  rw [hCrossSection]
  have hTan : (s / (1 - s)) * (1 - s) = s := div_mul_cancel₀ _ hCos
  linear_combination
    -(α^2 / (4 * E^2 * s^2) * (E' / E)) * (2 * (d / (2 * M^2)) * GM^2) * hTan

end Coelestis.NuclearPhysics
