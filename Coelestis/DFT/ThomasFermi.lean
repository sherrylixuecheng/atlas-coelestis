import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Atomic Thomas–Fermi scaling (DF-01)

For a single nucleus at the origin, use the three-dimensional, spin-degenerate
Thomas–Fermi functional in Hartree atomic units. A dilation by a positive factor
`a` sends the charge to `a³ Z` and the density to `x ↦ a⁶ ρ(a x)`. Its particle
number is multiplied by `a³` and all three energy terms by `a⁷`, as follows from
the Lebesgue change of variables and the homogeneity of the Coulomb kernel.

This is the atomic specialization of the exact scaling in Lieb–Simon (1977),
Sec. I.2, Eqs. (9a)–(9c). It does not establish minimizer existence, quantum large-charge
asymptotics, or molecular nonbinding.
-/

noncomputable section

namespace Coelestis.DFT

open MeasureTheory

/-- Physical space with its Euclidean norm and Lebesgue measure. -/
abbrev TFSpace := EuclideanSpace ℝ (Fin 3)

/-- The spin-degenerate kinetic coefficient in Hartree atomic units. -/
def tfKineticCoefficient : ℝ := 3 / 10 * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- The Coulomb kernel. Its value at the singular point is immaterial to the integrals. -/
def tfCoulomb (x : TFSpace) : ℝ := ‖x‖⁻¹

/-- The double-integral integrand, with the pair-counting factor kept in the energy. -/
def tfRepulsionIntegrand (ρ : TFSpace → ℝ) (xy : TFSpace × TFSpace) : ℝ :=
  ρ xy.1 * ρ xy.2 * tfCoulomb (xy.1 - xy.2)

/-- A nonnegative fixed-mass density with all energy terms finite. -/
def tfAdmissible (N : ℝ) (ρ : TFSpace → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ (∫ x, ρ x) = N ∧
    Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) ∧
    Integrable (fun x => ρ x * tfCoulomb x) ∧
    Integrable (tfRepulsionIntegrand ρ)

/-- The atomic Thomas–Fermi energy at nuclear charge `Z`. -/
def tfAtomicEnergy (Z : ℝ) (ρ : TFSpace → ℝ) : ℝ :=
  tfKineticCoefficient * (∫ x, ρ x ^ (5 / 3 : ℝ)) -
    Z * (∫ x, ρ x * tfCoulomb x) +
    (1 / 2) * ∫ xy, tfRepulsionIntegrand ρ xy

/-- Density scaling for simultaneous change of length and particle number. -/
def tfScaleDensity (a : ℝ) (ρ : TFSpace → ℝ) (x : TFSpace) : ℝ :=
  a ^ 6 * ρ (a • x)

private theorem tfKinetic_scale_point {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    (a ^ 6 * r) ^ (5 / 3 : ℝ) = a ^ 10 * r ^ (5 / 3 : ℝ) := by
  rw [Real.mul_rpow (by positivity) hr, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num

private theorem tfCoulomb_scale {a : ℝ} (ha : 0 < a) (x : TFSpace) :
    tfCoulomb x = a * tfCoulomb (a • x) := by
  rw [tfCoulomb, tfCoulomb, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_inv_rev]
  rw [← mul_assoc, mul_comm a ‖x‖⁻¹, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]

private theorem tfAttraction_scale_point {a : ℝ} (ha : 0 < a) (ρ : TFSpace → ℝ)
    (x : TFSpace) :
    tfScaleDensity a ρ x * tfCoulomb x = a ^ 7 * (ρ (a • x) * tfCoulomb (a • x)) := by
  conv_lhs => rw [tfScaleDensity, tfCoulomb_scale ha x]
  ring

private theorem tfRepulsion_scale_point {a : ℝ} (ha : 0 < a) (ρ : TFSpace → ℝ)
    (xy : TFSpace × TFSpace) :
    tfRepulsionIntegrand (tfScaleDensity a ρ) xy = a ^ 13 * tfRepulsionIntegrand ρ (a • xy) := by
  rcases xy with ⟨x, y⟩
  simp only [tfRepulsionIntegrand, tfScaleDensity, Prod.smul_mk]
  rw [← smul_sub, tfCoulomb_scale ha (x - y)]
  ring

private theorem tfSpace_finrank : Module.finrank ℝ TFSpace = 3 := by
  simp [TFSpace]

private instance : (volume : Measure (TFSpace × TFSpace)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure volume volume

private theorem tfPair_finrank : Module.finrank ℝ (TFSpace × TFSpace) = 6 := by
  simp [Module.finrank_prod]

/-- Scaling maps admissible mass-`N` densities to admissible mass-`a³ N` densities. -/
theorem tfAdmissible_scale {a N : ℝ} {ρ : TFSpace → ℝ} (ha : 0 < a)
    (hρ : tfAdmissible N ρ) : tfAdmissible (a ^ 3 * N) (tfScaleDensity a ρ) := by
  rcases hρ with ⟨hNonneg, hMass, hN, hKinetic, hAttraction, hRepulsion⟩
  refine ⟨fun x => mul_nonneg (pow_nonneg ha.le _) (hNonneg _),
    (hMass.comp_smul ha.ne').const_mul _, ?_, ?_, ?_, ?_⟩
  · unfold tfScaleDensity
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume ρ a (hR := ha.le),
      tfSpace_finrank, smul_eq_mul, hN]
    field_simp
  · simp_rw [tfScaleDensity, tfKinetic_scale_point ha (hNonneg _)]
    exact (hKinetic.comp_smul ha.ne').const_mul _
  · simp_rw [tfAttraction_scale_point ha]
    exact (hAttraction.comp_smul ha.ne').const_mul _
  · rw [show tfRepulsionIntegrand (tfScaleDensity a ρ) =
        (fun xy => a ^ 13 * tfRepulsionIntegrand ρ (a • xy)) from
      funext (tfRepulsion_scale_point ha ρ)]
    exact (hRepulsion.comp_smul ha.ne').const_mul _

/-- Exact atomic Thomas–Fermi functional scaling under `Z ↦ a³ Z`. -/
theorem tfAtomicEnergy_scale {a Z N : ℝ} {ρ : TFSpace → ℝ} (ha : 0 < a)
    (hρ : tfAdmissible N ρ) :
    tfAtomicEnergy (a ^ 3 * Z) (tfScaleDensity a ρ) = a ^ 7 * tfAtomicEnergy Z ρ := by
  have hKinetic :
      (∫ x, tfScaleDensity a ρ x ^ (5 / 3 : ℝ)) =
        a ^ 7 * ∫ x, ρ x ^ (5 / 3 : ℝ) := by
    simp_rw [tfScaleDensity, tfKinetic_scale_point ha (hρ.1 _)]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun x => ρ x ^ (5 / 3 : ℝ)) a (hR := ha.le),
      tfSpace_finrank, smul_eq_mul]
    field_simp
  have hAttraction :
      (∫ x, tfScaleDensity a ρ x * tfCoulomb x) = a ^ 4 * ∫ x, ρ x * tfCoulomb x := by
    simp_rw [tfAttraction_scale_point ha]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun x => ρ x * tfCoulomb x) a (hR := ha.le),
      tfSpace_finrank, smul_eq_mul]
    field_simp
  have hRepulsion :
      (∫ xy, tfRepulsionIntegrand (tfScaleDensity a ρ) xy) =
        a ^ 7 * ∫ xy, tfRepulsionIntegrand ρ xy := by
    simp_rw [tfRepulsion_scale_point ha]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ a (hR := ha.le),
      tfPair_finrank, smul_eq_mul]
    field_simp
  unfold tfAtomicEnergy
  rw [hKinetic, hAttraction, hRepulsion]
  ring

/-- The set of Thomas–Fermi energies of admissible densities of particle number `N`. -/
def tfAtomicEnergyValues (Z N : ℝ) : Set ℝ :=
  tfAtomicEnergy Z '' {ρ | tfAdmissible N ρ}

/-- Atomic variational energy at fixed particle number, defined as an infimum. -/
def tfAtomicGroundEnergy (Z N : ℝ) : ℝ := sInf (tfAtomicEnergyValues Z N)

private theorem tfScaleDensity_inv {a : ℝ} (ha : 0 < a) (ρ : TFSpace → ℝ) :
    tfScaleDensity a (tfScaleDensity a⁻¹ ρ) = ρ := by
  funext x
  simp [tfScaleDensity, smul_smul, ha.ne', inv_pow]

/-- The atomic variational energy scales by `a⁷` when charge and particle number
are both multiplied by `a³`, provided the original infimum is real. -/
theorem tfAtomicGroundEnergy_scale {a Z N : ℝ} (ha : 0 < a)
    (hNonempty : (tfAtomicEnergyValues Z N).Nonempty)
    (hBounded : BddBelow (tfAtomicEnergyValues Z N)) :
    tfAtomicGroundEnergy (a ^ 3 * Z) (a ^ 3 * N) = a ^ 7 * tfAtomicGroundEnergy Z N := by
  have hValues :
      tfAtomicEnergyValues (a ^ 3 * Z) (a ^ 3 * N) =
        (fun E => a ^ 7 * E) '' tfAtomicEnergyValues Z N := by
    ext E
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      change tfAdmissible (a ^ 3 * N) ρ at hρ
      have hInv := tfAdmissible_scale (inv_pos.mpr ha) hρ
      have hMass : (a⁻¹) ^ 3 * (a ^ 3 * N) = N := by field_simp
      rw [hMass] at hInv
      refine ⟨_, ⟨_, hInv, rfl⟩, ?_⟩
      change a ^ 7 * tfAtomicEnergy Z (tfScaleDensity a⁻¹ ρ) = _
      rw [← tfAtomicEnergy_scale ha hInv, tfScaleDensity_inv ha]
    · rintro ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
      exact ⟨_, tfAdmissible_scale ha hρ, tfAtomicEnergy_scale ha hρ⟩
  rw [tfAtomicGroundEnergy, hValues]
  exact ((OrderIso.mulLeft₀ (a ^ 7) (pow_pos ha _)).map_csInf' hNonempty hBounded).symm

end Coelestis.DFT
