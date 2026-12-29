import Coelestis.Bonding.MolecularVirialEnergyCurve
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Tests for CB-16 · Molecular virial theorem on the ground-state energy curve

Witness: no electrons (`N = 0`, `d = 0`), unit nuclear charges at `0` and `R e` (`e` the first
unit vector of `ℝ³`). The configuration space is a point of unit measure, the potential at bond
length `r` is the nuclear repulsion `1/r`, every normalized state has energy `1/r`, and the
ground-state energy curve is `E r = 1/r`.

1. **Known answer (energy curve)**: every admissible state at `r` has energy `r⁻¹`.
2. **Known answer (inverse dilation)**: `U_{2⁻¹}` of the constant state is admissible at bond
   length `2` and has energy `1/2` there.
3. **Non-vacuity**: `ψ ≡ 1`, `E r = 1/r` satisfies every hypothesis of
   `diatomic_molecular_virial_energy_curve` at `R = 1`, and the conclusion reads
   `2 · 0 + 1 = −1 · (−1)`.

The witness is degenerate (no electrons), as the theorem needs an attained ground state of the
Coulomb Hamiltonian, which cannot be constructed here for `N ≥ 1`.
-/

set_option autoImplicit false

namespace Coelestis.Bonding.CB16EnergyCurveTest

open MeasureTheory Filter
open scoped Topology

private noncomputable def e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private def P0 : Fin 0 → EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fun i => i.elim0

private noncomputable def nuclei : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, e]

private theorem point_eq_zero (v : EuclideanSpace ℝ (Fin 0)) : v = 0 := by
  ext i; exact i.elim0

private theorem volume_univ_point : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  have h := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
    (s := (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at h
  rw [← h, MeasureTheory.volume_pi, Measure.pi_univ]
  simp

private instance finitePoint : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) :=
  ⟨by rw [volume_univ_point]; exact ENNReal.one_lt_top⟩

private theorem integral_point (f : EuclideanSpace ℝ (Fin 0) → ℝ) :
    ∫ x, f x = f 0 := by
  have hf : f = fun _ => f 0 := by
    funext x; rw [point_eq_zero x]
  rw [hf, integral_const, measureReal_def, volume_univ_point]
  simp

private theorem fderiv_point (φ : EuclideanSpace ℝ (Fin 0) → ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    fderiv ℝ φ x = 0 := by
  ext v
  rw [point_eq_zero v, map_zero, map_zero]

private theorem coulomb_point (r : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    diatomicCoulomb P0 ![1, 1] nuclei r x = r⁻¹ := by
  have he : ‖e‖ = 1 := by simp [e]
  simp [diatomicCoulomb, nuclei, he]

private theorem kinetic_point (φ : EuclideanSpace ℝ (Fin 0) → ℝ) : kineticForm φ = 0 := by
  simp [kineticForm, fderiv_point]

private theorem trial_one (r : ℝ) : IsCoulombTrialState (diatomicCoulomb P0 ![1, 1] nuclei r)
    (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)) := by
  refine ⟨differentiable_const _, ?_, ?_, ?_⟩
  · rw [integral_point]; norm_num
  · simp only [fderiv_point, norm_zero]
    exact integrable_const _
  · exact integrable_const _

/-- Test 1: every admissible state at bond length `r` has energy `r⁻¹`. -/
theorem energy_point (r : ℝ) (φ : EuclideanSpace ℝ (Fin 0) → ℝ)
    (hφ : IsCoulombTrialState (diatomicCoulomb P0 ![1, 1] nuclei r) φ) :
    kineticForm φ + potentialForm (diatomicCoulomb P0 ![1, 1] nuclei r) φ = r⁻¹ := by
  rw [kinetic_point, potentialForm]
  simp only [coulomb_point]
  rw [integral_const_mul, hφ.2.1]
  ring

/-- Test 2: the inverse dilation of the constant state is admissible at `2` with energy `1/2`. -/
example : kineticForm (electronDilation (2 : ℝ)⁻¹ (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ))) +
    potentialForm (diatomicCoulomb P0 ![1, 1] nuclei (2 * 1))
      (electronDilation (2 : ℝ)⁻¹ (fun _ => 1)) = 1 / 2 := by
  rw [energy_point _ _ (electronDilation_inv_isCoulombTrialState P0 ![1, 1] nuclei 1 2
    (by norm_num) _ (trial_one 1))]
  norm_num

/-- Test 3: the constant state and the curve `1/r` satisfy every hypothesis. -/
example : 2 * kineticForm (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)) +
    potentialForm (diatomicCoulomb P0 ![1, 1] nuclei 1) (fun _ => 1) = -1 * (-1) := by
  have hderiv : HasDerivAt (fun r : ℝ => r⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  refine diatomic_molecular_virial_energy_curve P0 ![1, 1] nuclei (fun _ => 1)
    (fun r => r⁻¹) 1 (-1) (trial_one 1) ?_ ?_ hderiv
  · rw [energy_point 1 _ (trial_one 1)]
  · exact Eventually.of_forall fun r φ hφ => (energy_point r φ hφ).ge

end Coelestis.Bonding.CB16EnergyCurveTest
