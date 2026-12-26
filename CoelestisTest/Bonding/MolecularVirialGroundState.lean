import Coelestis.Bonding.MolecularVirialGroundState
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Tests for CB-16 · Molecular virial theorem from the variational principle

Witness: no electrons (`N = 0`, `d = 0`), unit nuclear charges at `0` and `R e` (`e` the first
unit vector of `ℝ³`). The configuration space is a point of unit measure, the potential at bond
length `r` is the nuclear repulsion `1/r`, and the constant state `ψ ≡ 1` is the (unique up to
sign) normalized state, hence the ground state.

1. **Known answer (potential)**: `V_r ≡ 1/r`.
2. **Known answer (energy)**: `potentialForm V_r 1 = 1/r` and `kineticForm 1 = 0`.
3. **Non-vacuity**: `ψ ≡ 1`, `E r = 1/r` satisfies every hypothesis of
   `diatomic_molecular_virial_ground_state` at `R = 1`, including the variational principle,
   and the conclusion reads `2 · 0 + 1 = −1 · (−1)`.
4. **Known answer (dilation)**: `U_1 ψ = ψ` for a nonconstant state on `ℝ³`.

The witness is degenerate (no electrons), as the theorem needs an attained ground state of the
Coulomb Hamiltonian, which cannot be constructed here for `N ≥ 1`.
-/

set_option autoImplicit false

namespace Coelestis.Bonding.CB16GroundStateTest

open MeasureTheory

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

/-- Test 1: with no electrons the potential is the nuclear repulsion `1/r`. -/
theorem coulomb_point (r : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    diatomicCoulomb P0 ![1, 1] nuclei r x = r⁻¹ := by
  have he : ‖e‖ = 1 := by simp [e]
  simp [diatomicCoulomb, nuclei, he]

private theorem kinetic_point (φ : EuclideanSpace ℝ (Fin 0) → ℝ) : kineticForm φ = 0 := by
  simp [kineticForm, fderiv_point]

/-- Test 2: the energies of the constant state. -/
example (r : ℝ) : kineticForm (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)) +
    potentialForm (diatomicCoulomb P0 ![1, 1] nuclei r) (fun _ => 1) = r⁻¹ := by
  rw [kinetic_point, potentialForm, integral_point, coulomb_point]
  ring

/-- Test 3: the constant branch satisfies every hypothesis of the ground-state virial theorem. -/
example : 2 * kineticForm (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)) +
    potentialForm (diatomicCoulomb P0 ![1, 1] nuclei 1) (fun _ => 1) = -1 * (-1) := by
  have hTrial : ∀ r : ℝ, IsCoulombTrialState (diatomicCoulomb P0 ![1, 1] nuclei r)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)) := by
    intro r
    refine ⟨differentiable_const _, ?_, ?_, ?_⟩
    · rw [integral_point]; norm_num
    · simp only [fderiv_point, norm_zero]
      exact integrable_const _
    · exact integrable_const _
  have hderiv : HasDerivAt (fun r : ℝ => r⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  refine diatomic_molecular_virial_ground_state P0 ![1, 1] nuclei (fun _ _ => 1)
    (fun r => r⁻¹) 1 (-1) one_pos ?_ hderiv ?_ (fun r _ => hTrial r) ?_
  · intro r _
    rw [kinetic_point, potentialForm, integral_point, coulomb_point]
    ring
  · simp only [kinetic_point]
    exact continuousAt_const
  · intro φ hφ
    rw [kinetic_point, potentialForm]
    simp only [coulomb_point]
    rw [integral_const_mul, hφ.2.1]
    norm_num

/-- Test 4: `U_1` is the identity on a nonconstant state of `ℝ³`. -/
example : electronDilation 1 (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) (e) = 1 := by
  rw [electronDilation_one]
  simp [e]

end Coelestis.Bonding.CB16GroundStateTest
