import Coelestis.Bonding.MolecularVirialScaling

/-!
# Tests for CB-16 · Coulomb scaling of the dilated diatomic eigenstate

One electron (`d = 3`, `N = 1`, `P = id`), unit nuclear charges at `0` and at `R e`, with `e`
the first unit vector.

1. **Known answer (potential)**: at `R = 1` and electron position `2e` the distances are `2` and
   `1`, so `V = −1/2 − 1 + 1 = −1/2`.
2. **Known answer (homogeneity)**: at `R = 2` and position `4e`, `V = −1/4 − 1/2 + 1/2 = −1/4`,
   and `−1/2 = 2 · (−1/4)`, as `diatomicCoulomb_homogeneous` with `λ = 2` predicts.
3. **Non-vacuity**: the zero branch `ψ ≡ 0` with `E ≡ 0` satisfies every hypothesis of
   `diatomic_molecular_virial_coulomb`.
-/

set_option autoImplicit false

namespace Coelestis.Bonding.CB16ScalingTest

open MeasureTheory

private noncomputable def e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private noncomputable def Pid : Fin 1 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fun _ => ContinuousLinearMap.id ℝ _

private noncomputable def nuclei : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, e]

private theorem norm_e : ‖e‖ = 1 := by
  simp [e]

private theorem norm_smul_e (c : ℝ) (hc : 0 ≤ c) : ‖c • e‖ = c := by
  rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem coulomb_value (R c : ℝ) (hR : 0 < R) (hcR : R < c) :
    diatomicCoulomb Pid ![1, 1] nuclei R (c • e) = -1 / c - 1 / (c - R) + 1 / R := by
  unfold diatomicCoulomb
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Pid, nuclei, ContinuousLinearMap.id_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero, sub_zero, lt_self_iff_false,
    ite_false, add_zero]
  rw [show c • e - R • e = (c - R) • e by rw [sub_smul], norm_smul_e c (by linarith),
    norm_smul_e (c - R) (by linarith), show (0 : EuclideanSpace ℝ (Fin 3)) - e = -e by simp,
    norm_neg, norm_e]
  ring

/-- Test 1: `V_1(2e) = −1/2`. -/
example : diatomicCoulomb Pid ![1, 1] nuclei 1 ((2 : ℝ) • e) = -1 / 2 := by
  rw [coulomb_value 1 2 one_pos (by norm_num)]
  norm_num

/-- Test 2: the homogeneity theorem at `λ = 2` matches the direct value `2 · V_2(4e)`. -/
example : diatomicCoulomb Pid ![1, 1] nuclei 1 ((2 : ℝ) • e) =
    2 * diatomicCoulomb Pid ![1, 1] nuclei (2 * 1) ((2 : ℝ) • (2 : ℝ) • e) := by
  have h := diatomicCoulomb_homogeneous Pid ![1, 1] nuclei 1 2 (by norm_num) ((2 : ℝ) • e)
  have hv : diatomicCoulomb Pid ![1, 1] nuclei (2 * 1) ((2 : ℝ) • (2 : ℝ) • e) = -1 / 4 := by
    rw [smul_smul, coulomb_value (2 * 1) (2 * 2) (by norm_num) (by norm_num)]
    norm_num
  rw [hv, coulomb_value 1 2 one_pos (by norm_num)]
  norm_num

/-- Test 3: the zero branch satisfies every hypothesis of the virial theorem. -/
example : 2 * kineticForm (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) +
    potentialForm (diatomicCoulomb Pid ![1, 1] nuclei 1) (fun _ => 0) = -1 * 0 := by
  refine diatomic_molecular_virial_coulomb Pid ![1, 1] nuclei (fun _ _ => 0) (fun _ => 0) 1 0
    one_pos ?_ (hasDerivAt_const _ _) ?_ ?_
  · intro r _
    simp [kineticForm, potentialForm]
  · simpa [kineticForm] using continuousAt_const
  · have h0 : (fun scale : ℝ =>
        kineticForm (electronDilation scale
            ((fun _ (_ : EuclideanSpace ℝ (Fin 3)) => (0 : ℝ)) (scale * 1))) +
          potentialForm (diatomicCoulomb Pid ![1, 1] nuclei 1)
            (electronDilation scale
              ((fun _ (_ : EuclideanSpace ℝ (Fin 3)) => (0 : ℝ)) (scale * 1)))) =
        fun _ => 0 := by
      funext scale
      have hz : electronDilation scale (fun (_ : EuclideanSpace ℝ (Fin 3)) => (0 : ℝ)) =
          fun _ => 0 := by
        funext x; simp [electronDilation]
      simp [kineticForm, potentialForm, hz]
    rw [h0]
    exact hasDerivAt_const _ _

end Coelestis.Bonding.CB16ScalingTest
