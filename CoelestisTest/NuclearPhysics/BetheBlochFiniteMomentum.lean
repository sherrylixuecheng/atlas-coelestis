import Coelestis.NuclearPhysics.BetheBlochFiniteMomentum

/-! Two configurations, one electron and orthonormal ground/excited vectors. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics
open scoped BigOperators

private noncomputable def twoStateBasis (a n : Fin 2) : ℂ :=
  ((if a = 0 then if n = 0 then 3 / 5 else 4 / 5
    else if n = 0 then 4 / 5 else -3 / 5 : ℝ) : ℂ)

private def twoStatePosition (_k : Fin 1) (a : Fin 2) : ℝ :=
  if a = 0 then 0 else 1

private theorem twoState_orthogonal :
    ∑ a, star (twoStateBasis a 1) * twoStateBasis a 0 = 0 := by
  norm_num [Fin.sum_univ_two, twoStateBasis, Complex.star_def, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]

example (n : Fin 2) : ∑ a, Complex.normSq (twoStateBasis a n) = 1 := by
  fin_cases n <;> norm_num [Fin.sum_univ_two, twoStateBasis, Complex.normSq_ofReal]

example :
    betheCoordinatePosition twoStateBasis (twoStatePosition 0) 1 0 = (-12 / 25 : ℂ) := by
  norm_num [betheCoordinatePosition, Fin.sum_univ_two, twoStateBasis, twoStatePosition,
    Complex.star_def] <;> ring

example :
    betheCoordinateDensity twoStateBasis twoStatePosition 1 0 Real.pi = (24 / 25 : ℂ) := by
  have hPhase : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  norm_num [betheCoordinateDensity, Fin.sum_univ_one, Fin.sum_univ_two, twoStateBasis,
    twoStatePosition, Complex.star_def, hPhase] <;> ring

example :
    ‖betheCoordinateDensity twoStateBasis twoStatePosition 1 0 Real.pi -
      (Real.pi : ℂ) * Complex.I *
        (∑ k, betheCoordinatePosition twoStateBasis (twoStatePosition k)) 1 0‖ ≤
      |Real.pi| ^ 2 * betheCoordinateMoment twoStateBasis twoStatePosition 1 0 2 :=
  bethe_coordinate_density_sub_dipole_bound twoStateBasis twoStatePosition 1 0
    Real.pi twoState_orthogonal

/-- One positive excitation with a nondegenerate recoil interval. -/
example :
    let energy := fun _ : {n : Fin 2 // n ≠ 0} => (1 : ℝ)
    let qMin := fun _ : {n : Fin 2 // n ≠ 0} => (1 : ℝ)
    let exactForm := fun (n : {n : Fin 2 // n ≠ 0}) Q =>
      Complex.normSq (betheCoordinateDensity twoStateBasis twoStatePosition n 0 (Real.sqrt Q))
    let dipoleForm := fun (n : {n : Fin 2 // n ≠ 0}) =>
      betheDipoleFormSq (1 / 2) 1 1 (betheCoordinatePosition twoStateBasis (twoStatePosition 0) n 0)
    |betheBornSoftLoss 1 2 energy qMin exactForm - betheBornSoftLoss 1 2 energy qMin dipoleForm| ≤
      ∑ n : {n : Fin 2 // n ≠ 0},
        betheCoordinateMoment twoStateBasis twoStatePosition n 0 1 *
          betheCoordinateMoment twoStateBasis twoStatePosition n 0 2 *
          (2 * (Real.sqrt 2 - 1)) := by
  have hOrth (n : {n : Fin 2 // n ≠ 0}) :
      ∑ a, star (twoStateBasis a n) * twoStateBasis a 0 = 0 := by
    have hExcited : n.val = 1 := by
      obtain ⟨i, hi⟩ := n
      change i = 1
      fin_cases i <;> simp_all
    simpa only [hExcited] using twoState_orthogonal
  have h :=
    bethe_coordinate_soft_loss_sub_dipole_bound twoStateBasis twoStatePosition 0
      (fun _ => 1) (fun _ => 1) 1 (1 / 2) 1 2 hOrth
      (fun _ => zero_le_one) (fun _ => zero_lt_one) (fun _ => by norm_num)
      (by norm_num) zero_lt_one zero_le_one
  norm_num [Fin.sum_univ_one] at h ⊢ <;> exact h

end CoelestisTest.NuclearPhysics
