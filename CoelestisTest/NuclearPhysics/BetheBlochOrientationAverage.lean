import Coelestis.NuclearPhysics.BetheBlochOrientationAverage

/-! A nonzero transition polarized along the first coordinate of a two-site target. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics Coelestis.Spectroscopy
open scoped BigOperators

private noncomputable def orientationBasis (a n : Fin 2) : ℂ :=
  ((if a = 0 then if n = 0 then 3 / 5 else 4 / 5
    else if n = 0 then 4 / 5 else -3 / 5 : ℝ) : ℂ)

private noncomputable def orientationPosition (_k : Fin 1) (a : Fin 2) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j => if a = 1 ∧ j = 0 then 1 else 0)

private def orientationEnergy (n : Fin 2) : ℝ :=
  if n = 0 then 0 else 1

example (n : Fin 2) : ∑ a, Complex.normSq (orientationBasis a n) = 1 := by
  fin_cases n <;> norm_num [Fin.sum_univ_two, orientationBasis, Complex.normSq_ofReal]

private theorem orientationBasis_orthogonal :
    ∑ a, star (orientationBasis a 1) * orientationBasis a 0 = 0 := by
  norm_num [Fin.sum_univ_two, orientationBasis, Complex.star_def, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]

/-- One active axis with strength 144/625 gives the normalized orientation average 48/625. -/
example :
    betheSphereMean (fun u => oscillatorStrength (1 / 2) 1 orientationEnergy
      (∑ k, betheCoordinatePosition orientationBasis
        (fun a => betheProjectedPosition u (orientationPosition k a))) 0 1) = 48 / 625 := by
  rw [bethe_orientation_averaged_oscillator_strength]
  norm_num [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sum_apply,
    oscillatorStrength, orientationEnergy, betheCoordinatePosition, orientationBasis,
    orientationPosition, Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

/-- The angular loss comparison applies to the active channel with recoil endpoints 1 and 2. -/
example :
    let E := fun _ : {n : Fin 2 // n ≠ 0} => (1 : ℝ)
    let qMin := fun _ : {n : Fin 2 // n ≠ 0} => (1 : ℝ)
    let x := fun (u : BetheDirection) k a => betheProjectedPosition u (orientationPosition k a)
    let exactLoss := fun u => betheBornSoftLoss 1 2 E qMin (fun n Q =>
      Complex.normSq (betheCoordinateDensity orientationBasis (x u) n 0 (Real.sqrt Q)))
    let dipoleLoss := fun u => betheBornSoftLoss 1 2 E qMin (fun n Q =>
      betheDipoleFormSq (1 / 2) 1 1
        (betheCoordinatePosition orientationBasis (x u 0) n 0) Q)
    |betheSphereMean exactLoss - betheSphereMean dipoleLoss| ≤
      ∑ n : {n : Fin 2 // n ≠ 0},
        betheRadialTransitionMoment orientationBasis orientationPosition n 0 1 *
          betheRadialTransitionMoment orientationBasis orientationPosition n 0 2 *
          (2 * (Real.sqrt 2 - 1)) := by
  have hOrth (n : {n : Fin 2 // n ≠ 0}) :
      ∑ a, star (orientationBasis a n) * orientationBasis a 0 = 0 := by
    have hExcited : n.val = 1 := by
      obtain ⟨i, hi⟩ := n
      change i = 1
      fin_cases i <;> simp_all
    simpa only [hExcited] using orientationBasis_orthogonal
  have h := bethe_orientation_averaged_soft_loss_bound orientationBasis orientationPosition 0
    (fun _ => 1) (fun _ => 1) 1 (1 / 2) 1 2 hOrth
    (fun _ => zero_le_one) (fun _ => zero_lt_one) (fun _ => by norm_num)
    (by norm_num) zero_lt_one zero_le_one
  norm_num [Fin.sum_univ_one] at h ⊢ <;> exact h

end CoelestisTest.NuclearPhysics
