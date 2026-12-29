import Coelestis.ParticlePhysics.JarlskogRealRephasing

/-!
# Tests for the PP-06 supplement · Jarlskog invariant of a matrix real up to rephasing

1. **The hypotheses can hold together**: the identity CKM matrix has real entries and is
   equivalent to itself, so `jarlskogℂCKM_im_eq_zero_of_equiv` applies; it is also of the form
   `rephase 0 0 O` with `O = 1`.
2. **Known answers**: a rephased real matrix with nonzero phases keeps the quartet value of `O`
   (`O` with `O_us = 2`, `O_cb = 3`, `O_ub = 5`, `O_cs = 7` gives `210`); the matrix with
   `V_us = V_cb = V_cs = 1`, `V_ub = i` has quartet `−i`, so its imaginary part `−1` is nonzero and
   the vanishing theorem is not trivially true.
-/

namespace Coelestis.ParticlePhysics.JarlskogTest

open Coelestis.ParticlePhysics Complex ComplexConjugate CKMMatrix

/-- The identity CKM matrix (no mixing). -/
private noncomputable def V₁ : CKMMatrix := (1 : Matrix.unitaryGroup (Fin 3) ℂ)

/-- Non-vacuity (equivalence-class form): the identity CKM matrix. -/
example : (Invariant.jarlskogℂCKM V₁).im = 0 :=
  jarlskogℂCKM_im_eq_zero_of_equiv V₁ V₁ (Setoid.refl _) (fun i j => by
    change ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j).im = 0
    by_cases h : i = j <;> simp [Matrix.one_apply, h])

/-- Non-vacuity (entrywise form): the identity CKM matrix is `rephase 0 0 1`. -/
example : (Invariant.jarlskogℂCKM V₁).im = 0 :=
  jarlskogℂCKM_im_eq_zero_of_eq V₁ 0 0 1 (by
    ext i j
    simp only [rephase, Matrix.of_apply, Pi.zero_apply, sub_zero, ofReal_zero, mul_zero,
      exp_zero, one_mul, Matrix.map_apply]
    change (1 : Matrix (Fin 3) (Fin 3) ℂ) i j = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h])

/-- A real matrix with `O_us = 2`, `O_cb = 3`, `O_ub = 5`, `O_cs = 7`. -/
private def O : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 5; 1, 7, 3; 1, 1, 1]

/-- Known answer: after rephasing with arbitrary phases the quartet is still `2·3·5·7 = 210`. -/
example : jarlskogQuartet (rephase ![1, 2, 3] ![4, 5, 6] (O.map ((↑) : ℝ → ℂ))) = 210 := by
  rw [jarlskogQuartet_rephase]
  simp [jarlskogQuartet, O, map_ofNat]
  norm_num

/-- A matrix with a genuine phase: `V_ub = i`. -/
private def Vcp : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, I; 0, 1, 1; 0, 0, 1]

/-- Known answer: its quartet is `−i`, with imaginary part `−1 ≠ 0`. -/
example : jarlskogQuartet Vcp = -I ∧ (jarlskogQuartet Vcp).im ≠ 0 := by
  have h : jarlskogQuartet Vcp = -I := by simp [jarlskogQuartet, Vcp]
  exact ⟨h, by rw [h]; simp⟩

end Coelestis.ParticlePhysics.JarlskogTest

/-! ## PP-47.5–PP-47.9 (PP-06 restore) -/

namespace Coelestis.ParticlePhysics.JarlskogStandParamTest

open Coelestis.ParticlePhysics Complex CKMMatrix

private theorem hS : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
private theorem hC : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity

/-- Known answer: all angles `π/4`, `δ₁₃ = π/2` give `Im J = (√2/2)⁷ = √2/16`. -/
example : (Invariant.jarlskogℂCKM
    (standParam (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2))).im = √2 / 16 := by
  rw [jarlskogℂCKM_standParam_im, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.sin_pi_div_two]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h7 : √2 ^ 7 = 8 * √2 := by
    rw [show √2 ^ 7 = (√2 ^ 2) ^ 3 * √2 by ring, h2]; norm_num
  linear_combination (1 / 128 : ℝ) * h7

/-- Non-vacuity: the hypotheses hold together at angles `π/4`, `δ₁₃ = π/2`, so this matrix
has no real rephasing. -/
example : ¬ ∀ i j,
    ((standParam (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)).1 i j).im = 0 :=
  standParam_not_equiv_real _ _ _ _ hS hC hS hC hS hC (by rw [Real.sin_pi_div_two]; norm_num)
    _ (Setoid.refl _)

/-- Known answer: `δ₁₃ = π` is removable (`sin π = 0`). -/
example : ∃ U : CKMMatrix,
    standParam (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) Real.pi ≈ U ∧
      ∀ i j, (U.1 i j).im = 0 :=
  (standParam_equiv_real_iff _ _ _ _ hS hC hS hC hS hC).2 Real.sin_pi

/-- `δ₁₃ = π/2` is not rephasing-equivalent to the `δ₁₃ = 0` parametrization. -/
example : ¬ standParam (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ≈
    standParam (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) 0 :=
  standParam_not_equiv_of_sin _ _ _ _ _ _ _ _ hS hC hS hC hS hC
    (by rw [Real.sin_pi_div_two]; norm_num) Real.sin_zero

end Coelestis.ParticlePhysics.JarlskogStandParamTest
